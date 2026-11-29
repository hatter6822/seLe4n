/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import Lean
import SeLe4n.Testing.CompiledReachAnalysis
import SeLe4n.Testing.CompiledReachPins
open Lean SeLe4n.Testing.CompiledReachAnalysis

/-!
# The compiled-reach gate

Fails on any compiled IR declaration of the kernel image's modules that no root
reaches (D69): class (1) is the kernel image's `@[export]` and `[init]`
declarations, read from the attributes; class (2) is `main` and the roots of
the `lean_exe` root modules (`--exe`, read from their `.olean`s) and of every
other package module the probe libraries (`--lib`) and the suites import.
Kernel code reached only from class (2) must be on `CompiledReachPins`, with a
reason, and every pin must still be reached so.  The standalone copies of
`@[inline]` and `@[macro_inline]` definitions and the compiler-derived copies
(compiled from a constant a reached declaration's code names before
optimisation) are exempt.

`scripts/check_compiled_reach.py` derives `--exe` and `--lib` from
`lakefile.toml`.  `--symbols FILE` writes the C symbols of every kernel-image
IR declaration outside the kernel-image roots' call graph, the exempt copies
included, which `scripts/check_kernel_image.py --unreached-symbols` refuses in
the linked image.  `--print` lists each class.
-/

def coreCtx : Core.Context := { fileName := "<compiled-reach gate>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000, options := maxRecDepth.set {} 100000 }

def argsAfter (args : List String) (flag : String) : List String :=
  ((args.dropWhile (· != flag)).drop 1).takeWhile (!·.startsWith "--")

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let exes := (argsAfter args "--exe").map String.toName
  let libs := (argsAfter args "--lib").map String.toName
  let mut failures : Array String := #[]
  -- a failed derivation is not an empty one
  if exes.isEmpty then failures := failures.push "no lean_exe root module given"
  if libs.isEmpty then failures := failures.push "no probe library root given"
  let mut others : Array (Std.HashMap Name IR.Decl × Array Name) := #[]
  let mut imports : Array Name := #[`SeLe4n] ++ libs.toArray
  for m in exes do
    let (ds, roots, imps) ← readExeModule m
    if roots.isEmpty then failures := failures.push s!"{m}: no root (main, @[export], [init]) read"
    others := others.push (ds.foldl (fun a d => a.insert d.name d) {}, roots)
    imports := imports ++ imps
  let env ← importModules (imports.map ({ module := · })) {} (loadExts := true)
  let image := (moduleClosure env #[`SeLe4n]).filter (·.getRoot == `SeLe4n)
  let names := env.header.moduleNames
  let mut imageRoots : Array Name := #[]
  for i in [0:names.size] do
    let m := names[i]!
    if image.contains m then imageRoots := imageRoots ++ envModuleRoots env i
    else if m.getRoot == `SeLe4n then others := others.push ({}, envModuleRoots env i)
  if imageRoots.isEmpty then failures := failures.push "no kernel-image root derived"
  let decls := compiledIn env image
  let (c, _) ← (classify env decls imageRoots others).toIO coreCtx { env }
  IO.println s!"kernel image: {image.size} modules, {c.total} compiled IR declarations, {imageRoots.size} roots; {c.live} reached from them; outside: {c.inlineCopies.size} inline copies, {c.derived.size} compiler-derived, {c.classTwoOnly.size} reached only from class (2), {c.unreached.size} reached by nothing"
  for (n, b) in c.unreached do
    failures := failures.push s!"compiled, reached by no root: {n} (from {b})"
  failures := failures ++ reconcilePins (c.classTwoOnly.map (·.2)) SeLe4n.Testing.CompiledReachPins.classTwoPins
  if args.contains "--print" then
    for n in c.inlineCopies do IO.println s!"INLINE\t{n}"
    for n in c.derived do IO.println s!"DERIVED\t{n}"
    for (n, b) in c.classTwoOnly do IO.println s!"CLASS2\t{n}\t{b}"
    for (n, b) in c.unreached do IO.println s!"UNREACHED\t{n}\t{b}"
  if let some out := (argsAfter args "--symbols").head? then
    let syms := c.outside.foldl (fun a u => a ++ (symbolsOf env u).map (· ++ "\t" ++ toString u.decl.name)) #[]
    IO.FS.writeFile out ("\n".intercalate syms.toList ++ "\n")
    IO.println s!"wrote {syms.size} symbols of {c.outside.size} declarations to {out}"
  for f in failures do IO.eprintln s!"FAIL: {f}"
  if failures.isEmpty then
    IO.println "compiled-reach gate: PASS"
    return 0
  return 1
