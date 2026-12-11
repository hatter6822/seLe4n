/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import Lean
import SeLe4n.Testing.CompiledReachAnalysis
import SeLe4n.Testing.CompiledReachWitnesses
open Lean SeLe4n.Testing.CompiledReachAnalysis

/-!
# The compiled-reach gate

Reconciles, both ways, the compiled IR declarations of the kernel image's
modules that no root reaches (D69) against the pin file (`--pins`): class (1) is the kernel image's `@[export]` and `[init]`
declarations, read from the attributes; class (2) is `main` and the roots of
the `lean_exe` root modules (`--exe`, read from their `.olean`s) and of every
other package module the probe libraries (`--lib`) and the suites import.
Kernel code reached by nothing, and kernel code reached only from class (2)
(with a reason), must be on the pin file, keyed by the Lean constant each
declaration was compiled from, and every pin must still be so: the pins only
shrink (D70).  The standalone copies of
`@[inline]` and `@[macro_inline]` definitions and the compiler-derived copies
(compiled from a constant a reached declaration's code names before
optimisation) are exempt.

`scripts/check_compiled_reach.py` derives `--exe` and `--lib` from
`lakefile.toml`.  `--symbols FILE` writes the C symbols of every kernel-image
IR declaration outside the kernel-image roots' call graph, the exempt copies
included, with the declaration each belongs to, which
`scripts/check_kernel_image_survivors.py` holds the linked images to.
`--print` lists each class.
-/

def coreCtx : Core.Context := { fileName := "<compiled-reach gate>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000, options := maxRecDepth.set {} 100000 }

def witnessModule : Name := `SeLe4n.Testing.CompiledReachWitnesses

/-- The witnesses (`CompiledReachWitnesses`): the module's compiled IR classified
with its `@[export]` as class (1) and `classTwoRoot` as class (2), each
declaration's class compared with the one its name states, and `reconcile` and
`readPins` run on planted pins.  Returns the failures and the witnesses run. -/
def runWitnesses (env : Environment) : CoreM (Array String × Nat) := do
  let W := witnessModule
  let some i := env.getModuleIdx? W | return (#[s!"{W} is not imported"], 0)
  let decls := compiledIn env (({} : Std.HashSet Name).insert W)
  let c ← classify env decls (envModuleRoots env i) #[({}, #[W ++ `classTwoRoot])]
  let mut out := #[]
  let mut ran := 0
  let classOf (n : Name) : String :=
    if c.imageReach.contains n then "reached" else if c.inlineCopies.contains n then "inline"
    else if c.derived.contains n then "derived"
    else if c.classTwoOnly.any (·.1 == n) then "class2"
    else if c.unreached.any (·.1 == n) then "unreached" else "absent"
  for (n, want) in [(`witnessRoot, "reached"), (`reachedHelper, "reached"),
      (`applyTwice, "derived"), (`weightAdd, "derived"), (`inlined, "inline"), (`classTwoRoot, "class2"),
      (`classTwoHelper, "class2"), (`unreachedDef, "unreached")] do
    ran := ran + 1
    let got := classOf (W ++ n)
    if got != want then out := out.push s!"witness {n}: classified {got}, expected {want}"
  -- the pins both ways: a found constant not pinned, a pin no longer found
  let r := reconcile "w" #[`a, `b] #["b", "c"]
  ran := ran + 1
  unless r.any (·.endsWith "not pinned: a") && r.any (·.endsWith "no longer so: c") && r.size == 2 do
    out := out.push s!"witness reconcile: {r}"
  ran := ran + 1
  unless (reconcile "w" #[`a] #["a", "a"]).size == 1 do out := out.push "witness reconcile: a doubled pin passed"
  ran := ran + 1
  match Json.parse "{\"unreached\":[],\"classTwoOnly\":[{\"constant\":\"x\",\"reason\":\" \"}]}" >>= readPins with
  | .ok _ => out := out.push "witness readPins: a class-(2) pin without a reason was read"
  | .error _ => pure ()
  return (out, ran)

def argsAfter (args : List String) (flag : String) : List String :=
  ((args.dropWhile (· != flag)).drop 1).takeWhile (!·.startsWith "--")

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let exes := (argsAfter args "--exe").map String.toName
  let libs := (argsAfter args "--lib").map String.toName
  let pinPath := (argsAfter args "--pins").head?
  let mut failures : Array String := #[]
  -- a failed derivation is not an empty one
  if exes.isEmpty then failures := failures.push "no lean_exe root module given"
  if libs.isEmpty then failures := failures.push "no probe library root given"
  let mut pins : Array String × Array (String × String) := (#[], #[])
  match pinPath with
  | none => failures := failures.push "no pin file given (--pins)"
  | some f =>
    match Json.parse (← IO.FS.readFile f) >>= readPins with
    | .ok p => pins := p
    | .error e => failures := failures.push s!"{f}: {e}"
  let mut others : Array (Std.HashMap Name IR.Decl × Array Name) := #[]
  let mut imports : Array Name := #[`SeLe4n, witnessModule] ++ libs.toArray
  for m in exes do
    let (ds, roots, imps) ← readExeModule m
    if roots.isEmpty then failures := failures.push s!"{m}: no root (main, @[export], [init]) read"
    others := others.push (ds.foldl (fun a d => a.insert d.name d) {}, roots)
    imports := imports ++ imps
  let env ← importModules (imports.map ({ module := · })) {} (loadExts := true)
  let image := (moduleClosure env #[`SeLe4n]).filter (·.getRoot == `SeLe4n)
  let names := env.header.moduleNames
  let mut imageRoots : Array Name := #[]
  let mut libRoots : Array (Name × Nat) := #[]
  for i in [0:names.size] do
    let m := names[i]!
    if image.contains m then imageRoots := imageRoots ++ envModuleRoots env i
    else if m.getRoot == `SeLe4n && m != witnessModule then
      others := others.push ({}, envModuleRoots env i)
      libRoots := libRoots ++ (envModuleRoots env i).map (·, i)
  if imageRoots.isEmpty then failures := failures.push "no kernel-image root derived"
  let decls := compiledIn env image
  let (c, _) ← (classify env decls imageRoots others).toIO coreCtx { env }
  let ((wf, ran), _) ← (runWitnesses env).toIO coreCtx { env }
  failures := failures ++ wf
  IO.println s!"witnesses: {ran} run, {wf.size} failed"
  IO.println s!"kernel image: {image.size} modules, {c.total} compiled IR declarations, {imageRoots.size} roots; {c.live} reached from them; outside: {c.inlineCopies.size} inline copies, {c.derived.size} compiler-derived, {c.classTwoOnly.size} reached only from class (2), {c.unreached.size} reached by nothing"
  failures := failures ++ reconcile "compiled, reached by no root" (c.unreached.map (·.2)) pins.1
  failures := failures ++ reconcile "kernel code reached only from class (2)" (c.classTwoOnly.map (·.2)) (pins.2.map (·.1))
  if args.contains "--print" then
    for n in c.inlineCopies do IO.println s!"INLINE\t{n}"
    for n in c.derived do IO.println s!"DERIVED\t{n}"
    for (n, b) in c.classTwoOnly do IO.println s!"CLASS2\t{n}\t{b}"
    for (n, b) in c.unreached do IO.println s!"UNREACHED\t{n}\t{b}"
  if let some out := (argsAfter args "--symbols").head? then
    let cls : Std.HashMap Name String :=
      let m := c.inlineCopies.foldl (fun (m : Std.HashMap Name String) n => m.insert n "inline") {}
      let m := c.derived.foldl (fun m n => m.insert n "derived") m
      let m := c.classTwoOnly.foldl (fun m (n, _) => m.insert n "class2") m
      c.unreached.foldl (fun m (n, _) => m.insert n "unreached") m
    let row (u : Compiled) (k : String) : Array String :=
      (symbolsOf env u).map (· ++ s!"\t{u.decl.name}\t{baseOf env u.decl.name}\t{k}")
    let mut syms : Array String := #[]
    for u in decls do
      syms := syms ++ row u (if c.imageReach.contains u.decl.name then "reached" else cls.getD u.decl.name "unreached")
    -- each image module's initializer, which the boot path calls, and each
    -- class-(2) library module's, which its own image's boot path calls
    for i in [0:names.size] do
      let m := names[i]!
      let k := if image.contains m then some "initializer"
        else if m.getRoot == `SeLe4n && m != witnessModule then some "classTwoRoot" else none
      if let some k := k then
        let f := mkModuleInitializationFunctionName m (env.getModulePackageByIdx? i)
        syms := syms.push s!"{f}\t{m}\t{m}\t{k}"
    -- the class-(2) libraries' and executables' own roots
    let allD := allIRDecls env
    for (n, i) in libRoots do
      if let some d := allD.get? n then
        syms := syms ++ row { decl := d, module := names[i]!, modIdx := i } "classTwoRoot"
    IO.FS.writeFile out ("\n".intercalate syms.toList ++ "\n")
    IO.println s!"wrote {syms.size} symbols of {decls.size} declarations to {out}"
  for f in failures do IO.eprintln s!"FAIL: {f}"
  if failures.isEmpty then
    IO.println "compiled-reach gate: PASS"
    return 0
  return 1
