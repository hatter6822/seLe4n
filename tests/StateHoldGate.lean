/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import Lean
import SeLe4n.Testing.StateHoldAnalysis
import SeLe4n.Testing.StateHoldPins
import SeLe4n.Testing.StateHoldWitnesses
open Lean SeLe4n.Testing.StateHoldAnalysis

/-!
# The state-hold gate

Reads the compiled kernel's IR and finds each call that passes the state at a
destructive position while the caller keeps it live, over the IR call graph of
the committing exports; compares the holds with `StateHoldPins.pinnedHolds`
both ways; fails on any closure application it cannot decide; and fails unless
every planted witness (`StateHoldWitnesses`) is reported.

It links only Lean and the analysis: the kernel's environment is loaded at run
time from the reachability census's `.olean` (built in Tier 1), whose own
`committingExports` gives the roots, so the roots and the census are one answer.
`--print` lists every hold found.
-/

/-- The module whose environment the gate reads: the reachability census, which
owns `committingExports` and imports the kernel with its staged platform. -/
def censusModule : Name := `SeLe4n.Testing.KernelTransitionReachabilityCensus

unsafe def committingExportsOf (env : Environment) : IO (Array Name) := do
  let f ← IO.ofExcept <| env.evalConst (Environment → Array Name) {} (censusModule ++ `committingExports)
  return f env

def coreCtx : Core.Context := { fileName := "<state-hold gate>", fileMap := default, maxHeartbeats := 0 }

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := censusModule }] {} (loadExts := true)
  let mut failures : Array String := #[]
  let (ws, _) ← SeLe4n.Testing.StateHoldWitnesses.runWitnesses.toIO coreCtx { env }
  failures := failures ++ ws
  let roots ← committingExportsOf env
  IO.println s!"committing exports: {roots.size}"
  -- a failed derivation is not an empty one
  if roots.isEmpty then failures := failures.push "no committing export derived"
  let decls := irClosure env roots
  if decls.isEmpty then failures := failures.push "no IR declaration reached"
  let act : CoreM Report :=
    analyseDecls decls (roots.foldl (·.insert ·) {}) (fun n => Lean.Compiler.LCNF.getMonoDecl? n)
  let (r, _) ← act.toIO coreCtx { env }
  IO.println s!"closure: {r.decls} IR bodies; {r.apSites} closure applications: {r.byType} decided by type, {r.byFlow} by flow, {r.byLiveness} by liveness, {r.unresolved.size} unresolved"
  for u in r.unresolved do
    failures := failures.push s!"unresolved closure application in {u.decl} (x_{u.var}): {u.reason}"
  let found := tally r.holds
  IO.println s!"holds: {r.holds.size} in {found.size} (kind, caller, callee) entries; pinned: {SeLe4n.Testing.StateHoldPins.pinnedHolds.size} entries"
  if args.contains "--print" then
    for p in found do IO.println s!"HOLD\t{p.kind}\t{p.caller}\t{p.callee}\t{p.count}"
  failures := failures ++ reconcile found SeLe4n.Testing.StateHoldPins.pinnedHolds
  for f in failures do IO.eprintln s!"FAIL: {f}"
  if failures.isEmpty then
    IO.println "state-hold gate: PASS"
    return 0
  return 1
