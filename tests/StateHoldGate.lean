/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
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
  let ((ws, ran), _) ← SeLe4n.Testing.StateHoldWitnesses.runWitnesses.toIO coreCtx { env }
  failures := failures ++ ws
  -- the type analysis's witnesses declare their own state type, so they run
  -- where the kernel's is absent
  let env0 ← importModules #[{ module := `Init }] {}
  let ((tws, tran), _) ← SeLe4n.Testing.StateHoldWitnesses.runTypeWitnesses.toIO coreCtx { env := env0 }
  failures := failures ++ tws
  let ran := ran ++ tran
  let roots ← committingExportsOf env
  IO.println s!"committing exports: {roots.size}"
  -- a failed derivation is not an empty one
  if roots.isEmpty then failures := failures.push "no committing export derived"
  let decls := irClosure env roots
  if decls.isEmpty then failures := failures.push "no IR declaration reached"
  -- every construct of the IR read has a row, and every row's witness ran
  let tags := decls.foldl (fun a d => declTags d a) {}
  for t in tags.toArray.qsort (· < ·) do
    unless SeLe4n.Testing.StateHoldWitnesses.constructRows.any (·.tag == t) do
      failures := failures.push s!"IR construct with no rule: {t}"
  for row in SeLe4n.Testing.StateHoldWitnesses.constructRows do
    unless ran.contains row.witness do
      failures := failures.push s!"construct {row.tag}: its witness did not run: {row.witness}"
  if args.contains "--constructs" then
    for row in SeLe4n.Testing.StateHoldWitnesses.constructRows do
      IO.println s!"| `{row.tag}` | {row.rule} | {row.witness} | {if tags.contains row.tag then "yes" else "no"} |"
  let act : CoreM Report :=
    analyseDecls decls (roots.foldl (·.insert ·) {}) (fun n => Lean.Compiler.LCNF.getMonoDecl? n)
  let (r, _) ← act.toIO coreCtx { env }
  -- every partial derivation the kernel's run took has a row, and every row's witness ran
  let partialTags := r.partials.foldl (fun (m : Std.HashMap String Nat) e =>
    let t := (e.splitOn "\t").headD e
    m.insert t (m.getD t 0 + 1)) {}
  for (t, n) in partialTags.toArray.qsort (·.1 < ·.1) do
    IO.println s!"partial derivation {t}: {n} taken at its worst case"
    unless SeLe4n.Testing.StateHoldWitnesses.partialRows.any (·.tag == t) do
      failures := failures.push s!"partial derivation with no row: {t}"
  for row in SeLe4n.Testing.StateHoldWitnesses.partialRows do
    unless ran.contains row.witness do
      failures := failures.push s!"partial derivation {row.tag}: its witness did not run: {row.witness}"
  IO.println s!"closure: {r.decls} IR bodies; {r.apSites} closure applications: {r.byType} decided by type, {r.byFlow} by flow, {r.byLiveness} by liveness, {r.unresolved.size} unresolved"
  for u in r.unresolved do
    failures := failures.push s!"unresolved closure application in {u.decl} (x_{u.var}): {u.reason}"
  IO.println s!"sharing: {r.shareRounds} rounds; {r.aliasPositions} of {r.aliasOf} parameter positions may share storage with their declaration's result; {r.externsDecided} externs by signature, {r.externsUndecided} failing closed (their signature does not line up)"
  let found := tally r.holds
  let details := r.holds.foldl (fun (m : Std.HashMap String Nat) h => m.insert h.detail (m.getD h.detail 0 + 1)) {}
  let byKind := (details.toList.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (k, n) => k ++ " " ++ toString n
  IO.println s!"holds by kind: {byKind}"
  IO.println s!"holds: {r.holds.size} in {found.size} (kind, caller, callee) entries; pinned: {SeLe4n.Testing.StateHoldPins.pinnedHolds.size} entries"
  -- `--explain NAME`: the positions the analysis derived for one IR declaration
  if let some n := (args.dropWhile (· != "--explain")).drop 1 |>.head? then
    let nm := n.toName
    IO.println s!"EXPLAIN {n}: destructive {r.d.getD nm #[]} result shares {(r.sums.getD nm {}).result} merges {(r.sums.getD nm {}).merges}"
    if let some d := decls.find? (·.name == nm) then IO.println (toString (format d))
    for h in r.holds do
      if h.f == nm then IO.println s!"SITE x_{h.site} {h.kind} -> {h.g}: x_{h.arg} shares with live x_{h.rel}"
  -- `--why`: what binds the live value each `field` or `alias` hold shares with
  if args.contains "--why" then
    let mut hist : Std.HashMap String Nat := {}
    for h in r.holds do
      if h.kind == "field" || h.kind == "alias" then
        let what := match decls.find? (·.name == h.f) with
          | some (.fdecl _ ps _ b _) => match (DeclInfo.ofDecl ps b).defs.get? h.rel with
            | some (.param _) => "param"
            | some (.join _) => "join"
            | some (.expr e) => exprTag e
            | none => "unbound"
          | _ => "no body"
        hist := hist.insert what (hist.getD what 0 + 1)
    IO.println s!"WHY {hist.toList}"
  if args.contains "--print" then
    for p in found do IO.println s!"HOLD\t{p.kind}\t{p.caller}\t{p.callee}\t{p.count}"
  failures := failures ++ reconcile found SeLe4n.Testing.StateHoldPins.pinnedHolds
  for f in failures do IO.eprintln s!"FAIL: {f}"
  if failures.isEmpty then
    IO.println "state-hold gate: PASS"
    return 0
  return 1
