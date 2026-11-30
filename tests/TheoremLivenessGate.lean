/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import Lean
import SeLe4n.Testing.TheoremLiveness
import SeLe4n.Testing.TheoremLivenessWitnesses
import SeLe4n.Testing.TheoremLivenessFrozenWitness
open Lean SeLe4n.Testing.TheoremLiveness

/-!
# The theorem-liveness gate

Every hand-written theorem of the kernel library outside the frozen stack is
reached from a root along the reference graph the built environment records
(`SeLe4n.Testing.TheoremLiveness`), or is named in the pin file
(`scripts/theorem_liveness_pins.txt`) with its reason; the two are compared
both ways, so the pins only shrink (WS-SX SX46, D74).  The planted witnesses
(`SeLe4n.Testing.TheoremLivenessWitnesses`) must each get the verdict their
name states, through the same test-module and anchor derivations.

`scripts/check_theorem_liveness.py` derives the inputs: `--mods` (every
library module, from the source tree), `--tests` (the `lean_exe` root
modules, from `lakefile.toml`), `--anchors` (the Lean lines the positive
anchors match) and `--pins`.  `--print` lists the unrooted set.
-/

/-- The frozen stack's modules (WS-FZ keeps them): a module under one of these is
outside the population. -/
def frozenPrefixes : Array Name :=
  #[`SeLe4n.Kernel.FrozenOps, `SeLe4n.Model.FrozenState, `SeLe4n.Model.FreezeProofs]

/-- The census modules: every constant of one is a root. -/
def censusPrefix : Name := `SeLe4n.Testing

def witnessModule : Name := `SeLe4n.Testing.TheoremLivenessWitnesses
def frozenWitnessModule : Name := `SeLe4n.Testing.TheoremLivenessFrozenWitness

-- The gate's own test-module witness: this `#check` is the only thing that
-- names `testRootedWitness`, and it leaves no constant, only an `.ilean` use.
#check @SeLe4n.Testing.TheoremLivenessWitnesses.testRootedWitness

def coreCtx : Core.Context := { fileName := "<theorem-liveness gate>", fileMap := default, maxHeartbeats := 0 }

def argOf (args : List String) (flag : String) : Option String :=
  (args.dropWhile (· != flag)).drop 1 |>.head?

def nonEmptyLines (path : String) : IO (Array String) :=
  return (← IO.FS.lines path).filter (!·.isEmpty)

/-- The roots every package constant gives on its own: the owner of each
constant that is not a theorem, and each instance and `@[csimp]` theorem. -/
def constantRoots (env : Environment) (csimp : NameHashSet) (consts : Array (Name × ConstantInfo)) :
    Array Name := Id.run do
  let mut out := #[]
  for (n, _) in consts do
    let o := owner n
    let thm := (env.find? o).any isTheoremInfo
    if !thm || csimp.contains o || Meta.isInstanceCore env o then out := out.push o
  return out

/-- The witness run: this module's theorems classified with its own constant
roots and the real test-module and anchor roots, each verdict compared with the
one its name states.  Returns the failures. -/
def runWitnesses (env : Environment) (csimp : NameHashSet) (consts : Array (Name × ConstantInfo))
    (fwd : Std.HashMap Name (Array Name)) (testNames : Array Name)
    (spans : Std.HashMap String (Array (Nat × Nat))) : CoreM (Array String) := do
  let W := witnessModule
  let mine := consts.filter fun (n, _) =>
    moduleOf env n == some W || moduleOf env n == some frozenWitnessModule
  let frozen := (· == frozenWitnessModule)
  let pop ← population env csimp mine fun m => !frozen m
  let roots := constantRoots env csimp mine ++ testNames ++ (← anchoredAmong env spans pop)
  let v := classify fwd pop roots
  let mut out := #[]
  let w (s : String) : Name := W ++ s.toName
  for (s, unrooted, unreferenced) in [("unreferencedWitness", true, true),
      ("chainedWitness", true, false), ("chainReferrer", true, true),
      ("referencedWitness", false, false), ("quotedWitness", false, false),
      ("testRootedWitness", false, false), ("anchoredWitness", false, false)] do
    unless pop.contains (w s) do out := out.push s!"witness {s} is not in the population"
    if v.unrooted.contains (w s) != unrooted then
      out := out.push s!"witness {s}: unrooted is {!unrooted}, expected {unrooted}"
    if v.unreferenced.contains (w s) != unreferenced then
      out := out.push s!"witness {s}: unreferenced is {!unreferenced}, expected {unreferenced}"
  let fz := frozenWitnessModule ++ `frozenWitness
  unless ← classifiable env csimp fz do out := out.push "frozenWitness is not classifiable"
  if pop.contains fz || v.unrooted.contains fz then out := out.push "frozenWitness was not excluded by its module"
  -- the pins compared both ways
  let r := reconcile #[w "a", w "b"] #[(toString (w "a"), "kept"), (toString (w "c"), "kept")]
  unless r.size == 2 && (r[0]!.startsWith "UNROOTED THEOREM") && (r[1]!.startsWith "STALE PIN") do
    out := out.push s!"reconcile witness: {r}"
  unless (readPins "a\t").toOption.isNone && (readPins "a").toOption.isNone do
    out := out.push "readPins accepted a pin without a reason"
  return out

def main (args : List String) : IO UInt32 := do
  let (some modsF, some testsF, some anchorsF, some pinsF) :=
      (argOf args "--mods", argOf args "--tests", argOf args "--anchors", argOf args "--pins")
    | IO.eprintln "usage: theorem_liveness_gate --mods F --tests F --anchors F --pins F [--print]"; return 2
  initSearchPath (← findSysroot)
  let mods := (← nonEmptyLines modsF).map String.toName
  let tests := (← nonEmptyLines testsF).map String.toName
  let mut failures : Array String := #[]
  -- a failed derivation is not an empty one
  if mods.isEmpty then failures := failures.push "no library module derived"
  if tests.isEmpty then failures := failures.push "no test module derived"
  let env ← importModules (mods.map ({ module := · })) {} (loadExts := true)
  let consts := env.constants.toList.toArray.filter fun (n, _) =>
    (moduleOf env n).map packageModule |>.getD false
  let fwd ← buildGraph env consts
  let csimp := csimpTheorems env
  let spans ← IO.ofExcept (readSpans (← IO.FS.readFile anchorsF))
  if spans.isEmpty then failures := failures.push "no anchor span derived"
  let index := stringIndex consts
  let mut testNames := #[]
  for t in tests do testNames := testNames ++ (← testModuleNames env index t)
  if testNames.isEmpty then failures := failures.push "the test modules name nothing"
  for p in frozenPrefixes do
    unless env.header.moduleNames.any (p.isPrefixOf ·) do
      failures := failures.push s!"frozen-stack prefix {p} matches no module"
  let frozen (m : Name) : Bool := frozenPrefixes.any (·.isPrefixOf m)
  let census (m : Name) : Bool := censusPrefix.isPrefixOf m || m == `Main
  let act : CoreM (Array String × Array Name × Verdict) := do
    let ws ← runWitnesses env csimp consts fwd testNames spans
    let pop ← population env csimp consts fun m => m.getRoot == `SeLe4n && !census m && !frozen m
    let censusRoots := consts.filterMap fun (n, _) =>
      if (moduleOf env n).map census |>.getD false then some (owner n) else none
    let anchored ← anchoredAmong env spans pop
    let roots := constantRoots env csimp consts ++ censusRoots ++ testNames ++ anchored
    return (ws, pop, classify fwd pop roots)
  let ((ws, pop, v), _) ← act.toIO coreCtx { env }
  failures := failures ++ ws
  if pop.isEmpty then failures := failures.push "empty population"
  IO.println s!"theorem liveness: {mods.size} modules, {tests.size} test modules, {pop.size} theorems classified, {v.unrooted.size} unrooted ({v.unreferenced.size} named by nothing)"
  if args.contains "--print" then
    for n in v.unrooted do
      let m := (moduleOf env n).getD .anonymous
      IO.println s!"UNROOTED\t{n}\t{m}\t{if v.unreferenced.contains n then "unreferenced" else "chained"}"
  let pins ← IO.ofExcept (readPins (← IO.FS.readFile pinsF))
  IO.println s!"pinned: {pins.size}"
  failures := failures ++ reconcile v.unrooted pins
  for f in failures do IO.eprintln s!"FAIL: {f}"
  if failures.isEmpty then
    IO.println "theorem-liveness gate: PASS"
    return 0
  return 1
