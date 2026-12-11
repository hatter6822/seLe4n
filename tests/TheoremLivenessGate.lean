/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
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
anchors match), `--snippets` (the Tier 3 Lean surface modules, the roots of
the `lakefile.toml` libraries rooted under `tests/`) and `--pins`.  A name a
snippet module uses is an anchor, the same class as an anchor's matched line,
never a code root (WS-SX SX47, D75).  An anchor-only theorem fails the gate
unless it is pinned with the reason it is kept (a claim, a security-relevant
result), is a closed statement, or is named by a kept theorem
(`anchorOnlyUnkept`, WS-SX SX49): an anchor that pins a theorem nothing else
uses is no root.  `--print` lists, with each one's module and
source lines, the unrooted theorems, those live only through an anchor (a
matched line or a snippet module's name), and each exact copy of another classified theorem (its type
equal up to bound and universe names) beside the theorem it copies.  The
gate fails on each such copy the duplicate-exemption file
(`--duplicate-exemptions`) does not name with its reason, and on a
frozen-stack copy it does not name (`duplicateFailures`, WS-SX SX50).

`scanModule` runs in a process of its own per module (`--scan M`, this
executable), several at once: every test and snippet module, every library
module whose `.ilean` records a use outside a declaration (an `example`), the
witness module, and then, until none is left, every library module holding a
`sourceRefs` candidate into a theorem no code root reaches yet.  A candidate
the module's source does not confirm is dropped, so a verdict never rests on
the `.ilean`'s collapse of a local into one of the module's constants.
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

-- The test-module `example` witness: `simp` closes this goal with
-- `exampleRootedWitness`, which nothing names, and the `example` leaves no
-- constant; only its elaborated term holds the lemma.
example (n : Nat) : SeLe4n.Testing.TheoremLivenessWitnesses.exampleWitnessValue n = n := by simp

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
    let o := owner env n
    let thm := (env.find? o).any isTheoremInfo
    if !thm || csimp.contains o || Meta.isInstanceCore env o then out := out.push o
  return out

/-- The witness run: this module's theorems classified with its own constant
roots and the real test-module, `example` and anchor roots, each verdict
compared with the one its name states.  `exampleNames` are the `example`
roots, of test and library modules alike.  Returns the failures. -/
def runWitnesses (env : Environment) (csimp : NameHashSet) (consts : Array (Name × ConstantInfo))
    (fwd : Std.HashMap Name (Array Name)) (testNames exampleNames snippetNames : Array Name)
    (spans : Std.HashMap String (Array (Nat × Nat))) : CoreM (Array String) := do
  let W := witnessModule
  let mine := consts.filter fun (n, _) =>
    moduleOf env n == some W || moduleOf env n == some frozenWitnessModule
  let frozen := (· == frozenWitnessModule)
  let pop ← population env csimp mine fun m => !frozen m
  let ownRoots := constantRoots env csimp mine ++ testNames ++ (← implicitSimpRoots pop)
  let codeRoots := ownRoots ++ exampleNames
  let v := classify env fwd pop (codeRoots ++ (← anchoredAmong env spans pop) ++ snippetNames)
  let codeOnly := classify env fwd pop codeRoots
  let noExamples := classify env fwd pop ownRoots
  let mut out := #[]
  let w (s : String) : Name := W ++ s.toName
  for (s, unrooted, unreferenced) in [("unreferencedWitness", true, true),
      ("eq_handWrittenWitness", true, true),
      ("commentNamedWitness", true, true),
      ("chainedWitness", true, false), ("chainReferrer", true, true),
      ("referencedWitness", false, false), ("quotedWitness", false, false),
      ("testRootedWitness", false, false), ("anchoredWitness", false, false),
      ("sourceNamedWitness", false, false), ("rflSimpWitness", false, false),
      ("snippetNamedWitness", false, false), ("exampleRootedWitness", false, false),
      ("libraryExampleWitness", false, false)] do
    unless pop.contains (w s) do out := out.push s!"witness {s} is not in the population"
    if v.unrooted.contains (w s) != unrooted then
      out := out.push s!"witness {s}: unrooted is {!unrooted}, expected {unrooted}"
    if v.unreferenced.contains (w s) != unreferenced then
      out := out.push s!"witness {s}: unreferenced is {!unreferenced}, expected {unreferenced}"
  -- an anchor's line and a snippet's name root as anchors, never as code
  for s in ["anchoredWitness", "snippetNamedWitness"] do
    unless codeOnly.unrooted.contains (w s) do
      out := out.push s!"witness {s} is rooted without the anchors, expected anchor-only"
  -- an `example`'s elaborated term roots, and nothing else roots these two
  for s in ["exampleRootedWitness", "libraryExampleWitness"] do
    unless noExamples.unrooted.contains (w s) do
      out := out.push s!"witness {s} is rooted without the `example` roots, expected example-only"
  -- a `.ilean` candidate the source does not name is dropped, one it names is kept
  let named : Std.HashSet (Name × Name) := ({} : Std.HashSet (Name × Name)).insert (w "a", w "b")
  unless confirmed #[(w "a", w "b"), (w "a", w "c")] named == #[(w "a", w "b")] do
    out := out.push "confirmed kept a candidate the source does not name, or dropped one it names"
  let fz := frozenWitnessModule ++ `frozenWitness
  unless ← classifiable env csimp fz do out := out.push "frozenWitness is not classifiable"
  if pop.contains fz || v.unrooted.contains fz then out := out.push "frozenWitness was not excluded by its module"
  -- the pins compared both ways
  let r := reconcile #[w "a", w "b"] #[(toString (w "a"), "kept"), (toString (w "c"), "kept")]
  unless r.size == 2 && (r[0]!.startsWith "UNROOTED THEOREM") && (r[1]!.startsWith "STALE PIN") do
    out := out.push s!"reconcile witness: {r}"
  -- a pin may name an anchor-only theorem, and only while it is one
  unless (reconcile #[] #[(toString (w "c"), "kept")] #[w "c"]).isEmpty do
    out := out.push "reconcile refused a pin on an anchor-only theorem"
  if (reconcile #[] #[(toString (w "c"), "kept")] #[w "a"]).isEmpty then
    out := out.push "reconcile kept a pin on a theorem neither unrooted nor anchor-only"
  -- an anchor-only theorem is kept by a pin, or by a kept theorem that names it
  let toy : Std.HashMap Name (Array Name) := ({} : Std.HashMap Name (Array Name)).insert (w "a") #[w "b"]
  let r := anchorOnlyUnkept env toy #[] #[w "a", w "b", w "c"] #[(toString (w "a"), "kept")]
  unless r.size == 1 && r[0]!.startsWith s!"ANCHOR-ONLY THEOREM {w "c"}:" do
    out := out.push s!"anchor-only witness: {r}"
  unless (readPins "a\t").toOption.isNone && (readPins "a").toOption.isNone do
    out := out.push "readPins accepted a pin without a reason"
  unless (readPins "# a header line\na\tr\n").toOption == some #[("a", "r")] do
    out := out.push "readPins did not skip a comment line"
  -- exact copies: equal up to bound and universe names, and nothing coarser
  let dg := duplicateGroups env #[w "dupWitnessLeft", w "dupWitnessRight", w "dupWitnessNear"]
  unless dg == #[#[w "dupWitnessLeft", w "dupWitnessRight"]] do
    out := out.push s!"duplicate witness: {dg}"
  -- a frozen-stack copy is set aside only by its exemption, and the exemptions only shrink
  let fz (n : Name) : Bool := n == w "a"
  let r := duplicateFailures #[#[w "a", w "b"], #[w "c", w "d"]] fz
    #[(toString (w "a"), "kept"), (toString (w "e"), "kept")]
  unless r.size == 2 && r[0]!.startsWith s!"DUPLICATE THEOREM {w "d"}:" &&
      r[1]!.startsWith s!"STALE DUPLICATE EXEMPTION {w "e"}:" do
    out := out.push s!"duplicate exemption witness: {r}"
  let r := duplicateFailures #[#[w "a", w "b"]] fz #[]
  unless r.size == 1 && r[0]!.startsWith s!"UNEXEMPTED FROZEN DUPLICATE {w "a"}:" do
    out := out.push s!"unexempted frozen duplicate witness: {r}"
  -- an exemption sets aside the member it names outside the frozen stack too,
  -- and only that member: a third copy in the group is still reported
  let r := duplicateFailures #[#[w "c", w "d", w "e"]] fz #[(toString (w "d"), "kept")]
  unless r.size == 1 && r[0]!.startsWith s!"DUPLICATE THEOREM {w "e"}:" do
    out := out.push s!"exempted live duplicate witness: {r}"
  return out

/-- What a module scan returns, read back through `index`: the `example` roots
and the confirmed `(declaration, constant)` names, over owners. -/
structure Scanned where
  examples : Array Name := #[]
  named : Std.HashSet (Name × Name) := {}

/-- Scan each module in a process of its own (`--scan`, this executable), up to
`jobs` at a time.  A scan that fails is a failure, never an empty scan. -/
def scanAll (env : Environment) (index : Std.HashMap String Name) (ms : Array Name) (jobs := 4) :
    IO (Std.HashMap Name Scanned × Array String) := do
  let exe := (← IO.appPath).toString
  let mut out : Std.HashMap Name Scanned := {}
  let mut fails := #[]
  let mut i := 0
  while i < ms.size do
    let batch := ms.extract i (i + jobs)
    i := i + jobs
    let tasks ← batch.mapM fun m =>
      IO.asTask (IO.Process.output { cmd := exe, args := #["--scan", m.toString] })
    for m in batch, t in tasks do
      let o ← match t.get with
        | .ok o => pure o
        | .error e => fails := fails.push s!"scan of {m}: {e}"; continue
      if o.exitCode != 0 then
        fails := fails.push s!"scan of {m} failed: {o.stderr.trimAscii}"
        continue
      let mut r : Scanned := {}
      for line in o.stdout.splitOn "\n" do
        match line.splitOn "\t" with
        | ["E", x] => if let some x := index.get? x then r := { r with examples := r.examples.push (owner env x) }
        | ["S", d, x] =>
          if let (some d, some x) := (index.get? d, index.get? x) then
            r := { r with named := r.named.insert (owner env d, owner env x) }
        | _ => pure ()
      out := out.insert m r
  return (out, fails)

def main (args : List String) : IO UInt32 := do
  -- a module scan, run by `scanAll` in a process of its own
  if let some m := argOf args "--scan" then
    initSearchPath (← findSysroot)
    let (ex, named) ← scanModule m.toName
    for x in ex do IO.println s!"E\t{x}"
    for (d, x) in named do IO.println s!"S\t{d}\t{x}"
    return 0
  let (some modsF, some testsF, some anchorsF, some snippetsF, some pinsF, some dupExemptF) :=
      (argOf args "--mods", argOf args "--tests", argOf args "--anchors", argOf args "--snippets",
        argOf args "--pins", argOf args "--duplicate-exemptions")
    | IO.eprintln "usage: theorem_liveness_gate --mods F --tests F --anchors F --snippets F --pins F \
        --duplicate-exemptions F [--print]"
      return 2
  initSearchPath (← findSysroot)
  let mods := (← nonEmptyLines modsF).map String.toName
  let tests := (← nonEmptyLines testsF).map String.toName
  let snippets := (← nonEmptyLines snippetsF).map String.toName
  let mut failures : Array String := #[]
  -- a failed derivation is not an empty one
  if mods.isEmpty then failures := failures.push "no library module derived"
  if tests.isEmpty then failures := failures.push "no test module derived"
  if snippets.isEmpty then failures := failures.push "no snippet module derived"
  let env ← importModules (mods.map ({ module := · })) {} (loadExts := true)
  let consts := env.constants.toList.toArray.filter fun (n, _) =>
    (moduleOf env n).map packageModule |>.getD false
  let index := stringIndex consts
  let mut fwd ← buildGraph env consts
  -- another module's constant as recorded; the module's own only once confirmed
  let mut candidates : Std.HashMap Name (Array (Name × Name)) := {}
  let mut exampleMods : Array Name := #[witnessModule]
  for m in mods do
    let (cross, own, unowned) ← sourceRefs env index m
    fwd := addEdges fwd cross
    unless own.isEmpty do candidates := candidates.insert m own
    if unowned && m != witnessModule then exampleMods := exampleMods.push m
  let (scans, scanFails) ← scanAll env index (tests ++ snippets ++ exampleMods)
  failures := failures ++ scanFails
  let mut scanned : NameHashSet := {}
  for m in exampleMods do
    scanned := scanned.insert m
    fwd := addEdges fwd (confirmed (candidates.getD m #[]) ((scans.getD m {}).named))
  let testExamples := tests.foldl (fun a t => a ++ (scans.getD t {}).examples) #[]
  let snippetExamples := snippets.foldl (fun a t => a ++ (scans.getD t {}).examples) #[]
  let libraryExamples := exampleMods.foldl (fun a t => a ++ (scans.getD t {}).examples) #[]
  let csimp := csimpTheorems env
  let spans ← IO.ofExcept (readSpans (← IO.FS.readFile anchorsF))
  if spans.isEmpty then failures := failures.push "no anchor span derived"
  let mut testNames := #[]
  for t in tests do testNames := testNames ++ (← testModuleNames env index t)
  if testNames.isEmpty then failures := failures.push "the test modules name nothing"
  let mut snippetNames := #[]
  for t in snippets do snippetNames := snippetNames ++ (← testModuleNames env index t)
  if snippetNames.isEmpty then failures := failures.push "the snippet modules name nothing"
  for p in frozenPrefixes do
    unless env.header.moduleNames.any (p.isPrefixOf ·) do
      failures := failures.push s!"frozen-stack prefix {p} matches no module"
  let frozen (m : Name) : Bool := frozenPrefixes.any (·.isPrefixOf m)
  let census (m : Name) : Bool := censusPrefix.isPrefixOf m || m == `Main
  let print := args.contains "--print"
  let pins ← IO.ofExcept (readPins (← IO.FS.readFile pinsF))
  let exempt ← IO.ofExcept (readPins (← IO.FS.readFile dupExemptF))
  let act : CoreM (Array String × Array Name × Verdict × Array Name × Array String) := do
    let pop ← population env csimp consts fun m => m.getRoot == `SeLe4n && !census m && !frozen m
    let censusRoots := consts.filterMap fun (n, _) =>
      if (moduleOf env n).map census |>.getD false then some (owner env n) else none
    let anchored := (← anchoredAmong env spans pop) ++ snippetNames ++ snippetExamples
    let codeRoots := constantRoots env csimp consts ++ censusRoots ++ testNames ++ testExamples ++
      libraryExamples ++ (← implicitSimpRoots pop)
    -- confirm, module by module, every candidate into a theorem no code root
    -- reaches yet, until none is left: each confirmation can root more
    let inPop : NameHashSet := pop.foldl (·.insert ·) {}
    let mut fwd := fwd
    let mut scanned := scanned
    let mut scanFails := #[]
    repeat
      let live := closure env fwd codeRoots
      let need := mods.filter fun m => !scanned.contains m &&
        (candidates.getD m #[]).any fun (_, x) => inPop.contains x && !live.contains x
      if need.isEmpty then break
      let (more, fails) ← scanAll env index need
      scanFails := scanFails ++ fails
      for m in need do
        scanned := scanned.insert m
        fwd := addEdges fwd (confirmed (candidates.getD m #[]) ((more.getD m {}).named))
    let ws ← runWitnesses env csimp consts fwd testNames (testExamples ++ libraryExamples)
      (snippetNames ++ snippetExamples) spans
    let ws := ws ++ scanFails
    let v := classify env fwd pop (codeRoots ++ anchored)
    -- live only through an anchor: a matched line or a snippet module's name
    let unanchored := classify env fwd pop codeRoots
    let anchorOnly := unanchored.unrooted.filter (!v.unrooted.contains ·)
    -- the anchor-only rule: kept only as a claim, a closed statement or a
    -- security-relevant result, or as what one of those names
    let ws := ws ++ anchorOnlyUnkept env fwd v.unrooted anchorOnly pins
    -- exact copies, over the population and the frozen stack (WS-SX SX50)
    let dupPop ← population env csimp consts fun m => m.getRoot == `SeLe4n && !census m
    let groups := duplicateGroups env dupPop
    let ws := ws ++ duplicateFailures groups
      (fun n => (moduleOf env n).map frozen |>.getD false) exempt
    let mut report := #[]
    if print then
      let row (tag : String) (n : Name) (extra : String) : CoreM String := do
        let (a, b) := (← lineSpan n).getD (0, 0)
        return s!"{tag}\t{n}\t{(moduleOf env n).getD .anonymous}\t{a}\t{b}\t{extra}"
      for n in v.unrooted do
        let kind := if v.unreferenced.contains n then "unreferenced" else "chained"
        -- the unrooted and anchor-only theorems it names, which must go with it
        -- or stay with it
        let names := (fwd.getD n #[]).filter fun x => v.unrooted.contains x || anchorOnly.contains x
        -- a statement with no binder is a check of concrete definitions
        let closed := !((env.find? n).map (·.type.isForall) |>.getD true)
        report := report.push (← row "UNROOTED" n s!"{kind}\t{",".intercalate (names.toList.map toString)}\t{if closed then "closed" else "open"}")
      -- the anchor-only theorems each one names, which must go with it or stay
      -- with it, and whether it is a closed statement
      for n in anchorOnly do
        let names := (fwd.getD n #[]).filter anchorOnly.contains
        let closed := !((env.find? n).map (·.type.isForall) |>.getD true)
        report := report.push (← row "ANCHORONLY" n s!"{",".intercalate (names.toList.map toString)}\t{if closed then "closed" else "open"}")
      -- exact copies, each beside the first member of its group
      for g in groups do
        for n in g[1:] do
          report := report.push (← row "DUPLICATE" n (toString g[0]!))
    return (ws, pop, v, anchorOnly, report)
  let ((ws, pop, v, anchorOnly, report), _) ← act.toIO coreCtx { env }
  failures := failures ++ ws
  if pop.isEmpty then failures := failures.push "empty population"
  IO.println s!"theorem liveness: {mods.size} modules, {tests.size} test modules, {pop.size} theorems classified, {v.unrooted.size} unrooted ({v.unreferenced.size} named by nothing)"
  for r in report do IO.println r
  IO.println s!"pinned: {pins.size}"
  failures := failures ++ reconcile v.unrooted pins anchorOnly
  for f in failures do IO.eprintln s!"FAIL: {f}"
  if failures.isEmpty then
    IO.println "theorem-liveness gate: PASS"
    return 0
  return 1
