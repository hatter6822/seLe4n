/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import Lean

/-!
# Theorem liveness

The analysis behind the theorem-liveness gate (`tests/TheoremLivenessGate.lean`,
WS-SX SX46, D74).  A hand-written theorem is **live** when a root reaches it
along the reference graph, and the gate fails on any other theorem outside the
frozen stack that the pin file does not name.

* **The graph** is read from the built environment: each constant names what
  `Expr.getUsedConstants` finds in its type and value, and what a definition
  names by a quoted name (`` `n ``), the census lists' form.  Generated
  children (an abstracted `_proof_N`, a matcher, an equation lemma, ...), each
  identified from the environment's records (`generated`), fold into the
  declaration that owns them.  What a declaration names in its source but no
  term keeps (a lemma in a `simp only` list that never fires) is added from
  the `.ilean`s: a use of another module's constant as the `.ilean` records
  it, a use of the module's own constant only once the declaration's own
  source is seen to name it (`sourceRefs`, `scanModule`).
* **The roots** are taken from code alone: every package constant that is not a
  theorem (each definition, structure and inductive), every instance and
  `@[csimp]` theorem, every constant of a `SeLe4n.Testing` module (the
  censuses), `Main`, what each test module names (its constants' references,
  its `.ilean`'s, which keep `#check`, and the elaborated terms of its
  `example`s, which no file keeps), what a library module's `example`s'
  elaborated terms name, and the declarations whose source lines a positive
  Tier 0–3 anchor matches.
* **The population** is every theorem a package library module declares with a
  source range, outside the frozen stack's modules, that is neither an
  instance, a `@[csimp]` lemma nor a structure projection.
-/

open Lean

namespace SeLe4n.Testing.TheoremLiveness

/-- Whether the elaborator or compiler generated `n` beneath the declaration
its name extends, decided from the environment's own records, never from the
spelling of a name component: an auxiliary recursor (`casesOn`, `recOn`,
`brecOn`, `below`, a constructor's `elim`), a `noConfusion`, a matcher or a
match equation, a declaration beneath a matcher (its equations and splitter),
a reserved name (the equation lemmas `eq_N`, `eq_def` and `eq_unfold`, the
functional induction and case principles, `congr_simp`, `else_eq`, which Lean
realises on demand and forbids a user to declare), or a name with a component
the frontend never accepts from a user: one that begins with `_` (an
abstracted `_proof_N`, a compiler stage, a `_private` prefix's inside aside)
or is numeric.  A hand-written theorem whose name merely begins `eq_` or
`match_` is none of these.  Anything this cannot identify is kept as a
declaration of its own and classified, so a generated kind it misses is
classified, never hidden (fail closed). -/
def generated (env : Environment) (n : Name) : Bool :=
  let user := (privateToUserName? n).getD n
  isAuxRecursor env n || isNoConfusion env n || Meta.isMatcherCore env n ||
    Meta.Match.isMatchEqnTheorem env n || Meta.isMatcherCore env n.getPrefix ||
    isReservedName env n || user.isInternal ||
    (match user with | .num .. => true | _ => false)

/-- The declaration a generated constant belongs to: the nearest prefix of its
name that is not `generated`. -/
partial def owner (env : Environment) (n : Name) : Name :=
  if n.getPrefix != .anonymous && generated env n then owner env n.getPrefix else n

/-- The name an expression quotes, when it is one built by `ToExpr Name`
(`Name.mkStrN`, `Name.str`, `Name.num`, `Name.anonymous`). -/
partial def nameLit? (e : Expr) : Option Name :=
  let args := e.getAppArgs
  let strLit : Expr → Option String := fun a => match a.consumeMData with
    | .lit (.strVal s) => some s
    | _ => none
  match e.getAppFn.consumeMData with
  | .const ``Name.anonymous _ => if args.isEmpty then some .anonymous else none
  | .const ``Name.str _ =>
    if h : args.size = 2 then (nameLit? args[0]).bind fun p => (strLit args[1]).map (.str p) else none
  | .const ``Name.num _ =>
    if h : args.size = 2 then
      (nameLit? args[0]).bind fun p => match args[1].consumeMData with
        | .lit (.natVal k) => some (.num p k)
        | _ => none
    else none
  | .const (.str ``Name s) _ =>
    if s.startsWith "mkStr" && (s.drop 5).toString.toNat? == some args.size && args.size > 0 then
      args.foldlM (init := Name.anonymous) fun p a => (strLit a).map (.str p)
    else none
  | _ => none

/-- Every name a value quotes. -/
def quotedNames (e : Expr) : IO (Array Name) := do
  let out ← IO.mkRef (#[] : Array Name)
  e.forEach' fun x => do
    match x.getAppFn with
    | .const (.str ``Name _) _ =>
      match nameLit? x with
      | some n => out.modify (·.push n); return false
      | none => return true
    | _ => return true
  out.get

/-- Whether a declaration is a theorem. -/
def isTheoremInfo (ci : ConstantInfo) : Bool := ConstantKind.ofConstantInfo ci == .thm

/-- The constants one declaration names: its type's and value's constants, and
the names a definition quotes that resolve to a constant. -/
def namesOf (env : Environment) (ci : ConstantInfo) : IO (Array Name) := do
  let mut out := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then
    out := out ++ v.getUsedConstants
    unless isTheoremInfo ci do
      for n in ← quotedNames v do
        if env.contains n then out := out.push n
  return out

/-- The module a constant was imported from. -/
def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- A package module: the kernel library's, its executables' (`Main`). -/
def packageModule (m : Name) : Bool := m.getRoot == `SeLe4n || m == `Main

/-- The reference graph over owners: each package declaration's owner and the
package owners it names, every owner present as a key.  `consts` is every
package constant. -/
def buildGraph (env : Environment) (consts : Array (Name × ConstantInfo)) :
    IO (Std.HashMap Name (Array Name)) := do
  let mut fwd : Std.HashMap Name (Array Name) := {}
  for (n, ci) in consts do
    let o := owner env n
    let mut seen : Std.HashSet Name := {}
    for r in ← namesOf env ci do
      let ro := owner env r
      if ro == o || seen.contains ro then continue
      if !((moduleOf env ro).map packageModule |>.getD false) then continue
      seen := seen.insert ro
    fwd := fwd.alter o fun x => some ((x.getD #[]) ++ seen.toArray)
  return fwd

/-- Everything the roots reach. -/
def closure (env : Environment) (fwd : Std.HashMap Name (Array Name)) (roots : Array Name) :
    NameHashSet := Id.run do
  let mut live : NameHashSet := {}
  let mut stack := roots.map (owner env)
  while h : stack.size > 0 do
    let x := stack.back
    stack := stack.pop
    if live.contains x then continue
    live := live.insert x
    for y in fwd.getD x #[] do
      unless live.contains y do stack := stack.push y
  return live

/-- Every constant `consts` holds, by its `toString` (the spelling `.ilean`
records). -/
def stringIndex (consts : Array (Name × ConstantInfo)) : Std.HashMap String Name :=
  consts.foldl (fun m (n, _) => m.insert (toString n) n) {}

/-- What one test module names: every constant its own constants' types and
values name, and every constant its `.ilean` records a use of, inside a
declaration or outside every one, since `#check` and `example` leave no
constant.  What an `example`'s elaborated terms hold beyond its syntax comes
from `scanModule`.  A module whose `.olean` or `.ilean` is absent is refused: a
module read as empty would root nothing. -/
def testModuleNames (env : Environment) (index : Std.HashMap String Name) (m : Name) :
    IO (Array Name) := do
  let olean ← findOLean m
  unless ← olean.pathExists do throw (IO.userError s!"{m}: no .olean; build it first")
  let (md, _) ← readModuleData olean
  let mut out := #[]
  for ci in md.constants do out := out ++ (← namesOf env ci)
  let ilean := olean.withExtension "ilean"
  unless ← ilean.pathExists do throw (IO.userError s!"{m}: no .ilean; build it first")
  let il ← Server.Ilean.load ilean
  for (ident, info) in il.references.toList do
    if let .const _ s := ident then
      if !info.usages.isEmpty then
        if let some n := index.get? s then out := out.push n
  return out

/-- What the declarations of a library module name in its source, from the
module's `.ilean`, as `(declaration, constant)` pairs over owners, split by
whose constant it is, and whether the `.ilean` records a use outside every
declaration (an `example`, a `#check`).

* **Another module's constant**: the pair is an edge as recorded.
* **The module's own constant**: the pair is only a candidate.  Lean builds
  the `.ilean` by collapsing identifiers that share a binder's range into one
  (`Lean.Server.combineIdents`): a declaration's name with the local that
  stands for it while its body elaborates.  Under asynchronous elaboration two
  declarations' bodies can draw the same `FVarId`, so a local `h` of one
  declaration collapses into the constant another declaration's local stood
  for, and every use of `h` is recorded as a use of that constant.  The
  collapse can only land on a constant of the module itself, and it moves
  whenever the module is edited, so a candidate becomes an edge only once
  `scanModule` sees the declaration's own source name the constant.

A module whose `.ilean` is absent is refused. -/
def sourceRefs (env : Environment) (index : Std.HashMap String Name) (m : Name) :
    IO (Array (Name × Name) × Array (Name × Name) × Bool) := do
  let ilean := (← findOLean m).withExtension "ilean"
  unless ← ilean.pathExists do throw (IO.userError s!"{m}: no .ilean; build it first")
  let il ← Server.Ilean.load ilean
  let mut cross := #[]
  let mut own := #[]
  let mut unowned := false
  for (ident, info) in il.references.toList do
    if let .const im s := ident then
      for u in info.usages do
        -- a use whose parent is no constant sits outside every declaration,
        -- whatever it names: an `example`'s `simp` may still use a lemma
        let some p := index.get? u.parentDecl | unowned := true; continue
        let some x := index.get? s | continue
        let e := (owner env p, owner env x)
        if e.1 == e.2 then continue
        if im == m.toString then own := own.push e else cross := cross.push e
  return (cross, own, unowned)

/-- Add edges to the graph. -/
def addEdges (fwd : Std.HashMap Name (Array Name)) (es : Array (Name × Name)) :
    Std.HashMap Name (Array Name) :=
  es.foldl (fun g (a, b) => if a == b then g else g.alter a fun x => some ((x.getD #[]).push b)) fwd

/-- The `@[simp]` lemmas, of any simp set, that hold by definitional
unfolding: `simp` and `dsimp` apply them without leaving a reference in the
proof, so their use cannot be read off the graph, and they are roots. -/
def implicitSimpRoots (candidates : Array Name) : CoreM (Array Name) := do
  let mut sets := #[]
  for (_, ext) in (← Meta.simpExtensionMapRef.get).toList do sets := sets.push (← ext.getTheorems)
  candidates.filterM fun n => do
    if !(sets.any (·.isLemma (.decl n))) then return false
    Meta.isRflTheorem n

/-- The `@[csimp]` theorems. -/
def csimpTheorems (env : Environment) : NameHashSet :=
  (Compiler.CSimp.ext.getState env).thmNames.fold (fun s n => s.insert n) {}

/-- A theorem the gate classifies: hand-written (a source range of its own, not
generated beneath an owner), not an instance, a `@[csimp]` lemma or a
structure projection. -/
def classifiable (env : Environment) (csimp : NameHashSet) (n : Name) : CoreM Bool := do
  let some ci := env.find? n | return false
  unless isTheoremInfo ci do return false
  if owner env n != n || csimp.contains n || Meta.isInstanceCore env n then return false
  if (env.getProjectionFnInfo? n).isSome then return false
  return (← findDeclarationRanges? n).isSome

/-- The source line span `[first, last]` of a declaration, 1-based. -/
def lineSpan (n : Name) : CoreM (Option (Nat × Nat)) := do
  let some r ← findDeclarationRanges? n | return none
  return some (r.range.pos.line, r.range.endPos.line)

/-- The classifiable theorems among `consts` whose module `inScope` admits. -/
def population (env : Environment) (csimp : NameHashSet) (consts : Array (Name × ConstantInfo))
    (inScope : Name → Bool) : CoreM (Array Name) :=
  consts.filterMapM fun (n, _) => do
    let some m := moduleOf env n | return none
    if inScope m && (← classifiable env csimp n) then return some n else return none

/-- A module's source file, relative to the repository root. -/
def moduleFile (m : Name) : String :=
  "/".intercalate (m.components.map (·.toString (escape := false))) ++ ".lean"

/-- The anchor spans (`scripts/theorem_anchor_lines.py`): one
`path<TAB>first<TAB>last` per line, grouped by path. -/
def readSpans (text : String) : Except String (Std.HashMap String (Array (Nat × Nat))) := do
  let mut out : Std.HashMap String (Array (Nat × Nat)) := {}
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    match line.splitOn "\t" with
    | [p, a, b] =>
      let (some a, some b) := (a.toNat?, b.toNat?) | throw s!"anchor span is not numeric: {line}"
      out := out.alter p fun x => some ((x.getD #[]).push (a, b))
    | _ => throw s!"anchor span line is not `path<TAB>first<TAB>last`: {line}"
  return out

/-- The members of `candidates` whose source span a positive anchor matches. -/
def anchoredAmong (env : Environment) (spans : Std.HashMap String (Array (Nat × Nat)))
    (candidates : Array Name) : CoreM (Array Name) :=
  candidates.filterM fun n => do
    let some m := moduleOf env n | return false
    let some ss := spans.get? (moduleFile m) | return false
    let some (a, b) ← lineSpan n | return false
    return ss.any fun (x, y) => x ≤ b && a ≤ y

/-- The verdict on a population. -/
structure Verdict where
  /-- Population members no root reaches, sorted. -/
  unrooted : Array Name
  /-- Of those, the ones no other declaration names at all. -/
  unreferenced : NameHashSet

/-- Classify `population` against `roots` over the graph `fwd`. -/
def classify (env : Environment) (fwd : Std.HashMap Name (Array Name)) (population roots : Array Name) :
    Verdict :=
  let live := closure env fwd roots
  let referenced : NameHashSet := fwd.fold (fun s _ ys => ys.foldl (·.insert ·) s) {}
  let unrooted := (population.filter (!live.contains ·)).qsort Name.lt
  { unrooted, unreferenced := unrooted.foldl (fun s n => if referenced.contains n then s else s.insert n) {} }

/-- The pin file: one `name<TAB>reason` per line, the reason non-empty.  A name
is a constant's `toString` (a private one keeps its `_private` prefix). -/
def readPins (text : String) : Except String (Array (String × String)) := do
  let mut out := #[]
  for line in text.splitOn "\n" do
    if line.isEmpty || line.startsWith "#" then continue
    match line.splitOn "\t" with
    | [n, r] =>
      if r.trimAscii.isEmpty then throw s!"pin without a reason: {n}"
      out := out.push (n, r)
    | _ => throw s!"pin line is not `name<TAB>reason`: {line}"
  return out

/-- Both directions: an unrooted theorem the pins do not name is new, and a pin
that names no unrooted theorem is stale (the pins only shrink).  An unrooted
theorem is reported as needing a decision, never as dead: that nothing names a
theorem says it has no root, not that it states nothing.  A theorem that states
a kernel guarantee is rooted by a census (a `SeLe4n.Testing` registry, the
decision record review keeps honest); any other is deleted with its reason (a
helper lemma, or a property a kept theorem implies, the implication checked).
The gate cannot tell a guarantee from a helper, and decides neither
(WS-SX SX49, D76).  A pin may also
name an `anchorOnly` theorem, one live only through an anchor, with the reason
the anchor-only rule keeps it (`anchorOnlyUnkept`); such a pin goes stale once
the theorem is gone or a code root reaches it. -/
def reconcile (unrooted : Array Name) (pins : Array (String × String))
    (anchorOnly : Array Name := #[]) : Array String := Id.run do
  let pinned : Std.HashSet String := pins.foldl (fun s p => s.insert p.1) {}
  let found : Std.HashSet String :=
    (unrooted ++ anchorOnly).foldl (fun s n => s.insert (toString n)) {}
  let mut out := #[]
  for n in unrooted do
    unless pinned.contains (toString n) do out := out.push s!"UNROOTED THEOREM {n}: no root reaches it; it needs a census \
      entry if it states a kernel guarantee, or deletion with a reason (a helper lemma, or a \
      property a kept theorem implies)"
  for (n, _) in pins do
    unless found.contains n do
      out := out.push s!"STALE PIN {n}: it is gone or a code root reaches it; remove the pin"
  return out

/-- The anchor-only rule (WS-SX SX49, D75).  An anchor that pins a theorem
nothing else uses is circular: it keeps the theorem alive and nothing more.  An
anchor-only theorem is kept only when it is pinned with its reason (a claim the
claim index or the specification names, or a security-relevant result), is a
closed statement (a build-time check of concrete definitions), or is named by a
kept theorem: the closure of the pinned theorems, unrooted or anchor-only, and
of the closed anchor-only ones.  Returns a failure for each other one, which asks
for a decision, never a deletion: a guarantee is rooted by a census, and only a
helper or an implied property is deleted, with its reason (WS-SX SX49, D76). -/
def anchorOnlyUnkept (env : Environment) (fwd : Std.HashMap Name (Array Name))
    (unrooted anchorOnly : Array Name) (pins : Array (String × String)) : Array String := Id.run do
  let pinned : Std.HashSet String := pins.foldl (fun s p => s.insert p.1) {}
  let closed (n : Name) : Bool := !((env.find? n).map (·.type.isForall) |>.getD true)
  let seeds := unrooted.filter (pinned.contains <| toString ·) ++
    anchorOnly.filter fun n => pinned.contains (toString n) || closed n
  let kept := closure env fwd seeds
  let mut out := #[]
  for n in anchorOnly do
    unless kept.contains n do
      out := out.push s!"ANCHOR-ONLY THEOREM {n}: only an anchor reaches it, and an anchor \
        is no root; it needs a census entry if it states a kernel guarantee, or deletion with a \
        reason (a helper lemma, or a property a kept theorem implies), or a pin with the reason \
        it is kept"
  return out

/-! ## What a module's source names, elaborated

`scanModule` reads one module's source with Lean's own parser and elaborator,
in an environment that imports the module itself, so each of its declarations
is already present and none is elaborated again:

* each `example` is elaborated, and the constants of its elaborated terms are
  kept: `example` leaves no constant, and its `.ilean` records only what its
  syntax names, never the lemma a `simp` call chose;
* each declaration's identifiers are resolved with `resolveGlobalName` in the
  scope the commands before it set, and credited to the declarations the
  command declares, which confirms or refutes a `sourceRefs` candidate;
* the commands that set that scope (`namespace`, `section`, `open`,
  `variable`, ...) are elaborated; every other command is skipped.

An `example` or scope command that fails to elaborate is refused: a failed
derivation is not an empty one. -/

/-- Whether a command is an `example`, bare or under `in` combinators. -/
partial def isExampleCommand (stx : Syntax) : Bool :=
  if stx.getKind == ``Parser.Command.declaration then
    stx[1].getKind == ``Parser.Command.example
  else if stx.getKind == ``Parser.Command.in then isExampleCommand stx[2]
  else false

/-- A command that only sets the scope the commands after it elaborate and
resolve names in. -/
def isScopeCommand (stx : Syntax) : Bool :=
  stx.getKind ∈ [``Parser.Command.namespace, ``Parser.Command.section, ``Parser.Command.end,
    ``Parser.Command.open, ``Parser.Command.export, ``Parser.Command.variable,
    ``Parser.Command.universe, ``Parser.Command.set_option, ``Parser.Command.omit,
    ``Parser.Command.include]

/-- A `local` or `scoped` syntax extension (`local macro`, `local notation`,
...): the module's `.olean` does not export it, so the scan elaborates it again
to parse the commands after it. -/
def isLocalSyntaxCommand (stx : Syntax) : Bool :=
  stx.getKind ∈ [``Parser.Command.macro, ``Parser.Command.syntax, ``Parser.Command.macro_rules,
    ``Parser.Command.notation, ``Parser.Command.mixfix, ``Parser.Command.elab,
    ``Parser.Command.elab_rules] &&
  stx.getArgs.any fun a => a.getKind == ``Parser.Term.attrKind && !a[0].isNone

/-- Every identifier a piece of syntax holds. -/
partial def identifiers (stx : Syntax) (acc : Array Name := #[]) : Array Name :=
  match stx with
  | .ident _ _ n _ => acc.push n
  | .node _ _ args => args.foldl (fun a s => identifiers s a) acc
  | _ => acc

/-- The constants the elaborated terms of some info trees hold: each term with
the metavariable assignments of its context, and each tactic goal with the
assignments after the tactic ran, which is the proof the tactic built. -/
def termConstants (trees : Array Elab.InfoTree) : NameHashSet := Id.run do
  let mut out : NameHashSet := {}
  for tree in trees do
    out := tree.foldInfo (init := out) fun ci i acc =>
      match i with
      | .ofTermInfo ti =>
        (instantiateMVarsCore ci.mctx ti.expr).1.getUsedConstants.foldl (·.insert ·) acc
      | .ofTacticInfo ti => ti.goalsBefore.foldl (init := acc) fun acc g =>
        (instantiateMVarsCore ti.mctxAfter (mkMVar g)).1.getUsedConstants.foldl (·.insert ·) acc
      | _ => acc
  return out

/-- The scan's running state. -/
structure ScanState where
  cmd : Elab.Command.State
  /-- The info trees of the `example`s elaborated so far. -/
  exampleTrees : Array Elab.InfoTree := #[]
  /-- `(declaration, constant)`: a constant a declaration's source resolves to. -/
  named : Array (Name × Name) := #[]

/-- Elaborate one command and refuse its errors. -/
def elabScanned (ictx : Parser.InputContext) (st : Elab.Command.State) (cmd : Syntax) :
    IO Elab.Command.State := do
  let ctx : Elab.Command.Context :=
    { cmdPos := cmd.getPos?.getD 0, fileName := ictx.fileName, fileMap := ictx.fileMap,
      snap? := none, cancelTk? := none }
  let .ok ((), st') ← (((Elab.Command.elabCommandTopLevel cmd) ctx).run st).toBaseIO
    | throw (IO.userError s!"{ictx.fileName}: the elaborator failed internally")
  for msg in st'.messages.toList do
    if msg.severity == .error then
      throw (IO.userError s!"{ictx.fileName}: {← msg.toString}")
  return st'

/-- One command of the scan.  `c in d` runs `c` for `d` alone. -/
partial def scanCommand (ictx : Parser.InputContext) (starts : Array (Nat × Name)) (s : ScanState)
    (cmd : Syntax) : IO ScanState := do
  let fresh (st : Elab.Command.State) : Elab.Command.State :=
    { st with messages := {}, infoState := { st.infoState with trees := {} } }
  if isExampleCommand cmd || isScopeCommand cmd then
    let st ← elabScanned ictx s.cmd cmd
    let trees := if isExampleCommand cmd then st.infoState.trees.toArray else #[]
    return { s with cmd := fresh st, exampleTrees := s.exampleTrees ++ trees }
  if isLocalSyntaxCommand cmd then
    -- under another main module, so the auxiliary declarations it adds do not
    -- clash with the ones the module's `.olean` already holds
    let main := s.cmd.env.mainModule
    let st ← elabScanned ictx { s.cmd with env := s.cmd.env.setMainModule (main ++ `scan) } cmd
    return { s with cmd := fresh { st with env := st.env.setMainModule main } }
  if cmd.getKind == ``Parser.Command.in then
    let st ← elabScanned ictx s.cmd cmd[0]
    let inner ← scanCommand ictx starts { s with cmd := fresh st } cmd[2]
    return { inner with cmd := s.cmd }
  if cmd.getKind == ``Parser.Command.declaration || cmd.getKind == ``Parser.Command.mutual then
    let (some a, some b) := (cmd.getPos?, cmd.getTailPos?) | return s
    let (la, lb) := ((ictx.fileMap.toPosition a).line, (ictx.fileMap.toPosition b).line)
    -- the declarations this command declares: those whose range starts inside it
    let decls := starts.filterMap fun (l, n) => if la ≤ l && l ≤ lb then some n else none
    let scope := s.cmd.scopes.head!
    let mut named := s.named
    for id in identifiers cmd do
      for (x, _) in ResolveName.resolveGlobalName s.cmd.env scope.opts scope.currNamespace
          scope.openDecls id do
        for d in decls do named := named.push (d, x)
    return { s with named }
  return s

/-- Scan module `m` (see the section's note): the package constants its
`example`s' elaborated terms hold, and `(declaration, constant)` for each
package constant a declaration's source resolves to.  Run it in a process of its own: it imports
`m`, whose declarations may clash with another test module's. -/
def scanModule (m : Name) : IO (Array Name × Array (Name × Name)) := do
  let env ← importModules #[{ module := m }] {} (loadExts := true)
  let env := env.setMainModule m
  let file := moduleFile m
  let input ← IO.FS.readFile file
  let ictx := Parser.mkInputContext input file
  let (_, ps, msgs) ← Parser.parseHeader ictx
  if msgs.hasErrors then throw (IO.userError s!"{file}: its header does not parse")
  let some mi := env.getModuleIdx? m | throw (IO.userError s!"{m}: not imported")
  let starts := env.header.moduleData[mi.toNat]!.constNames.filterMap fun n =>
    (declRangeExt.find? env n).map (·.range.pos.line, n)
  let opts := Elab.async.set {} false
  let mut s : ScanState := { cmd := { Elab.Command.mkState env {} opts with infoState := { enabled := true } } }
  let mut ps := ps
  repeat
    let scope := s.cmd.scopes.head!
    let pmctx := { env := s.cmd.env, options := scope.opts, currNamespace := scope.currNamespace,
                   openDecls := scope.openDecls }
    let (cmd, ps', msgs') := Parser.parseCommand ictx pmctx ps {}
    ps := ps'
    if msgs'.hasErrors then
      let pos := ictx.fileMap.toPosition (cmd.getPos?.getD 0)
      let text ← msgs'.toList.mapM (·.toString)
      throw (IO.userError s!"{file}:{pos.line}: a command does not parse: {String.intercalate "; " text}")
    if Parser.isTerminalCommand cmd then break
    s ← scanCommand ictx starts s cmd
  let pkg (n : Name) : Bool := (moduleOf env n).map packageModule |>.getD false
  let ex := (termConstants s.exampleTrees).fold (fun a n => if pkg n then a.push n else a) #[]
  return (ex, s.named.filter (pkg ·.2))

/-- Keep the candidates a source scan confirms: `named` holds
`(declaration, constant)` pairs over owners. -/
def confirmed (candidates : Array (Name × Name)) (named : Std.HashSet (Name × Name)) :
    Array (Name × Name) :=
  candidates.filter named.contains

/-! ## Exact copies

Two hand-written theorems whose elaborated types are equal up to bound-variable
names (Lean's `Expr` equality ignores binder names and annotations) and
universe-parameter names (the parameters are renamed by position) state the
same proposition: each one implies the other by `example : T := @other`, so
one of them is a copy that adds no claim (WS-SX SX50, D74).  The check runs
over the classifiable theorems outside the census modules, the frozen stack
included: a copy inside the frozen stack, or of a frozen-stack theorem, is kept
(the frozen stack is not dead code, WS-FZ) only while the exemption file names
it with its reason, and so is a copy outside it that a row of the plan is to
restate (WS-SX SX52, D78). -/

/-- A theorem's type with its universe parameters renamed `u0`, `u1`, ... by
position. -/
def normalizedType (ci : ConstantInfo) : Expr :=
  let lps := ci.levelParams
  ci.type.instantiateLevelParams lps
    ((List.range lps.length).map fun i => mkLevelParam (Name.mkSimple s!"u{i}"))

/-- The classes of `thms` with equal normalized types and at least two members,
each sorted by name, in the order of their first member. -/
def duplicateGroups (env : Environment) (thms : Array Name) : Array (Array Name) := Id.run do
  let mut byHash : Std.HashMap UInt64 (Array (Array Name × Expr)) := {}
  for n in thms do
    let some ci := env.find? n | continue
    let ty := normalizedType ci
    byHash := byHash.alter ty.hash fun cls? =>
      let cls := cls?.getD #[]
      match cls.findIdx? (·.2 == ty) with
      | some i => some (cls.modify i fun (ns, t) => (ns.push n, t))
      | none => some (cls.push (#[n], ty))
  let mut out := #[]
  for (_, cls) in byHash.toList do
    for (ns, _) in cls do
      if ns.size ≥ 2 then out := out.push (ns.qsort Name.lt)
  return out.qsort fun a b => Name.lt a[0]! b[0]!

/-- The failures the duplicate groups give.  A member the exemption file
names (`name<TAB>reason`) is set aside; a group that still has two members is
a copy to delete, its referrers repointed to the kept theorem.  An unnamed
frozen-stack member of a group needs an exemption with its reason, and is
reported as that alone rather than also counted as a copy; an exemption that
names no member of a group is stale (the exemptions only shrink). -/
def duplicateFailures (groups : Array (Array Name)) (frozen : Name → Bool)
    (exempt : Array (String × String)) : Array String := Id.run do
  let named : Std.HashSet String := exempt.foldl (fun s p => s.insert p.1) {}
  let mut used : Std.HashSet String := {}
  let mut out := #[]
  for g in groups do
    let mut rest := #[]
    for n in g do
      if named.contains (toString n) then used := used.insert (toString n); continue
      if frozen n then
        out := out.push s!"UNEXEMPTED FROZEN DUPLICATE {n}: its type equals {g.filter (· != n)}; \
          exempt it with its reason, or delete the copy"
        continue
      rest := rest.push n
    for c in rest[1:] do
      out := out.push s!"DUPLICATE THEOREM {c}: its type equals {rest[0]!}'s up to bound and \
        universe names; delete one copy and repoint its referrers to the theorem kept"
  for (n, _) in exempt do
    unless used.contains n do
      out := out.push s!"STALE DUPLICATE EXEMPTION {n}: it names no theorem with a copy; \
        remove the exemption"
  return out

end SeLe4n.Testing.TheoremLiveness
