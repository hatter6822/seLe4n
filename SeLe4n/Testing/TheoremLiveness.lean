/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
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
  declaration that owns them.
* **The roots** are taken from code alone: every package constant that is not a
  theorem (each definition, structure and inductive), every instance and
  `@[csimp]` theorem, every constant of a `SeLe4n.Testing` module (the
  censuses), `Main`, what each test module names (its constants' references
  and its `.ilean`'s, which keep `#check` and `example`), and the declarations
  whose source lines a positive Tier 0–3 anchor matches.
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
values name, and every constant its `.ilean` records a use of, since `#check`
and `example` leave no constant.  A module whose `.olean` or `.ilean` is absent
is refused: a module read as empty would root nothing. -/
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

/-- What each declaration of a library module names in its source, from the
module's `.ilean`: a use inside a declaration is an edge from that declaration,
so a lemma a `simp only [...]` list names without firing is still named.  A
module whose `.ilean` is absent is refused. -/
def sourceEdges (env : Environment) (index : Std.HashMap String Name) (m : Name) :
    IO (Array (Name × Name)) := do
  let ilean := (← findOLean m).withExtension "ilean"
  unless ← ilean.pathExists do throw (IO.userError s!"{m}: no .ilean; build it first")
  let il ← Server.Ilean.load ilean
  let mut out := #[]
  for (ident, info) in il.references.toList do
    if let .const _ s := ident then
      let some x := index.get? s | continue
      for u in info.usages do
        if let some p := index.get? u.parentDecl then out := out.push (owner env p, owner env x)
  return out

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
    if line.isEmpty then continue
    match line.splitOn "\t" with
    | [n, r] =>
      if r.trimAscii.isEmpty then throw s!"pin without a reason: {n}"
      out := out.push (n, r)
    | _ => throw s!"pin line is not `name<TAB>reason`: {line}"
  return out

/-- Both directions: an unrooted theorem the pins do not name is new, and a pin
that names no unrooted theorem is stale (the pins only shrink).  A pin may also
name an `anchorOnly` theorem, one live only through an anchor, which the
anchor-only rule has still to decide (WS-SX SX49); such a pin goes stale once
the theorem is gone or a code root reaches it. -/
def reconcile (unrooted : Array Name) (pins : Array (String × String))
    (anchorOnly : Array Name := #[]) : Array String := Id.run do
  let pinned : Std.HashSet String := pins.foldl (fun s p => s.insert p.1) {}
  let found : Std.HashSet String :=
    (unrooted ++ anchorOnly).foldl (fun s n => s.insert (toString n)) {}
  let mut out := #[]
  for n in unrooted do
    unless pinned.contains (toString n) do out := out.push s!"UNROOTED THEOREM {n}: nothing live names it"
  for (n, _) in pins do
    unless found.contains n do
      out := out.push s!"STALE PIN {n}: it is gone or a code root reaches it; remove the pin"
  return out

end SeLe4n.Testing.TheoremLiveness
