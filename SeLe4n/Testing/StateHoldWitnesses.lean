/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Testing.StateHoldAnalysis

/-!
# The state-hold gate's planted witnesses

Synthetic IR declarations, with the mono bodies the compiler would record for
them, run through the same `analyseDecls` the gate runs over the kernel.  Each
plants one thing the gate must see: a hold, a closure built over the state, a
closure application nothing decides, one with no mono body, and one its types
decide; a callee's returned alias written while the original stays live (the
argument itself, and a projection of it); a field written while its parent
stays live, of a type other than the state; and a field its unique parent gave
up to be written back, which is no hold.  The gate fails unless every witness
is reported as planted.
-/

namespace SeLe4n.Testing.StateHoldWitnesses
open Lean IR SeLe4n.Testing.StateHoldAnalysis

private def v (i : Nat) : VarId := ⟨i⟩
private def p (i : Nat) : IR.Param := { x := v i, borrow := false, ty := .object }
private def stateCtor : CtorInfo := { name := ssName, cidx := 0, size := 1, usize := 0, ssize := 0 }
private def pairCtor : CtorInfo := { name := ``Prod.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }

/-- `consume x₁` updates the state in place: its parameter is destructive. -/
def consume : Decl :=
  .fdecl `stateHoldWitness.consume #[p 1] .object
    (.vdecl (v 2) .object (.reset 1 (v 1)) <|
     .vdecl (v 3) .object (.reuse (v 2) stateCtor false #[.var (v 1)]) <|
     .ret (.var (v 3))) {}

/-- `holder x₁` passes the state to `consume` and keeps it live: one hold. -/
def holder : Decl :=
  .fdecl `stateHoldWitness.holder #[p 1] .object
    (.vdecl (v 2) .object (.fap `stateHoldWitness.consume #[.var (v 1)]) <|
     .vdecl (v 3) .object (.ctor pairCtor #[.var (v 1), .var (v 2)]) <|
     .ret (.var (v 3))) {}

/-- `consumeCell x₁` updates a pair in place: its parameter is destructive of its
own value, not of the state. -/
def consumeCell : Decl :=
  .fdecl `stateHoldWitness.consumeCell #[p 1] .object
    (.vdecl (v 2) .object (.reset 2 (v 1)) <|
     .vdecl (v 3) .object (.reuse (v 2) pairCtor false #[.var (v 1), .var (v 1)]) <|
     .ret (.var (v 3))) {}

/-- `identity x₁` returns its argument. -/
def identity : Decl :=
  .fdecl `stateHoldWitness.identity #[p 1] .object (.ret (.var (v 1))) {}

/-- `projector x₁` returns its argument's first field. -/
def projector : Decl :=
  .fdecl `stateHoldWitness.projector #[p 1] .object
    (.vdecl (v 2) .object (.proj 0 (v 1)) <|
     .inc (v 2) 1 true false <|
     .ret (.var (v 2))) {}

/-- `aliasHolder x₁` writes what `callee` returned of the state while it keeps
the state live: one alias hold. -/
def aliasHolder (n callee : Name) : Decl :=
  .fdecl n #[p 1] .object
    (.inc (v 1) 1 true false <|
     .vdecl (v 2) .object (.fap callee #[.var (v 1)]) <|
     .vdecl (v 3) .object (.fap `stateHoldWitness.consume #[.var (v 2)]) <|
     .vdecl (v 4) .object (.ctor pairCtor #[.var (v 1), .var (v 3)]) <|
     .ret (.var (v 4))) {}

/-- `fieldHolder x₁` writes a field of its argument, counted up so the argument
keeps it, while the argument stays live: one field hold, of a pair's field. -/
def fieldHolder : Decl :=
  .fdecl `stateHoldWitness.fieldHolder #[p 1] .object
    (.vdecl (v 2) .object (.proj 0 (v 1)) <|
     .inc (v 2) 1 true false <|
     .vdecl (v 3) .object (.fap `stateHoldWitness.consumeCell #[.var (v 2)]) <|
     .vdecl (v 4) .object (.ctor pairCtor #[.var (v 1), .var (v 3)]) <|
     .ret (.var (v 4))) {}

/-- `retainer x₁` counts the state up, passes it to `consume` and keeps it: it
takes its own reference. -/
def retainer : Decl :=
  .fdecl `stateHoldWitness.retainer #[p 1] .object
    (.inc (v 1) 1 true false <|
     .vdecl (v 2) .object (.fap `stateHoldWitness.consume #[.var (v 1)]) <|
     .vdecl (v 3) .object (.ctor pairCtor #[.var (v 1), .var (v 2)]) <|
     .ret (.var (v 3))) {}

/-- `fieldTaker x₁` reads the state out of a pair without counting it up and
hands it to `retainer`, which counts it up, while the pair stays live: no local
count-up shows it, but the reference is shared, so one hold. -/
def fieldTaker : Decl :=
  .fdecl `stateHoldWitness.fieldTaker #[p 1] .object
    (.vdecl (v 2) .object (.proj 0 (v 1)) <|
     .vdecl (v 3) .object (.fap `stateHoldWitness.retainer #[.var (v 2)]) <|
     .set (v 1) 0 (.var (v 3)) <|
     .ret (.var (v 1))) {}

/-- `arrayKeeper x₁` takes an `Array SystemState`, a type no extern here writes
in place, reads an element out and consumes it while the array stays live: the
array's own type cannot be written, but the element it shares can, so one hold. -/
def arrayKeeper : Decl :=
  .fdecl `stateHoldWitness.arrayKeeper #[p 1] .object
    (.vdecl (v 2) .object (.proj 0 (v 1)) <|
     .inc (v 2) 1 true false <|
     .vdecl (v 3) .object (.fap `stateHoldWitness.consume #[.var (v 2)]) <|
     .vdecl (v 4) .object (.ctor pairCtor #[.var (v 1), .var (v 3)]) <|
     .ret (.var (v 4))) {}

/-- `joinTaker x₁` reads the state out of a pair without counting it up and
passes it to a join point that consumes it while the pair stays live: one hold
through the join. -/
def joinTaker : Decl :=
  .fdecl `stateHoldWitness.joinTaker #[p 1] .object
    (.vdecl (v 2) .object (.proj 0 (v 1)) <|
     .jdecl ⟨9⟩ #[p 3]
       (.vdecl (v 4) .object (.fap `stateHoldWitness.consume #[.var (v 3)]) <|
        .vdecl (v 5) .object (.ctor pairCtor #[.var (v 1), .var (v 4)]) <|
        .ret (.var (v 5)))
       (.jmp ⟨9⟩ #[.var (v 2)])) {}

/-- `boundaryFlow x₁` applies a closure that enters from outside the compiled
code (`Nat.succ`, known by its type alone) to the state it keeps live.  Its
declaration has a closure application over the state, so it is resolved by
flow; the outside closure's code is unseen, so the application is taken at its
worst callee, which would hold the state: unresolved. -/
def boundaryFlow : Decl :=
  .fdecl `stateHoldWitness.boundaryFlow #[p 1] .object
    (.vdecl (v 2) .object (.fap ``Nat.succ #[]) <|
     .inc (v 1) 1 true false <|
     .vdecl (v 3) .object (.ap (v 2) #[.var (v 1)]) <|
     .vdecl (v 4) .object (.ctor pairCtor #[.var (v 1), .var (v 3)]) <|
     .ret (.var (v 4))) {}

/-- `capturer x₁` builds a closure of `consume` over the state: one capture,
though it keeps nothing live. -/
def capturer : Decl :=
  .fdecl `stateHoldWitness.capturer #[p 1] .object
    (.vdecl (v 2) .object (.pap `stateHoldWitness.consume #[.var (v 1)]) <|
     .ret (.var (v 2))) {}

/-- `applier x₁ x₂` applies a closure it is handed to the state and keeps the
state live.  As a root, nothing tells the gate which closure it applies. -/
def applier (n : Name) : Decl :=
  .fdecl n #[p 1, p 2] .object
    (.vdecl (v 3) .object (.ap (v 1) #[.var (v 2)]) <|
     .vdecl (v 4) .object (.ctor pairCtor #[.var (v 2), .var (v 3)]) <|
     .ret (.var (v 4))) {}

open Lean.Compiler in
/-- The mono body of `applier`, its argument at type `argTy`. -/
def applierMono (n : Name) (argTy : Lean.Expr) : LCNF.Decl :=
  let f : FVarId := ⟨`stateHoldWitness.f⟩
  let s : FVarId := ⟨`stateHoldWitness.s⟩
  let r : FVarId := ⟨`stateHoldWitness.r⟩
  { name := n, levelParams := [], type := .forallE `f (.forallE `s argTy argTy .default)
      (.forallE `s argTy argTy .default) .default,
    params := #[{ fvarId := f, binderName := `f, type := .forallE `s argTy argTy .default, borrow := false },
                { fvarId := s, binderName := `s, type := argTy, borrow := false }],
    value := .code (.let { fvarId := r, binderName := `r, type := argTy, value := .fvar f #[.fvar s] }
      (.return r)),
    inlineAttr? := none }

/-- `caller x₁` hands `flowApplier` a closure of `consume` and keeps the state
live: the application inside resolves by flow to `consume`. -/
def caller : Decl :=
  .fdecl `stateHoldWitness.caller #[p 1] .object
    (.vdecl (v 2) .object (.pap `stateHoldWitness.consume #[]) <|
     .vdecl (v 3) .object (.fap `stateHoldWitness.flowApplier #[.var (v 2), .var (v 1)]) <|
     .vdecl (v 4) .object (.ctor pairCtor #[.var (v 1), .var (v 3)]) <|
     .ret (.var (v 4))) {}

def stateTy : Lean.Expr := .const kernelStateType []

private def bp (i : Nat) : IR.Param := { x := v i, borrow := true, ty := .object }

/-- A pair holding the state, and an array of states. -/
def statePairTy : Lean.Expr := mkApp2 (.const ``Prod [.succ .zero, .succ .zero]) stateTy (.const ``Nat [])
def stateArrayTy : Lean.Expr := .app (.const ``Array [.succ .zero]) stateTy

open Lean.Compiler in
/-- A mono body that only fixes `n`'s parameter types (`tys`); it returns its
first parameter. -/
def typedMono (n : Name) (tys : Array Lean.Expr) : LCNF.Decl :=
  let ps : Array LCNF.Param := tys.mapIdx fun i ty =>
    { fvarId := ⟨(`stateHoldWitness.x).appendIndexAfter i⟩, binderName := `x, type := ty, borrow := false }
  { name := n, levelParams := [], type := tys.foldr (fun ty b => .forallE `x ty b .default) (tys[0]!),
    params := ps, value := .code (.return ps[0]!.fvarId), inlineAttr? := none }

open Lean.Compiler in
/-- The mono body of `boundaryFlow`: one closure application over the state. -/
def boundaryFlowMono (n : Name) : LCNF.Decl :=
  let f : FVarId := ⟨`stateHoldWitness.f⟩
  let s : FVarId := ⟨`stateHoldWitness.s⟩
  let r : FVarId := ⟨`stateHoldWitness.r⟩
  let fty := Lean.Expr.forallE `s stateTy stateTy .default
  { name := n, levelParams := [], type := .forallE `f fty (.forallE `s stateTy stateTy .default) .default,
    params := #[{ fvarId := f, binderName := `f, type := fty, borrow := false },
                { fvarId := s, binderName := `s, type := stateTy, borrow := false }],
    value := .code (.let { fvarId := r, binderName := `r, type := stateTy, value := .fvar f #[.fvar s] }
      (.return r)),
    inlineAttr? := none }

/-- `borrowHolder x₁` takes the state borrowed, counts it up and passes it to
`consume`: its caller still holds it, so one hold, though nothing here uses it
after the call. -/
def borrowHolder : Decl :=
  .fdecl `stateHoldWitness.borrowHolder #[bp 1] .object
    (.inc (v 1) 1 true false <|
     .vdecl (v 2) .object (.fap `stateHoldWitness.consume #[.var (v 1)]) <|
     .ret (.var (v 2))) {}

/-- `joinHolder x₁` passes the state to a join point, which writes it under the
parameter's name while the original stays live there: one alias hold. -/
def joinHolder : Decl :=
  .fdecl `stateHoldWitness.joinHolder #[p 1] .object
    (.inc (v 1) 1 true false <|
     .jdecl ⟨9⟩ #[p 2]
       (.vdecl (v 3) .object (.fap `stateHoldWitness.consume #[.var (v 2)]) <|
        .vdecl (v 4) .object (.ctor pairCtor #[.var (v 1), .var (v 3)]) <|
        .ret (.var (v 4)))
       (.jmp ⟨9⟩ #[.var (v 1)])) {}

/-- `pairKeeper` takes the state (borrowed or owned, by `borrow`), puts it in a
pair that stays live, and passes it to `consume`: one hold either way (the
pair shares it; borrowed, the caller holds it too), never two. -/
def pairKeeper (n : Name) (borrow : Bool) : Decl :=
  .fdecl n #[if borrow then bp 1 else p 1] .object
    (.inc (v 1) 2 true false <|
     .vdecl (v 4) .object (.ctor pairCtor #[.var (v 1), .var (v 1)]) <|
     .vdecl (v 2) .object (.fap `stateHoldWitness.consume #[.var (v 1)]) <|
     .vdecl (v 5) .object (.ctor pairCtor #[.var (v 4), .var (v 2)]) <|
     .ret (.var (v 5))) {}

/-- `returnedFieldKeeper x₁` keeps a field a callee returned of the state
(`projector x₁`) live while it passes the state to `consume`: one hold. -/
def returnedFieldKeeper : Decl :=
  .fdecl `stateHoldWitness.returnedFieldKeeper #[p 1] .object
    (.inc (v 1) 1 true false <|
     .vdecl (v 2) .object (.fap `stateHoldWitness.projector #[.var (v 1)]) <|
     .vdecl (v 3) .object (.fap `stateHoldWitness.consume #[.var (v 1)]) <|
     .vdecl (v 4) .object (.ctor pairCtor #[.var (v 2), .var (v 3)]) <|
     .ret (.var (v 4))) {}

/-- `consumeFirst x₁ x₂` updates its first argument, the state, in place. -/
def consumeFirst : Decl :=
  .fdecl `stateHoldWitness.consumeFirst #[p 1, p 2] .object
    (.vdecl (v 3) .object (.reset 1 (v 1)) <|
     .vdecl (v 4) .object (.reuse (v 3) stateCtor false #[.var (v 2)]) <|
     .ret (.var (v 4))) {}

/-- `underApplier x₁ x₂` applies a closure it is handed to the state alone and
returns the closure that builds: the state is captured, not consumed here. -/
def underApplier (n : Name) : Decl :=
  .fdecl n #[p 1, p 2] .object
    (.vdecl (v 3) .object (.ap (v 1) #[.var (v 2)]) <|
     .ret (.var (v 3))) {}

open Lean.Compiler in
/-- The mono body of `underApplier`: a two-argument closure applied to one. -/
def underApplierMono (n : Name) (argTy : Lean.Expr) : LCNF.Decl :=
  let f : FVarId := ⟨`stateHoldWitness.f⟩
  let s : FVarId := ⟨`stateHoldWitness.s⟩
  let r : FVarId := ⟨`stateHoldWitness.r⟩
  let fn1 := Lean.Expr.forallE `t argTy argTy .default
  let fn2 := Lean.Expr.forallE `s argTy fn1 .default
  { name := n, levelParams := [], type := .forallE `f fn2 (.forallE `s argTy fn1 .default) .default,
    params := #[{ fvarId := f, binderName := `f, type := fn2, borrow := false },
                { fvarId := s, binderName := `s, type := argTy, borrow := false }],
    value := .code (.let { fvarId := r, binderName := `r, type := fn1, value := .fvar f #[.fvar s] }
      (.return r)),
    inlineAttr? := none }

/-- `underCaller x₁` hands `underApplier` a closure of `consumeFirst`. -/
def underCaller : Decl :=
  .fdecl `stateHoldWitness.underCaller #[p 1] .object
    (.vdecl (v 2) .object (.pap `stateHoldWitness.consumeFirst #[]) <|
     .vdecl (v 3) .object (.fap `stateHoldWitness.underApplier #[.var (v 2), .var (v 1)]) <|
     .ret (.var (v 3))) {}

/-- The types the type-analysis witnesses ask about, declared into an
environment without the kernel (`runTypeWitnesses`): a stand-in state type
holding only a `Nat` (no closure, so the two query modes disagree on what holds
it); `Wrapper`, which holds the state in a field; and `Outer`, holding an
`Inner` and the state, with `Inner` holding an `Outer`, so `Inner` carries the
state only through the type that encloses it when `Outer` is asked first.
`false` when the environment already has a state type. -/
def declareWitnessTypes : CoreM Bool := do
  if (← getEnv).contains kernelStateType then return false
  let w := `stateHoldWitness
  let ty1 : Lean.Expr := .sort (.succ .zero)
  let nat : Lean.Expr := .const ``Nat []
  let arrow (a b : Lean.Expr) : Lean.Expr := .forallE `a a b .default
  let wr := w ++ `Wrapper
  let ind (n : Name) (cty : Lean.Expr) : InductiveType := ⟨n, ty1, [⟨n ++ `mk, cty⟩]⟩
  addDecl (.inductDecl [] 0 [ind kernelStateType (arrow nat stateTy)] false)
  addDecl (.inductDecl [] 0 [ind wr (arrow stateTy (arrow nat (.const wr [])))] false)
  let o := w ++ `Outer
  let i := w ++ `Inner
  addDecl (.inductDecl [] 0 [ind o (arrow (.const i []) (arrow stateTy (.const o []))),
    ind i (arrow (.const o []) (.const i []))] false)
  return true

def run (decls : Array Decl) (roots : List Name)
    (mono : List (Name × Lean.Compiler.LCNF.Decl) := []) : CoreM Report :=
  analyseDecls decls (roots.foldl (·.insert ·) {}) fun n => pure ((mono.lookup n))

def expect (out : Array String) (what : String) (ok : Bool) : Array String :=
  if ok then out else out.push s!"witness not reported as planted: {what}"

def holdKeys (r : Report) : List (String × String × String × Nat) :=
  (tally r.holds).toList.map fun h => (h.kind, h.caller, h.callee, h.count)

/-- Every planted witness, run through the gate's own analysis: the failures. -/
def runWitnesses : CoreM (Array String) := do
  let mut out : Array String := #[]
  let w := `stateHoldWitness
  let r ← run #[consume, holder] [w ++ `holder]
  out := expect out "a hold" (holdKeys r == [("state", toString (w ++ `holder), toString (w ++ `consume), 1)])
  out := expect out "an unpinned hold fails" (!(reconcile (tally r.holds) #[]).isEmpty)
  out := expect out "a stale pin fails" (!(reconcile (tally r.holds)
    #[{ kind := "state", caller := "stateHoldWitness.holder", callee := "stateHoldWitness.consume", count := 2 }]).isEmpty)
  out := expect out "an exact pin passes" ((reconcile (tally r.holds)
    #[{ kind := "state", caller := "stateHoldWitness.holder", callee := "stateHoldWitness.consume", count := 1 }]).isEmpty)
  let r ← run #[consume, capturer] [w ++ `capturer]
  out := expect out "a closure built over the state" (holdKeys r == [("capture", toString (w ++ `capturer), toString (w ++ `consume), 1)])
  let h := w ++ `identityHolder
  let r ← run #[consume, identity, aliasHolder h (w ++ `identity)] [h]
  out := expect out "a returned argument written while the original is live"
    (holdKeys r == [("alias", toString h, toString (w ++ `consume), 1)])
  let h := w ++ `projectionHolder
  let r ← run #[consume, projector, aliasHolder h (w ++ `projector)] [h]
  out := expect out "a returned projection written while the original is live"
    (holdKeys r == [("alias", toString h, toString (w ++ `consume), 1)])
  let r ← run #[consumeCell, fieldHolder] [w ++ `fieldHolder]
  out := expect out "a field written while its parent is live"
    (holdKeys r == [("field", toString (w ++ `fieldHolder), toString (w ++ `consumeCell), 1)])
  let fh := w ++ `fieldHolder
  let natPair : Lean.Expr := mkApp2 (.const ``Prod [.succ .zero, .succ .zero]) (.const ``Nat []) (.const ``Nat [])
  let r ← run #[consumeCell, fieldHolder] [fh] [(fh, typedMono fh #[mkApp2 (.const ``Prod [.succ .zero, .succ .zero]) natPair stateTy])]
  out := expect out "a field that cannot hold the state, written while its state-carrying parent is live, is no hold"
    r.holds.isEmpty
  let ft := w ++ `fieldTaker
  let r ← run #[consume, retainer, fieldTaker] [ft] [(ft, typedMono ft #[statePairTy])]
  out := expect out "a field of the state taken by a callee that counts it up is a hold"
    ((holdKeys r).length == 2 && (holdKeys r).contains ("field", toString ft, toString (w ++ `retainer), 1) &&
     (holdKeys r).contains ("state", toString (w ++ `retainer), toString (w ++ `consume), 1))
  let ak := w ++ `arrayKeeper
  let r ← run #[consume, arrayKeeper] [ak] [(ak, typedMono ak #[stateArrayTy])]
  out := expect out "a state shared with a container whose own type cannot be written"
    (holdKeys r == [("field", toString ak, toString (w ++ `consume), 1)])
  let jt := w ++ `joinTaker
  let r ← run #[consume, joinTaker] [jt] [(jt, typedMono jt #[statePairTy])]
  out := expect out "a field of the state with no count-up that a join point takes"
    (holdKeys r == [("alias", toString jt, toString (w ++ `consume), 1)])
  let bf := w ++ `boundaryFlow
  let r ← run #[boundaryFlow] [bf] [(bf, boundaryFlowMono bf)]
  out := expect out "an outside closure in a flow-resolved declaration is taken at its worst callee"
    (r.unresolved.size == 1 && r.byFlow == 0)
  let a := w ++ `unresolvedApplier
  let r ← run #[applier a] [a] [(a, applierMono a stateTy)]
  out := expect out "an unresolved closure application" (r.unresolved.size == 1 && r.byLiveness == 0)
  let a := w ++ `monolessApplier
  let r ← run #[applier a] [a]
  out := expect out "a closure application with no mono body"
    (r.unresolved.size == 1 && r.unresolved.all (·.reason == "no mono body"))
  let a := w ++ `typedApplier
  let r ← run #[applier a] [a] [(a, applierMono a (.const ``Nat []))]
  out := expect out "a closure application its types decide"
    (r.byType == 1 && r.unresolved.isEmpty && r.holds.isEmpty)
  let a := w ++ `flowApplier
  let r ← run #[consume, applier a, caller] [w ++ `caller] [(a, applierMono a stateTy)]
  out := expect out "a closure application flow resolves"
    (r.byFlow == 1 && r.unresolved.isEmpty &&
     holdKeys r == [("state", toString (w ++ `caller), toString (a), 1), ("state", toString (a), toString (w ++ `consume), 1)])
  let r ← run #[consume, borrowHolder] [w ++ `borrowHolder]
  out := expect out "a borrowed state passed to a destructive consumer"
    (holdKeys r == [("state", toString (w ++ `borrowHolder), toString (w ++ `consume), 1)])
  let r ← run #[consume, joinHolder] [w ++ `joinHolder]
  out := expect out "a state written under a join parameter's name while the original is live"
    (holdKeys r == [("alias", toString (w ++ `joinHolder), toString (w ++ `consume), 1)])
  let hb := w ++ `borrowedPairKeeper
  let ho := w ++ `ownedPairKeeper
  let rb ← run #[consume, pairKeeper hb true] [hb]
  let ro ← run #[consume, pairKeeper ho false] [ho]
  out := expect out "a borrowed state kept in a live pair is one hold, not two" (rb.holds.size == 1)
  out := expect out "the owned and borrowed forms of one body count the same" (rb.holds.size == ro.holds.size)
  let r ← run #[consume, projector, returnedFieldKeeper] [w ++ `returnedFieldKeeper]
  out := expect out "a field a callee returned kept live while the state is written"
    (holdKeys r == [("alias", toString (w ++ `returnedFieldKeeper), toString (w ++ `consume), 1)])
  let a := w ++ `underApplier
  let r ← run #[consumeFirst, underApplier a, underCaller] [w ++ `underCaller] [(a, underApplierMono a stateTy)]
  out := expect out "an under-applied closure application captures the state"
    (r.byFlow == 1 && r.unresolved.isEmpty &&
     holdKeys r == [("capture", toString a, toString (w ++ `consumeFirst), 1)])
  return out

/-- The type analysis's witnesses, run in an environment without the kernel
(the gate passes one that imports only `Init`): one answer per question,
whatever was asked before.  The failures. -/
def runTypeWitnesses : CoreM (Array String) := do
  let w := `stateHoldWitness
  let mut out : Array String := #[]
  unless ← declareWitnessTypes do
    return #["witness types not declared: the environment already has a state type"]
  let wr : Lean.Expr := .const (w ++ `Wrapper) []
  let (b, _) ← (mayHoldState wr).run {}
  out := expect out "a type holding the state in a field" b
  let (b, _) ← (do let _ ← mayHoldWith false wr; mayHoldState wr).run {}
  out := expect out "a closure-mode answer does not decide a later state query" b
  let (b, _) ← (do let _ ← mayHoldState (.const (w ++ `Outer) []); mayHoldState (.const (w ++ `Inner) [])).run {}
  out := expect out "an answer found under an enclosing type's cut is not kept" b
  return out
end SeLe4n.Testing.StateHoldWitnesses
