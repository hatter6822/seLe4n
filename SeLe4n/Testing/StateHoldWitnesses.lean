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

/-! ### One witness per construct

Each row of `constructRows` names the witness below that plants its rule: a
relation rule's witness is a hold the rule alone finds, a removal rule's a
case the rule alone clears (without it the default, may share, would hold). -/

private def W : Name := `stateHoldWitness
private def fap (f : Name) (ys : Array Nat) : IR.Expr := .fap (W ++ f) (ys.map fun i => .var (v i))
private def keep (a b : Nat) (r : Nat := 99) : FnBody :=
  .vdecl (v r) .object (.ctor pairCtor #[.var (v a), .var (v b)]) (.ret (.var (v r)))
private def fresh (x : Nat) (k : FnBody) : FnBody := .vdecl (v x) .object (.ctor pairCtor #[.erased, .erased]) k
private def fd (n : Name) (ps : Array IR.Param) (b : FnBody) : Decl := .fdecl (W ++ n) ps .object b {}

/-- The state kept live across a join point whose argument the continuation
computes after the join point is declared (`a := identity s; jmp j a`), the
join point writing its parameter: one alias hold. -/
def lateJoin : Decl := fd `lateJoin #[p 1]
  (.inc (v 1) 1 true false <|
   .jdecl ⟨9⟩ #[p 3] (.vdecl (v 4) .object (fap `consume #[3]) (keep 1 4))
     (.vdecl (v 2) .object (fap `identity #[1]) (.jmp ⟨9⟩ #[.var (v 2)])))

/-- A state built by `SystemState.mk` from a field whose type holds no state,
kept live while what `identity` returns of it is written: one alias hold. -/
def builtState : Decl := fd `builtState #[p 1]
  (.vdecl (v 2) .object (.ctor stateCtor #[.var (v 1)]) <|
   .inc (v 2) 1 true false <|
   .vdecl (v 3) .object (fap `identity #[2]) <|
   .vdecl (v 4) .object (fap `consume #[3]) (keep 2 4))

/-- A constructor over the state, written while the state stays live: a field hold. -/
def ctorHolder : Decl := fd `ctorHolder #[p 1]
  (.inc (v 1) 1 true false <|
   .vdecl (v 2) .object (.ctor pairCtor #[.var (v 1), .erased]) <|
   .vdecl (v 3) .object (fap `consume #[2]) (keep 1 3))

/-- A cell reused for a constructor over the state, written while the state is live. -/
def reuseHolder : Decl := fd `reuseHolder #[p 1]
  (.inc (v 1) 1 true false <| fresh 2 <|
   .vdecl (v 3) .object (.reset 2 (v 2)) <|
   .vdecl (v 4) .object (.reuse (v 3) pairCtor false #[.var (v 1), .erased]) <|
   .vdecl (v 5) .object (fap `consume #[4]) (keep 1 5))

/-- A reset token of the state, written while the state is live: the token is
a scalar or the cell of a value no other holds, so no hold. -/
def resetHolder : Decl := fd `resetHolder #[p 1]
  (.inc (v 1) 1 true false <|
   .vdecl (v 2) .object (.reset 1 (v 1)) <|
   .vdecl (v 3) .object (fap `consume #[2]) (keep 1 3))

/-- A field of a constructor built here, over the state and a fresh cell: the
fresh cell's field, written while the state is live, is no hold. -/
def knownField : Decl := fd `knownField #[p 1]
  (.inc (v 1) 1 true false <| fresh 2 <|
   .vdecl (v 3) .object (.ctor pairCtor #[.var (v 1), .var (v 2)]) <|
   .vdecl (v 4) .object (.proj 1 (v 3)) <|
   .inc (v 4) 1 true false <|
   .vdecl (v 5) .object (fap `consume #[4]) (keep 1 5))

/-- A scalar read from the state (`e`), boxed and written while the state is
live: a scalar holds no storage, so no hold. -/
def scalarRead (n : Name) (e : IR.Expr) : Decl := fd n #[p 1]
  (.inc (v 1) 1 true false <|
   .vdecl (v 2) .usize e <|
   .vdecl (v 3) .object (.box .usize (v 2)) <|
   .vdecl (v 4) .object (fap `consume #[3]) (keep 1 4))

/-- A box of the state, written while the state is live: a field hold. -/
def boxHolder : Decl := fd `boxHolder #[p 1]
  (.inc (v 1) 1 true false <|
   .vdecl (v 2) .object (.box .object (v 1)) <|
   .vdecl (v 3) .object (fap `consume #[2]) (keep 1 3))

/-- Literals written while the state is live: fresh, and holding no state. -/
def litWriter : Decl := fd `litWriter #[p 1]
  (.inc (v 1) 1 true false <|
   .vdecl (v 2) .object (.lit (.str "s")) <|
   .vdecl (v 3) .object (.lit (.num 7)) <|
   .vdecl (v 4) .object (fap `consumeFirst #[2, 3]) (keep 1 4))

/-- `writer` writes its parameter in place by `body`; `writerCaller` passes it
the state and keeps the state live: one state hold. -/
def writer (n : Name) (body : FnBody) : Decl := fd n #[p 1] body
def writerCaller (n w : Name) : Decl := fd n #[p 1]
  (.inc (v 1) 1 true false <| .vdecl (v 2) .object (fap w #[1]) (keep 1 2))

/-- A uniqueness test, a tag write, a scalar field write: each a write in place. -/
def sharedTester : Decl := writer `sharedTester (.vdecl (v 2) .uint8 (.isShared (v 1)) (.ret (.var (v 1))))
def tagWriter : Decl := writer `tagWriter (.setTag (v 1) 1 (.ret (.var (v 1))))
def usetWriter : Decl := writer `usetWriter
  (.vdecl (v 2) .usize (.lit (.num 0)) <| .uset (v 1) 0 (v 2) (.ret (.var (v 1))))
def ssetWriter : Decl := writer `ssetWriter
  (.vdecl (v 2) .uint64 (.lit (.num 0)) <| .sset (v 1) 1 0 (v 2) .uint64 (.ret (.var (v 1))))

/-- Count changes and a free are no write: `counter` counts its parameter up
and down, `deleter` frees it; passing the live state to either is no hold. -/
def counter : Decl := writer `counter (.inc (v 1) 1 true false <| .dec (v 1) 1 true false (.ret (.var (v 1))))
def deleter : Decl := writer `deleter (.del (v 1) (fresh 2 (.ret (.var (v 2)))))
def nowhere : Decl := writer `nowhere .unreachable

/-- Two values read from one constant, one written while the other is live:
both are the constant's storage, so one alias hold. -/
def constant : Decl := .fdecl (W ++ `constant) #[] .object (fresh 1 (.ret (.var (v 1)))) {}
def constantReader : Decl := fd `constantReader #[p 1]
  (.vdecl (v 2) .object (fap `constant #[]) <|
   .vdecl (v 3) .object (fap `constant #[]) <|
   .vdecl (v 4) .object (fap `consume #[3]) (keep 2 4))

/-- A closure over the state (of `identity2`, which consumes nothing), kept
live while the state is written: a field hold. -/
def identity2 : Decl := fd `identity2 #[p 1, p 2] (.ret (.var (v 1)))
def closureKeeper : Decl := fd `closureKeeper #[p 1]
  (.inc (v 1) 1 true false <|
   .vdecl (v 2) .object (.pap (W ++ `identity2) #[.var (v 1)]) <|
   .vdecl (v 3) .object (fap `consume #[1]) (keep 2 3))

/-- What a closure over the state returns, written while the state is live:
its callee is unseen (its types decide the application), so its result may be
what it captured: one alias hold. -/
def closureResult : Decl := fd `closureResult #[p 1]
  (.inc (v 1) 1 true false <|
   .vdecl (v 2) .object (.pap (W ++ `identity2) #[.var (v 1)]) <|
   .vdecl (v 5) .object (.lit (.num 0)) <|
   .vdecl (v 3) .object (.ap (v 2) #[.var (v 5)]) <|
   .vdecl (v 4) .object (fap `consume #[3]) (keep 1 4))

/-- A field write that stores the state into a fresh cell, the cell written
while the state is live: one alias hold. -/
def setStorer : Decl := fd `setStorer #[p 1]
  (.inc (v 1) 1 true false <| fresh 2 <|
   .set (v 2) 0 (.var (v 1)) <|
   .vdecl (v 3) .object (fap `consume #[2]) (keep 1 3))

/-- A callee that stores its second parameter into its first; its caller
writes the first while the second (the state) is live: one alias hold, and two
state holds on the callee itself (it writes the cell its caller keeps, and the
value it stores there is of that cell's class). -/
def storer : Decl := fd `storer #[p 1, p 2] (.set (v 1) 0 (.var (v 2)) (fresh 3 (.ret (.var (v 3)))))
def storeCaller : Decl := fd `storeCaller #[p 1]
  (.inc (v 1) 1 true false <| fresh 2 <|
   .inc (v 2) 1 true false <|
   .vdecl (v 3) .object (fap `storer #[2, 1]) <|
   .vdecl (v 4) .object (fap `consume #[2]) (keep 1 4))

/-- A hold inside a case alternative. -/
def caseHolder : Decl := fd `caseHolder #[p 1]
  (.inc (v 1) 1 true false <|
   .case `Prod (v 1) .object #[.ctor pairCtor (.vdecl (v 2) .object (fap `consume #[1]) (keep 1 2)),
     .default (.ret (.var (v 1)))])

/-- `pairWriter x₁ x₂` writes its first parameter while the second is live. -/
def pairWriter (n : Name) : Decl := fd n #[p 1, p 2] (.vdecl (v 3) .object (fap `consume #[1]) (keep 2 3))
/-- Calls `pairWriter` with the state and a fresh cell (`same`: the state twice). -/
def pairCaller (n w : Name) (same : Bool) : Decl := fd n #[p 1]
  (.inc (v 1) 1 true false <| fresh 2 <|
   .vdecl (v 3) .object (fap w #[1, if same then 1 else 2]) (.ret (.var (v 3))))

/-- An extern's result holds what its signature says: `Array.push` of the
state onto a fresh array, written while the state is live (its type argument
passed erased): one alias hold. -/
def externHolder (ps : Nat) : Decl := fd `externHolder #[p 1]
  (.inc (v 1) 1 true false <| fresh 2 <|
   .vdecl (v 3) .object (.fap ``Array.push ((List.replicate (ps - 2) Arg.erased).toArray ++ #[.var (v 2), .var (v 1)])) <|
   .vdecl (v 4) .object (fap `consume #[3]) (keep 1 4))

/-- A root writing the state while a join parameter is live that every jump
passes a `Nat`: the parameter's type is its arguments', so it holds no state
and shares nothing with the state, though a root's parameters may share. -/
def joinTyped : Decl := fd `joinTyped #[p 1, p 2]
  (.jdecl ⟨9⟩ #[p 3] (.vdecl (v 4) .object (fap `consume #[1]) (keep 3 4)) (.jmp ⟨9⟩ #[.var (v 2)]))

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

/-- A witness's verdict: the failures so far and the witnesses run. -/
def expect (out : Array String × Array String) (what : String) (ok : Bool) : Array String × Array String :=
  (if ok then out.1 else out.1.push s!"witness not reported as planted: {what}", out.2.push what)

def holdKeys (r : Report) : List (String × String × String × Nat) :=
  (tally r.holds).toList.map fun h => (h.kind, h.caller, h.callee, h.count)

/-- Every planted witness, run through the gate's own analysis: the failures,
and the witnesses run. -/
def runWitnesses : CoreM (Array String × Array String) := do
  let mut out : Array String × Array String := (#[], #[])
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
  let jt := W ++ `joinTyped
  let r ← run #[consume, joinTyped] [jt] [(jt, typedMono jt #[stateTy, .const ``Nat []])]
  out := expect out "a join parameter's type is its arguments'" r.holds.isEmpty
  -- one witness per construct (`constructRows`)
  let k (n : Name) : String := toString (W ++ n)
  let one (kind : String) (f g : Name) : List (String × String × String × Nat) := [(kind, k f, k g, 1)]
  let r ← run #[consume, identity, lateJoin] [W ++ `lateJoin]
  out := expect out "a join argument computed after the join point" (holdKeys r == one "alias" `lateJoin `consume)
  let r ← run #[consume, identity, builtState] [W ++ `builtState] [(W ++ `builtState, typedMono (W ++ `builtState) #[.const ``Nat []])]
  out := expect out "a state built from fields that hold no state" (holdKeys r == one "alias" `builtState `consume)
  let r ← run #[consume, ctorHolder] [W ++ `ctorHolder]
  out := expect out "a constructor holds its arguments" (holdKeys r == one "field" `ctorHolder `consume)
  let r ← run #[consume, reuseHolder] [W ++ `reuseHolder]
  out := expect out "a reused cell holds its arguments" (holdKeys r == one "field" `reuseHolder `consume)
  let r ← run #[consume, resetHolder] [W ++ `resetHolder]
  out := expect out "a reset token shares no storage" r.holds.isEmpty
  let r ← run #[consume, knownField] [W ++ `knownField]
  out := expect out "a field of a constructor built here is its argument" r.holds.isEmpty
  let r ← run #[consume, scalarRead `uprojRead (.uproj 0 (v 1))] [W ++ `uprojRead]
  out := expect out "a scalar field read holds no storage" r.holds.isEmpty
  let r ← run #[consume, scalarRead `sprojRead (.sproj 0 0 (v 1))] [W ++ `sprojRead]
  out := expect out "a scalar read at an offset holds no storage" r.holds.isEmpty
  let r ← run #[consume, scalarRead `unboxRead (.unbox (v 1))] [W ++ `unboxRead]
  out := expect out "an unboxed scalar holds no storage" r.holds.isEmpty
  let r ← run #[consume, boxHolder] [W ++ `boxHolder]
  out := expect out "a box of a value is that value" (holdKeys r == one "field" `boxHolder `consume)
  let r ← run #[consumeFirst, litWriter] [W ++ `litWriter]
  out := expect out "a literal is fresh and holds no state" r.holds.isEmpty
  for (wd, what) in [(sharedTester, "a uniqueness test is a write"), (tagWriter, "a tag write is a write"),
      (usetWriter, "a word field write is a write"), (ssetWriter, "a scalar field write is a write")] do
    let c := wd.name.appendAfter "Caller"
    let r ← run #[wd, writerCaller (c.replacePrefix W .anonymous) (wd.name.replacePrefix W .anonymous)] [c]
    out := expect out what (holdKeys r == [("state", toString c, toString wd.name, 1)])
  let mut quiet := true
  for wd in [counter, deleter, nowhere] do
    let c := wd.name.appendAfter "Caller"
    let r ← run #[wd, writerCaller (c.replacePrefix W .anonymous) (wd.name.replacePrefix W .anonymous)] [c]
    quiet := quiet && r.holds.isEmpty
  out := expect out "a count change, a free and an unreachable body are no write" quiet
  let r ← run #[consume, constant, constantReader] [W ++ `constantReader]
  out := expect out "two values read from one constant may share" (holdKeys r == one "alias" `constantReader `consume)
  let r ← run #[consume, identity2, closureKeeper] [W ++ `closureKeeper]
  out := expect out "a closure holds what it captured" (holdKeys r == one "field" `closureKeeper `consume)
  let r ← run #[consume, identity2, closureResult] [W ++ `closureResult]
    [(W ++ `closureResult, typedMono (W ++ `closureResult) #[stateTy])]
  out := expect out "a closure's result may be what it captured" (holdKeys r == one "alias" `closureResult `consume)
  let r ← run #[consume, setStorer] [W ++ `setStorer]
  out := expect out "a field write stores its value" (holdKeys r == one "alias" `setStorer `consume)
  let r ← run #[consume, storer, storeCaller] [W ++ `storeCaller]
  out := expect out "a value a callee stores into another is shared"
    ((holdKeys r).length == 2 && (holdKeys r).contains ("alias", k `storeCaller, k `consume, 1) &&
     (holdKeys r).contains ("state", k `storeCaller, k `storer, 2))
  let r ← run #[consume, caseHolder] [W ++ `caseHolder]
  out := expect out "a hold in a case alternative" (holdKeys r == one "state" `caseHolder `consume)
  let r ← run #[consume, pairWriter `rootPair] [W ++ `rootPair]
  out := expect out "the parameters of a root may share" (holdKeys r == one "alias" `rootPair `consume)
  let r ← run #[consume, pairWriter `disjointPair, pairCaller `disjointCaller `disjointPair false] [W ++ `disjointCaller]
  out := expect out "parameters every caller passes disjoint are distinct" r.holds.isEmpty
  let r ← run #[consume, pairWriter `sharedPair, pairCaller `sharedCaller `sharedPair true] [W ++ `sharedCaller]
  out := expect out "parameters a caller passes sharing values are one class" (holdKeys r == one "alias" `sharedPair `consume)
  match findEnvDecl (← getEnv) ``Array.push with
  | some ext@(.extern _ ps _ _) =>
    let r ← run #[consume, ext, externHolder ps.size] [W ++ `externHolder]
    out := expect out "an extern's result holds what its signature says" (holdKeys r == one "alias" `externHolder `consume)
  | _ => out := expect out "an extern's result holds what its signature says" false
  let bx := W ++ `boxedApplier ++ `_boxed
  let r ← run #[applier bx] [bx] [(W ++ `boxedApplier, applierMono (W ++ `boxedApplier) (.const ``Nat []))]
  out := expect out "a boxed wrapper is decided by its base's mono body" (r.byType == 1 && r.unresolved.isEmpty)
  let sp := Name.mkStr (W ++ `holder ++ `_at_ ++ W ++ `caller) "spec_0"
  let r ← run #[consume, .fdecl sp #[p 1] .object (.vdecl (v 2) .object (fap `consume #[1]) (keep 1 2)) {}] [sp]
  out := expect out "a specialisation is read like any declaration" (holdKeys r == [("state", toString sp, k `consume, 1)])
  return out

/-- The type analysis's witnesses, run in an environment without the kernel
(the gate passes one that imports only `Init`): one answer per question,
whatever was asked before.  The failures. -/
def runTypeWitnesses : CoreM (Array String × Array String) := do
  let w := `stateHoldWitness
  let mut out : Array String × Array String := (#[], #[])
  unless ← declareWitnessTypes do
    return (#["witness types not declared: the environment already has a state type"], #[])
  let wr : Lean.Expr := .const (w ++ `Wrapper) []
  let (b, _) ← (mayHoldState wr).run {}
  out := expect out "a type holding the state in a field" b
  let (b, _) ← (do let _ ← mayHoldWith false wr; mayHoldState wr).run {}
  out := expect out "a closure-mode answer does not decide a later state query" b
  let (b, _) ← (do let _ ← mayHoldState (.const (w ++ `Outer) []); mayHoldState (.const (w ++ `Inner) [])).run {}
  out := expect out "an answer found under an enclosing type's cut is not kept" b
  return out
/-- A row of the construct table: an IR construct (`declTags`), or a rule
over several, with its transfer rule and the witness that plants it. -/
structure ConstructRow where
  tag : String
  rule : String
  witness : String

/-- Every construct the analysis reads, its rule and its witness.  The gate
fails on a construct of the IR with no row, and on a row whose witness did not
run. -/
def constructRows : Array ConstructRow := #[
  ⟨"Decl.fdecl", "its body is read; its summary, destructive positions and parameter classes are one least fixpoint over every body", "a hold"⟩,
  ⟨"Decl.extern", "its signature decides what its result may share and which positions it writes, failing closed where it does not line up; its result may also be the global atom; it may store any argument into any other", "an extern's result holds what its signature says"⟩,
  ⟨"Param.owned", "its own atom; a root's, an export's or a closure target's parameters are one class with each other and the global atom, another's as its callers pass", "the parameters of a root may share"⟩,
  ⟨"Param.borrowed", "live throughout the body, never a destructive position", "a borrowed state passed to a destructive consumer"⟩,
  ⟨"Name.boxed", "a `_boxed` wrapper's closure applications are decided by its base declaration's mono body", "a boxed wrapper is decided by its base's mono body"⟩,
  ⟨"Name.specialisation", "read like any declaration, by its own mono body", "a specialisation is read like any declaration"⟩,
  ⟨"Arg.var", "the variable's atoms", "a hold"⟩,
  ⟨"Arg.erased", "no value: relates nothing", "an extern's result holds what its signature says"⟩,
  ⟨"VarType.scalar", "a scalar holds no storage (removal)", "a scalar field read holds no storage"⟩,
  ⟨"FnBody.vdecl", "binds its expression's rule; the stores a call makes relate values only after it", "an extern's result holds what its signature says"⟩,
  ⟨"FnBody.jdecl", "its body is read with what is bound before it and its parameters, and with every store of the body", "a state written under a join parameter's name while the original is live"⟩,
  ⟨"FnBody.jmp", "each argument flows into its parameter, wherever the argument was computed", "a join argument computed after the join point"⟩,
  ⟨"FnBody.set", "a write of its target; the stored value and the target become one class", "a field write stores its value"⟩,
  ⟨"FnBody.setTag", "a write of its target", "a tag write is a write"⟩,
  ⟨"FnBody.uset", "a write of its target", "a word field write is a write"⟩,
  ⟨"FnBody.sset", "a write of its target", "a scalar field write is a write"⟩,
  ⟨"FnBody.inc", "no write, no relation", "a count change, a free and an unreachable body are no write"⟩,
  ⟨"FnBody.dec", "no write, no relation", "a count change, a free and an unreachable body are no write"⟩,
  ⟨"FnBody.del", "no write, no relation", "a count change, a free and an unreachable body are no write"⟩,
  ⟨"FnBody.case", "each alternative is read", "a hold in a case alternative"⟩,
  ⟨"Alt.ctor", "its body is read", "a hold in a case alternative"⟩,
  ⟨"Alt.default", "its body is read", "a hold in a case alternative"⟩,
  ⟨"FnBody.ret", "the returned variable's atoms make the summary", "a returned argument written while the original is live"⟩,
  ⟨"FnBody.unreachable", "relates nothing", "a count change, a free and an unreachable body are no write"⟩,
  ⟨"Expr.ctor", "a fresh atom and every argument's; `SystemState.mk` is never state-free", "a constructor holds its arguments"⟩,
  ⟨"Rule.constructedState", "no rule makes a value built by `SystemState.mk` state-free", "a state built from fields that hold no state"⟩,
  ⟨"Expr.reset", "a write of the value it resets; the token is a scalar or a cell no other value holds, so a fresh atom (removal)", "a reset token shares no storage"⟩,
  ⟨"Expr.reuse", "a fresh atom, the token's and every argument's", "a reused cell holds its arguments"⟩,
  ⟨"Expr.proj", "its parent's atoms", "a field written while its parent is live"⟩,
  ⟨"Rule.knownField", "a field of a constructor built here and never set is that argument (removal)", "a field of a constructor built here is its argument"⟩,
  ⟨"Expr.uproj", "its parent's atoms; a scalar has none", "a scalar field read holds no storage"⟩,
  ⟨"Expr.sproj", "its parent's atoms; a scalar has none", "a scalar read at an offset holds no storage"⟩,
  ⟨"Expr.fap", "a fresh atom and each argument the callee's summary relates to its result; the callee's stores; its destructive positions are writes", "a hold"⟩,
  ⟨"Rule.constant", "a constant's value is the global atom", "two values read from one constant may share"⟩,
  ⟨"Expr.pap", "a fresh atom holding every captured argument; the target's destructive positions are writes, and a capture at one is a hold", "a closure built over the state"⟩,
  ⟨"Rule.captured", "a closure holds what it captured", "a closure holds what it captured"⟩,
  ⟨"Expr.ap", "the closure's atoms; flow-resolved, each target's summary, stores and writes; otherwise an unseen callee: every argument, the global atom, any store, every write", "a closure's result may be what it captured"⟩,
  ⟨"Rule.applicationByType", "an application its mono types decide passes no argument that may hold the state (removal)", "a closure application its types decide"⟩,
  ⟨"Rule.applicationByFlow", "an application flow resolves takes its targets' rules", "a closure application flow resolves"⟩,
  ⟨"Rule.worstCallee", "an application neither decides is its worst callee, and fails unless that makes no hold", "an unresolved closure application"⟩,
  ⟨"Rule.noMono", "a declaration with no mono body fails closed", "a closure application with no mono body"⟩,
  ⟨"Expr.box", "a fresh atom and the value's", "a box of a value is that value"⟩,
  ⟨"Expr.unbox", "the value's atoms; a scalar has none", "an unboxed scalar holds no storage"⟩,
  ⟨"Expr.lit.num", "a fresh atom holding no state (removal)", "a literal is fresh and holds no state"⟩,
  ⟨"Expr.lit.str", "a fresh atom holding no state (removal)", "a literal is fresh and holds no state"⟩,
  ⟨"Expr.isShared", "a write of the value it tests", "a uniqueness test is a write"⟩,
  ⟨"Rule.joinType", "a join parameter's types are its arguments' (removal)", "a join parameter's type is its arguments'"⟩,
  ⟨"Rule.disjointParams", "parameters every caller passes disjoint values are distinct atoms (removal)", "parameters every caller passes disjoint are distinct"⟩,
  ⟨"Rule.sharedParams", "parameters some caller passes sharing values are one class", "parameters a caller passes sharing values are one class"⟩,
  ⟨"Rule.calleeStores", "a callee's stores between its parameters join its caller's arguments", "a value a callee stores into another is shared"⟩,
  ⟨"Rule.typeScope", "a value whose type cannot hold the state has no atoms (the scope: storage that may contain the state)", "a field that cannot hold the state, written while its state-carrying parent is live, is no hold"⟩,
  ⟨"Rule.pin", "the holds found against the pinned list, both ways", "an unpinned hold fails"⟩]

end SeLe4n.Testing.StateHoldWitnesses
