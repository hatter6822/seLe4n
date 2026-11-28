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
decide.  The gate fails unless every witness is reported as planted.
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
  return out
end SeLe4n.Testing.StateHoldWitnesses
