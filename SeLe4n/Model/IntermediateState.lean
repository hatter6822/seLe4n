-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import SeLe4n.Model.State

/-!
# Q3-A: IntermediateState — Builder-Phase State with Invariant Witnesses

`IntermediateState` wraps `SystemState` and carries machine-checked proofs that
all Robin Hood hash tables satisfy the extended invariant (`invExt`), per-object
structural invariants hold (CNode `slotsUnique`, VSpaceRoot `mappings.invExt`),
and lifecycle metadata is consistent.

This is the formal foundation for the two-phase boot model: builder operations
construct an `IntermediateState` from `IntermediateState.empty` via a sequence
of `Builder.*` calls, each of which preserves all four invariant witnesses.

## Design

`IntermediateState` is a **wrapper**, not a new state type. All kernel
operations continue to work on `SystemState`; the builder wrappers simply carry
the proofs forward. This avoids duplicating kernel transition logic and ensures
that the frozen execution phase (Q5) can extract the inner `SystemState`.
-/

namespace SeLe4n.Model

open SeLe4n.Kernel.RobinHood

/-- Q3-A: Per-object slot invariant: every object in the object store that
holds capability slots — a CNode, a thread — has a well-formed slot store
(`KernelObject.slotsUnique`). -/
def perObjectSlotsInvariant (st : SystemState) : Prop :=
  ∀ (id : SeLe4n.ObjId) (o : KernelObject),
    st.objects[id]? = some o → o.slotsUnique

/-- Every state satisfies the per-object slot invariant: each slot store is
well formed by construction. -/
theorem perObjectSlotsInvariant_holds (st : SystemState) : perObjectSlotsInvariant st :=
  fun _ o _ => o.slotsUnique_holds

/-- The CNode reading of the per-object slot invariant. -/
theorem perObjectSlotsInvariant.cnode {st : SystemState} (h : perObjectSlotsInvariant st)
    {id : SeLe4n.ObjId} {cn : CNode} (hc : st.objects[id]? = some (.cnode cn)) : cn.slotsUnique :=
  h id _ hc

/-- Q3-A: Per-object VSpaceRoot mapping invariant: every VSpaceRoot in the
object store has `mappings.invExt`. -/
def perObjectMappingsInvariant (st : SystemState) : Prop :=
  ∀ (id : SeLe4n.ObjId) (vs : VSpaceRoot),
    st.objects[id]? = some (KernelObject.vspaceRoot vs) → vs.mappings.invExt

/-- Q3-A: Builder-phase state: all maps verified, all invariants carried.

The four proof fields guarantee:
1. **`hAllTables`** — the object table satisfies `invExtK`
   (invExt ∧ size < capacity ∧ 4 ≤ capacity; `allTablesInvExtK`).
2. **`hPerObjectSlots`** — for every CNode in the object store, its `slots`
   RHTable satisfies `slotsUnique` (invExt ∧ size < capacity ∧ 4 ≤ capacity).
3. **`hPerObjectMappings`** — for every VSpaceRoot in the object store, its
   `mappings` RHTable satisfies `invExt`.
4. **`hLifecycleConsistent`** — the ghost bookkeeping (the object index, the
   index set and the `objectTypes` metadata) agrees with the object store
   (`SystemState.bookkeepingAgrees`, WS-UC UC2). -/
structure IntermediateState where
  state : SystemState
  hAllTables : state.allTablesInvExtK
  hPerObjectSlots : perObjectSlotsInvariant state
  hPerObjectMappings : perObjectMappingsInvariant state
  hLifecycleConsistent : state.bookkeepingAgreesUnbounded

/-- Q3-A: The boot's empty object store satisfies the per-object CNode slots
invariant (vacuously — no objects exist). -/
theorem perObjectSlotsInvariant_bootEmpty :
    perObjectSlotsInvariant (SystemState.bootEmpty ()) := by
  unfold perObjectSlotsInvariant
  intro id cn h
  have hEmpty : (SystemState.bootEmpty ()).objects[id]? = none := by
    rw [SystemState.bootEmpty_objects]; exact RHTable.getElem?_empty _ _ _
  rw [hEmpty] at h; cases h

/-- Q3-A: The boot's empty object store satisfies the per-object VSpaceRoot
mappings invariant (vacuously — no objects exist). -/
theorem perObjectMappingsInvariant_bootEmpty :
    perObjectMappingsInvariant (SystemState.bootEmpty ()) := by
  unfold perObjectMappingsInvariant
  intro id vs h
  have hEmpty : (SystemState.bootEmpty ()).objects[id]? = none := by
    rw [SystemState.bootEmpty_objects]; exact RHTable.getElem?_empty _ _ _
  rw [hEmpty] at h; cases h

/-- Q3-A: **the boot builder's empty state**: the boot's empty `SystemState`
(`SystemState.bootEmpty`, its object and ASID tables boot-sized, WS-UC UC3) with
the builder's invariants.  It takes `()` and is never a module constant
(`never_extract`), so each boot that calls it builds its own tables and fills
them in place; no module initializer builds a boot-sized table for it. -/
@[noinline, never_extract]
def mkEmptyIntermediateState (_ : Unit) : IntermediateState where
  state := SystemState.bootEmpty ()
  hAllTables := SystemState.bootEmpty_allTablesInvExtK
  hPerObjectSlots := perObjectSlotsInvariant_bootEmpty
  hPerObjectMappings := perObjectMappingsInvariant_bootEmpty
  hLifecycleConsistent := SystemState.bootEmpty_bookkeepingAgreesUnbounded

/-- Q3-A: `mkEmptyIntermediateState` is well-formed. -/
theorem mkEmptyIntermediateState_valid :
    let e := (mkEmptyIntermediateState ())
    e.state.allTablesInvExtK ∧
    perObjectSlotsInvariant e.state ∧
    perObjectMappingsInvariant e.state ∧
    e.state.bookkeepingAgreesUnbounded :=
  ⟨(mkEmptyIntermediateState ()).hAllTables,
   (mkEmptyIntermediateState ()).hPerObjectSlots,
   (mkEmptyIntermediateState ()).hPerObjectMappings,
   (mkEmptyIntermediateState ()).hLifecycleConsistent⟩

end SeLe4n.Model
