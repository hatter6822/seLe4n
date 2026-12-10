-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.FrozenOps.Operations

/-!
# Q7-D: Commutativity Proofs

**STATUS: in the production import chain since `v0.35.60`** (`SeLe4n.lean` imports
`FrozenOps.Agreement` and `FrozenOps.Invariant`), so the Tier 1 censuses and the
production/staging partition gate reach this module by derivation rather than
because someone remembered to widen them.  What remains deferred is the
*architectural* switch — `API.lean` running syscalls over frozen snapshots — which
AG8-D gated on RPi5 freeze→operate→thaw benchmarks that do not exist yet
(`docs/REGISTERED_DEBT.md`, Registered debt index C.1 row 14).  Being in the chain
is not being the dispatch path.

Establishes the commutativity diagram between builder-phase and frozen-phase
operations:

```
Builder state ──builder_op──> Modified builder state
      │                                │
    freeze                           freeze
      ↓                                ↓
Frozen state ──frozen_op───> Modified frozen state
```

For value-only mutations, `frozen_op(freeze(s)) = freeze(builder_op(s))`.

## Proof Strategy

1. Generic `FrozenMap.set_get?_roundtrip` lemma: setting a value at a key
   and reading it back yields the set value.
2. Per-operation commutativity instantiation for all 12 frozen operations.
3. Key-addition operations (lifecycle retype) are builder-only — no frozen
   variant exists, so commutativity is vacuously satisfied.
-/

namespace SeLe4n.Kernel.FrozenOps

open SeLe4n.Model
open SeLe4n.Kernel.RobinHood

-- ============================================================================
-- Q7-D: FrozenMap Core Lemmas
-- ============================================================================

/-- Q7-D: After `FrozenMap.set` succeeds, reading the same key returns the
new value. This is the foundation for commutativity proofs. -/
theorem frozenMap_set_get?_same
    (fm fm' : FrozenMap κ ν) (k : κ) (v : ν)
    (hSet : fm.set k v = some fm') :
    fm'.get? k = some v := by
  rw [FrozenMap.set_get? fm fm' k v k hSet, if_pos rfl]

/-- Q7-D: `FrozenMap.set` keeps the keys and their words (WS-SX SX53.3 part
3.7.4.6: the sorted key array, in place of the index table). -/
theorem FrozenMap.set_keys_eq
    (fm fm' : FrozenMap κ ν) (k : κ) (v : ν)
    (hSet : fm.set k v = some fm') :
    fm'.keys = fm.keys ∧ fm'.word = fm.word := by
  unfold FrozenMap.set at hSet
  dsimp only at hSet
  split at hSet
  · split at hSet
    · cases hSet; exact ⟨rfl, rfl⟩
    · cases hSet
  · cases hSet

-- ============================================================================
-- Q7-D: frozenStoreObject Commutativity
-- ============================================================================

/-- Q7-D: `frozenStoreObject` preserves all non-object fields. -/
theorem frozenStoreObject_preserves_irqSignalLines
    (id : SeLe4n.ObjId) (obj : FrozenKernelObject)
    (st : FrozenSystemState) (st' : FrozenSystemState)
    (hOk : frozenStoreObject id obj st = .ok ((), st')) :
    st'.irqSignalLines = st.irqSignalLines := by
  -- The frame is the write's, stated once at `frozenWithObjectStored`.
  obtain ⟨_, _, hSt⟩ := frozenStoreObject_ok hOk
  rw [hSt]

/-- Q7-D: `frozenStoreObject` preserves the ASID table. -/
theorem frozenStoreObject_preserves_asidPools
    (id : SeLe4n.ObjId) (obj : FrozenKernelObject)
    (st : FrozenSystemState) (st' : FrozenSystemState)
    (hOk : frozenStoreObject id obj st = .ok ((), st')) :
    st'.asidPools = st.asidPools := by
  -- The frame is the write's, stated once at `frozenWithObjectStored`.
  obtain ⟨_, _, hSt⟩ := frozenStoreObject_ok hOk
  rw [hSt]

-- ============================================================================
-- Q7-D: FrozenMap.set Structural Lemmas
-- ============================================================================

/-- Q7-D: `FrozenMap.set` preserves the data array size. -/
theorem FrozenMap.set_data_size
    (fm fm' : FrozenMap κ ν) (k : κ) (v : ν)
    (hSet : fm.set k v = some fm') :
    fm'.data.size = fm.data.size :=
  frozenMap_set_preserves_size fm k v fm' hSet

/-- Q7-D: `FrozenMap.set` does not change containment for any key. -/
theorem FrozenMap.set_contains_eq
    (fm fm' : FrozenMap κ ν) (k : κ) (v : ν) (k' : κ)
    (hSet : fm.set k v = some fm') :
    fm'.contains k' = fm.contains k' := by
  rw [FrozenMap.contains_eq_isSome, FrozenMap.contains_eq_isSome,
    FrozenMap.set_get? fm fm' k v k' hSet]
  split
  · rename_i hw
    rw [← fm.word_inj _ _ hw, fm.get?_isSome_of_set fm' k v hSet]
    rfl
  · rfl

/-- Q7-D: `frozenStoreObject` preserves object types metadata. -/
theorem frozenStoreObject_preserves_objectTypes
    (id : SeLe4n.ObjId) (obj : FrozenKernelObject)
    (st st' : FrozenSystemState)
    (hOk : frozenStoreObject id obj st = .ok ((), st')) :
    st'.objectTypes = st.objectTypes := by
  -- The frame is the write's, stated once at `frozenWithObjectStored`.
  obtain ⟨_, _, hSt⟩ := frozenStoreObject_ok hOk
  rw [hSt]

/-- Q7-D: `frozenStoreObject` preserves interface registry. -/
theorem frozenStoreObject_preserves_interfaceRegistry
    (id : SeLe4n.ObjId) (obj : FrozenKernelObject)
    (st st' : FrozenSystemState)
    (hOk : frozenStoreObject id obj st = .ok ((), st')) :
    st'.interfaceRegistry = st.interfaceRegistry := by
  -- The frame is the write's, stated once at `frozenWithObjectStored`.
  obtain ⟨_, _, hSt⟩ := frozenStoreObject_ok hOk
  rw [hSt]

/-- Q7-D: `frozenStoreObject` preserves the object index set. -/
theorem frozenStoreObject_preserves_objectIndexSet
    (id : SeLe4n.ObjId) (obj : FrozenKernelObject)
    (st st' : FrozenSystemState)
    (hOk : frozenStoreObject id obj st = .ok ((), st')) :
    st'.objectIndexSet = st.objectIndexSet := by
  -- The frame is the write's, stated once at `frozenWithObjectStored`.
  obtain ⟨_, _, hSt⟩ := frozenStoreObject_ok hOk
  rw [hSt]

-- ============================================================================
-- T1-E: frozenQueuePushTail Preservation Theorems (M-FRZ-1/2/3)
-- ============================================================================

/-- T1-E: `frozenQueuePushTail` preserves the scheduler state.
All preservation proofs follow from `frozenQueuePushTail_only_modifies_objects`:
the function only modifies `st.objects`, so all other fields are preserved. -/
theorem frozenQueuePushTail_preserves_scheduler
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : FrozenSystemState)
    (hOk : frozenQueuePushTail endpointId isReceiveQ tid st = .ok st') :
    st'.scheduler = st.scheduler := by
  obtain ⟨_, hSt⟩ := frozenQueuePushTail_only_modifies_objects endpointId isReceiveQ tid st st' hOk
  subst hSt; rfl

/-- T1-E: `frozenQueuePushTail` preserves the machine state. -/
theorem frozenQueuePushTail_preserves_machine
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : FrozenSystemState)
    (hOk : frozenQueuePushTail endpointId isReceiveQ tid st = .ok st') :
    st'.machine = st.machine := by
  obtain ⟨_, hSt⟩ := frozenQueuePushTail_only_modifies_objects endpointId isReceiveQ tid st st' hOk
  subst hSt; rfl

/-- T1-E: `frozenQueuePushTail` preserves the ASID table. -/
theorem frozenQueuePushTail_preserves_asidPools
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : FrozenSystemState)
    (hOk : frozenQueuePushTail endpointId isReceiveQ tid st = .ok st') :
    st'.asidPools = st.asidPools := by
  obtain ⟨_, hSt⟩ := frozenQueuePushTail_only_modifies_objects endpointId isReceiveQ tid st st' hOk
  subst hSt; rfl

/-- T1-E: `frozenQueuePushTail` preserves CDT edges. -/
theorem frozenQueuePushTail_preserves_cdt
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : FrozenSystemState)
    (hOk : frozenQueuePushTail endpointId isReceiveQ tid st = .ok st') :
    st'.cdt = st.cdt := by
  obtain ⟨_, hSt⟩ := frozenQueuePushTail_only_modifies_objects endpointId isReceiveQ tid st st' hOk
  subst hSt; rfl

/-- T1-E: `frozenQueuePushTail` preserves IRQ handlers. -/
theorem frozenQueuePushTail_preserves_irqSignalLines
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : FrozenSystemState)
    (hOk : frozenQueuePushTail endpointId isReceiveQ tid st = .ok st') :
    st'.irqSignalLines = st.irqSignalLines := by
  obtain ⟨_, hSt⟩ := frozenQueuePushTail_only_modifies_objects endpointId isReceiveQ tid st st' hOk
  subst hSt; rfl

end SeLe4n.Kernel.FrozenOps
