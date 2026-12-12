-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.FrozenState
import SeLe4n.Model.TableToList
import SeLe4n.Kernel.API

/-!
# Q6: Freeze Correctness Proofs

Machine-checked proofs that the `freeze` function preserves lookup semantics
and structural properties. Every `RHTable.get? k` in the builder-phase state
equals the corresponding `FrozenMap.get? k` in the frozen execution-phase state.

## Sub-phases

- **Q6-A**: Per-map `freezeMap` lookup equivalence (core theorem + 12 field theorems)
- **Q6-B**: CNode radix lookup equivalence (RHTable → CNodeRadix)
- **Q6-C**: Structural properties (size, membership, coverage, determinism)
- **Q6-D**: Invariant transfer (`apiInvariantBundle` → `apiInvariantBundle_frozen`)
-/

namespace SeLe4n.Model

open SeLe4n.Kernel.RobinHood
open SeLe4n.Kernel.Concurrency (bootCoreId)
open SeLe4n.Kernel.RadixTree

-- ============================================================================
-- Q6-A: Core freezeMap Lookup Equivalence
-- ============================================================================

/-! ### Q6-A: freezeMap preserves lookup semantics

`freezeMap rt` inserts every entry of `rt.toList` into the empty frozen map.
WS-SX SX53.3 part 3.7.4.6: the proof reads the insertions' fold
(`FrozenMap.foldl_insert_get?_of_mem`, `FrozenMap.foldl_insert_get?_of_absent`):

- **`none`**: No slot has key `k` → `toList` has no entry with key `k` → no
  insertion touches `k`'s lookup, which stays the empty map's `none`.
- **`some v`**: Slot `p` has entry `(k, v)` → `toList` includes `(k, v)` and
  lists each key once → the fold reads `v` at `k`.
-/

theorem freezeMap_get?_eq [BEq κ] [Hashable κ] [LawfulBEq κ] (word : κ → Nat)
    (word_inj : ∀ a b, word a = word b → a = b)
    (rt : RHTable κ ν) (k : κ) (hExt : rt.invExt) :
    rt.get? k = (freezeMap word word_inj rt).get? k := by
  unfold freezeMap
  cases hGet : rt.get? k with
  | none =>
    rw [FrozenMap.foldl_insert_get?_of_absent _ _ _ ?_, freezeMap_seed_get?]
    rintro ⟨k', v'⟩ hp (rfl : k' = k)
    exact toList_absent_of_get_none rt k' hExt hGet v' hp
  | some v =>
    rw [FrozenMap.foldl_insert_get?_of_mem _ _ _ _ (toList_contains_of_get rt k v hExt hGet)
      (toList_pairwise_keys_ne rt hExt)]

-- ============================================================================
-- Q6-A: Value-mapped freeze (for objects field)
-- ============================================================================

/-- Q6-A: the object store's freeze, read at a key: inserting a well-formed
table's entries, each object frozen, into a map holding no key reads at `k`
the table's object frozen. -/
theorem freezeObjects_get? (rt : ObjectStore) (hExt : rt.invExt)
    (fm : FrozenMap SeLe4n.ObjId FrozenKernelObject) (hSeed : ∀ k, fm.get? k = none)
    (k : SeLe4n.ObjId) :
    (rt.toList.foldl (fun fm kv => fm.insert kv.1 (freezeObject kv.2)) fm).get? k =
      rt[k]?.map freezeObject := by
  have e : rt.toList.foldl (fun fm kv => fm.insert kv.1 (freezeObject kv.2)) fm =
      (rt.toList.map (fun kv => (kv.1, freezeObject kv.2))).foldl
        (fun fm kv => fm.insert kv.1 kv.2) fm := by
    rw [List.foldl_map]
  rw [e]
  cases hGet : rt[k]? with
  | none =>
    rw [FrozenMap.foldl_insert_get?_of_absent _ _ _ ?_, hSeed]
    · rfl
    intro p hp he
    obtain ⟨⟨k', v'⟩, hm, rfl⟩ := List.mem_map.1 hp
    exact ObjectStore.toList_absent_of_getElem?_none _ k hExt hGet v' (he ▸ hm)
  | some v =>
    rw [FrozenMap.foldl_insert_get?_of_mem _ _ k (freezeObject v)
      (List.mem_map.2 ⟨(k, v), ObjectStore.toList_contains_of_getElem? _ k v hExt hGet, rfl⟩)
      (List.pairwise_map.2 (ObjectStore.toList_pairwise_keys_ne _ hExt))]
    rfl

/-- Q6-A: objects lookup preserved by freeze (with value transformation).
The objects field undergoes `freezeObject` during freeze, so the equivalence
relates `(get? k).map freezeObject` to the frozen map's `get? k`. -/
theorem lookup_freeze_objects (ist : IntermediateState) (k : SeLe4n.ObjId) :
    (ist.state.objects.get? k).map freezeObject = (freeze ist).objects.get? k :=
  (freezeObjects_get? _ ist.hAllTables.objects.1 _ (freezeMap_seed_get? _ _) k).symm

/-- WS-SM SM9.D.3, WS-ZA ZA5.12: `freeze` preserves the declassification taint —
the frozen store's threads and notifications are the live ones, words and all,
so the taint read off the frozen objects is the taint read off the live ones.
The snapshot supports the same causal laundering analysis the running system
does. -/
theorem freeze_preserves_declassificationTaint (ist : IntermediateState) :
    (freeze ist).declassificationTaint = ist.state.declassificationTaint := by
  funext k
  simp only [FrozenSystemState.declassificationTaint, FrozenSystemState.taintWordsAt,
    FrozenSystemState.getObject?, SystemState.declassificationTaint,
    SystemState.taintWordsAt_eq, ObjectStore.getElem?_eq_get?, ← lookup_freeze_objects]
  rcases ist.state.objects.get? k with _ | o
  · rfl
  · cases o <;> rfl

-- ============================================================================
-- Q6-A: Per-field lookup equivalence theorems
-- ============================================================================

/-! ### Q6-A per-field theorems

Each theorem instantiates `freezeMap_get?_eq` for a specific
`SystemState` → `FrozenSystemState` field. The `IntermediateState.hAllTables`
witness provides the `invExt` precondition for each field's RHTable. -/

/-- WS-ZA ZA6.32: the interrupt lines' states are copied by freeze. -/
theorem freeze_irqSignalLines (ist : IntermediateState) :
    (freeze ist).irqSignalLines = ist.state.irqSignalLines := rfl

/-- WS-SX SX53.2 part 8: every pool object is preserved by freeze. -/
theorem asidPoolAt?_freeze (ist : IntermediateState) (oid : SeLe4n.ObjId) :
    ist.state.asidPoolAt? oid = (freeze ist).asidPoolAt? oid := by
  unfold SystemState.asidPoolAt? FrozenSystemState.asidPoolAt?
  rw [← lookup_freeze_objects, ObjectStore.getElem?_eq_get?]
  cases ist.state.objects.get? oid with
  | none => rfl
  | some o => cases o <;> rfl

/-- Q6-A: ASID lookup preserved by freeze (WS-SX SX53.2 part 4: the pool table
is copied; part 8: and so is every pool object, so the two lookups are one). -/
theorem lookup_freeze_asidPools (ist : IntermediateState) (k : SeLe4n.ASID) :
    ist.state.asidLookup k = (freeze ist).asidLookup k := by
  unfold SystemState.asidLookup FrozenSystemState.asidLookup SystemState.asidPoolView
  have hT : (freeze ist).asidPools = ist.state.asidPools := rfl
  rw [hT]
  split
  · rfl
  · cases ist.state.asidPools.poolAt? k.poolSlot with
    | none => rfl
    | some oid =>
      simp only [← asidPoolAt?_freeze]
      cases ist.state.asidPoolAt? oid with
      | none => rfl
      | some p => by_cases h : p.slot = k.poolSlot <;> simp [h]

/-- Q6-A: interfaceRegistry lookup preserved by freeze: the registry is copied
as it is. -/
theorem lookup_freeze_interfaceRegistry (ist : IntermediateState) (k : SeLe4n.InterfaceId) :
    ist.state.interfaceRegistry.get? k = (freeze ist).interfaceRegistry.get? k := rfl

/-- Q6-A: objectTypes lookup preserved by freeze: the ghost map is copied as
it is. -/
theorem lookup_freeze_objectTypes (ist : IntermediateState) (k : SeLe4n.ObjId) :
    ist.state.lifecycle.objectTypes.get? k = (freeze ist).objectTypes.get? k := rfl

/-- Q6-A: objectIndexSet membership preserved by freeze: the ghost set is
copied as it is. -/
theorem lookup_freeze_objectIndexSet (ist : IntermediateState) (k : SeLe4n.ObjId) :
    ist.state.objectIndexSet.contains k = (freeze ist).objectIndexSet.contains k := rfl

-- ============================================================================
-- AK7-B (F-H02 / HIGH): Lookup-equivalence for scheduler runQueue sub-maps
-- ============================================================================

/-- AK7-B: Lookup equivalence for `runQueue.byPriority` across freeze.
Mirrors `lookup_freeze_interfaceRegistry` for the scheduler priority-indexed
thread queues. -/
theorem lookup_freeze_byPriority (ist : IntermediateState) (p : SeLe4n.Priority)
    (hR : ist.state.runQueueRefinedOnCore bootCoreId) :
    (ist.state.scheduler.runQueueOnCore bootCoreId).byPriorityTable.get? p =
      (freeze ist).scheduler.byPriority.get? p := by
  show _ = (freezeScheduler ist.state).byPriority.get? p
  rw [freezeScheduler_byPriority_eq hR]
  exact freezeMap_get?_eq _ _ (ist.state.scheduler.runQueueOnCore bootCoreId).byPriorityTable
   p
    (ist.state.scheduler.runQueueOnCore bootCoreId).byPriorityTable_invExtK.1

/-- AK7-B: Lookup equivalence for `runQueue.threadPriority` across freeze. -/
theorem lookup_freeze_threadPriority (ist : IntermediateState) (tid : SeLe4n.ThreadId)
    (hR : ist.state.runQueueRefinedOnCore bootCoreId) :
    (ist.state.scheduler.runQueueOnCore bootCoreId).threadPriorityTable.get? tid =
      (freeze ist).scheduler.threadPriority.get? tid := by
  show _ = (freezeScheduler ist.state).threadPriority.get? tid
  rw [freezeScheduler_threadPriority_eq hR]
  exact freezeMap_get?_eq _ _ (ist.state.scheduler.runQueueOnCore bootCoreId).threadPriorityTable
   tid
    (ist.state.scheduler.runQueueOnCore bootCoreId).threadPriorityTable_invExtK.1

/-- AK7-B: Lookup equivalence for the run queue's membership across freeze. -/
theorem lookup_freeze_membership (ist : IntermediateState) (tid : SeLe4n.ThreadId)
    (hR : ist.state.runQueueRefinedOnCore bootCoreId) :
    (ist.state.scheduler.runQueueOnCore bootCoreId).membershipTable.get? tid =
      (freeze ist).scheduler.membership.get? tid := by
  show _ = (freezeScheduler ist.state).membership.get? tid
  rw [freezeScheduler_membership_eq hR]
  exact freezeMap_get?_eq _ _ (ist.state.scheduler.runQueueOnCore bootCoreId).membershipTable
   tid
    (ist.state.scheduler.runQueueOnCore bootCoreId).membershipTable_invExtK.1

-- ============================================================================
-- Q6-B: CNode Radix Lookup Equivalence
-- ============================================================================

/-! ### Q6-B: CNode radix lookup equivalence

The frozen radix tree of a CNode is its slot array (`freezeCNodeSlots`), so a
slot below `2 ^ radixWidth` reads the same capability from either. -/

/-- Q6-B: Forward direction of CNode slot lookup equivalence. If a slot holds
a capability in the live CNode, the frozen `CNodeRadix` returns the same
capability. -/
theorem lookup_freeze_cnode_slots_some (cn : CNode) (slot : SeLe4n.Slot)
    (cap : Capability) (hGet : cn.slots.get? slot = some cap) :
    (freezeCNodeSlots cn).lookup slot = some cap := by
  replace hGet : cn.lookup slot = some cap := hGet
  rw [CNode.lookup_eq_lookupCells] at hGet
  unfold CNode.lookupCells slotArrayGet at hGet
  by_cases hl : slot.toNat < cn.cells.size
  · simp only [hl, dite_true] at hGet
    have hb : slot.toNat < 2 ^ cn.radixWidth := cn.cells_size ▸ hl
    simp only [freezeCNodeSlots, CNodeRadix.ofCNodeCells, CNodeRadix.lookup,
      extractBits_identity _ _ hb]
    exact hGet
  · simp [hl] at hGet

/-- Q6-B: Backward direction of CNode slot lookup equivalence. If a slot is
empty in the live CNode and no occupied slot shares its radix index, then the
frozen `CNodeRadix` also returns `none`. -/
theorem lookup_freeze_cnode_slots_none (cn : CNode) (slot : SeLe4n.Slot)
    (hNone : cn.slots.get? slot = none)
    (hNoCollision : ∀ s, cn.slots.get? s ≠ none → s ≠ slot →
      extractBits s.toNat 0 cn.radixWidth ≠
        extractBits slot.toNat 0 cn.radixWidth) :
    (freezeCNodeSlots cn).lookup slot = none := by
  have hIdx : extractBits slot.toNat 0 cn.radixWidth < cn.cells.size := by
    rw [cn.cells_size]; exact extractBits_lt _ _ _
  simp only [freezeCNodeSlots, CNodeRadix.ofCNodeCells, CNodeRadix.lookup]
  cases hc : cn.cells[extractBits slot.toNat 0 cn.radixWidth] with
  | none => rfl
  | some c =>
    exfalso
    let s := SeLe4n.Slot.ofNat (extractBits slot.toNat 0 cn.radixWidth)
    have hs : cn.slots.get? s = some c := by
      show cn.lookup s = some c
      rw [CNode.lookup_eq_lookupCells]
      simp [s, CNode.lookupCells, slotArrayGet, SeLe4n.Slot.toNat_ofNat, hIdx, hc]
    have hsb : s.toNat < 2 ^ cn.radixWidth := by
      simp only [s, SeLe4n.Slot.toNat_ofNat]; exact extractBits_lt _ _ _
    have hsIdx : extractBits s.toNat 0 cn.radixWidth =
        extractBits slot.toNat 0 cn.radixWidth := by
      rw [extractBits_identity _ _ hsb]; simp [s, SeLe4n.Slot.toNat_ofNat]
    by_cases hEq : s = slot
    · rw [hEq, hNone] at hs; cases hs
    · exact hNoCollision s (by rw [hs]; simp) hEq hsIdx

-- ============================================================================
-- Q6-C: Structural Properties
-- ============================================================================

/-! ### Q6-C: Structural properties of freeze

Five structural properties establishing that the freeze operation preserves
key structural invariants beyond just lookup semantics. -/

/-- Q6-C2: `freezeMap` preserves entry count. The number of data entries
in the frozen map equals the length of a well-formed source table's
`toList`. -/
theorem freezeMap_preserves_size [BEq κ] [Hashable κ] [LawfulBEq κ] (word : κ → Nat)
    (word_inj : ∀ a b, word a = word b → a = b) (rt : RHTable κ ν) (hExt : rt.invExt) :
    (freezeMap word word_inj rt).size = rt.toList.length :=
  freezeMap_data_size word word_inj rt hExt

/-- Q6-C3: `freezeMap` preserves membership. A key is in the frozen map
iff it appears as a key in the source table. -/
theorem freezeMap_preserves_membership [BEq κ] [Hashable κ] [LawfulBEq κ] (word : κ → Nat)
    (word_inj : ∀ a b, word a = word b → a = b)
    (rt : RHTable κ ν) (k : κ) (hExt : rt.invExt) :
    (rt.get? k).isSome = ((freezeMap word word_inj rt).get? k).isSome := by
  rw [freezeMap_get?_eq word word_inj rt k hExt]

/-- Q6-C4: Frozen maps have no duplicate keys (inherited from `noDupKeys`).
The `toList` used to build the frozen map has pairwise distinct keys. -/
theorem freezeMap_no_duplicates [BEq κ] [Hashable κ] [LawfulBEq κ]
    (rt : RHTable κ ν) (hExt : rt.invExt) :
    ∀ (i j : Nat) (hi : i < rt.toList.length) (hj : j < rt.toList.length),
      (rt.toList[i].1 == rt.toList[j].1) = true → i = j :=
  toList_noDupKeys rt hExt

-- ============================================================================
-- AK7-H (F-M06 / MEDIUM): freezeMap wellFormed preservation
-- ============================================================================

/-- AK7-H (F-M06 / MEDIUM): `freezeMap rt` produces a well-formed FrozenMap —
every stored key reads back the value stored beside it, so `get?` can never
silently fall through to `none` for a key the map holds.

WS-SX SX53.3 part 3.7.4.6: the keys ascend by word, so this holds of every
frozen map (`FrozenMap.wellFormed_holds`). -/
theorem freezeMap_wellFormed [BEq κ] [Hashable κ] [LawfulBEq κ] (word : κ → Nat)
    (word_inj : ∀ a b, word a = word b → a = b) (rt : RHTable κ ν) :
    (freezeMap word word_inj rt).wellFormed :=
  FrozenMap.wellFormed_holds _

/-- Q6-C5: Total coverage — every key present in the source table is stored in
the frozen map, its value in the data array beside it. -/
theorem freezeMap_total_coverage [BEq κ] [Hashable κ] [LawfulBEq κ] (word : κ → Nat)
    (word_inj : ∀ a b, word a = word b → a = b)
    (rt : RHTable κ ν) (k : κ) (v : ν) (hExt : rt.invExt)
    (hGet : rt.get? k = some v) :
    ∃ i, ∃ hi : i < (freezeMap word word_inj rt).keys.size,
      (freezeMap word word_inj rt).keys[i] = k ∧
      (freezeMap word word_inj rt).data[i]'((freezeMap word word_inj rt).size_eq ▸ hi) = v :=
  ((freezeMap word word_inj rt).get?_eq_some_iff k v).1
    ((freezeMap_get?_eq word word_inj rt k hExt).symm.trans hGet)

-- ============================================================================
-- Q6-D: Invariant Transfer
-- ============================================================================

/-! ### Q6-D: Invariant transfer across freeze boundary

The frozen invariant bundle captures the property that a `FrozenSystemState`
was produced from a valid builder-phase state whose `apiInvariantBundle` held.
Since `freeze` preserves all lookups (Q6-A), any invariant expressed through
lookups transfers automatically.

The existential formulation avoids duplicating the entire invariant hierarchy
for `FrozenSystemState`. Downstream consumers can extract the original
`SystemState` invariant and combine it with the `lookup_freeze_*` theorems
to reason about the frozen state. -/

/-- Q6-D: Frozen API invariant bundle. A `FrozenSystemState` satisfies
the frozen invariant if it was produced by `freeze` from an
`IntermediateState` whose underlying `SystemState` satisfies the full
`apiInvariantBundle` (composed of scheduler, capability, IPC, lifecycle,
service, and VSpace invariants). -/
def apiInvariantBundle_frozen (fst : FrozenSystemState) : Prop :=
  ∃ (ist : IntermediateState),
    freeze ist = fst ∧
    SeLe4n.Kernel.apiInvariantBundle ist.state

/-- Q6-D: **Keystone theorem** — `freeze` preserves the API invariant bundle.
If an `IntermediateState` satisfies `apiInvariantBundle`, then the frozen
state produced by `freeze` satisfies `apiInvariantBundle_frozen`.

Combined with the per-field lookup equivalence theorems (Q6-A), this
establishes that all kernel invariants are preserved across the
builder→execution phase transition. -/
theorem freeze_preserves_invariants (ist : IntermediateState)
    (hInv : SeLe4n.Kernel.apiInvariantBundle ist.state) :
    apiInvariantBundle_frozen (freeze ist) :=
  ⟨ist, rfl, hInv⟩

/-- Q6-D: Any lookup on the frozen state agrees with the builder-phase
lookup, so invariant predicates that reference state through lookups
transfer automatically. This is the enabling lemma for per-invariant
transfer proofs. -/
theorem frozen_lookup_transfer [BEq κ] [Hashable κ] [LawfulBEq κ] (word : κ → Nat)
    (word_inj : ∀ a b, word a = word b → a = b)
    (rt : RHTable κ ν) (k : κ) (hExt : rt.invExt) :
    rt.get? k = (freezeMap word word_inj rt).get? k :=
  freezeMap_get?_eq word word_inj rt k hExt

-- ============================================================================
-- R6-A: Direct frozen invariant predicate (M-09 fix)
-- ============================================================================

/-! ### R6-A: Non-existential frozen invariant

The existential `apiInvariantBundle_frozen` asserts that a frozen state was
produced from a valid builder-phase state. After `FrozenMap.set` mutations,
the witness `IntermediateState` becomes stale because the frozen state no
longer equals `freeze ist` for the original `ist`.

`apiInvariantBundle_frozenDirect` solves this by expressing the invariant
directly on `FrozenSystemState` fields, without any witness. It is defined
as: the frozen state has the same lookup behavior as some valid `SystemState`
— i.e., there exists a `SystemState` that (a) satisfies `apiInvariantBundle`
and (b) agrees on all object lookups with the frozen state.

This formulation:
- Survives `FrozenMap.set` mutations (the `SystemState` witness only needs
  to agree on lookups, not be the exact pre-image of `freeze`)
- Is equivalent to the existential version at freeze time
- Enables compositional invariant preservation through FrozenOps -/

/-- R6-A.1: Direct frozen invariant predicate.
    A `FrozenSystemState` satisfies the direct invariant if there exists a
    `SystemState` whose `apiInvariantBundle` holds and whose object store
    agrees on all lookups (modulo `freezeObject`) with the frozen state.
    Unlike `apiInvariantBundle_frozen`, the witness does not need to be the
    exact pre-image of `freeze` — only lookup-equivalent. This allows the
    predicate to survive `FrozenMap.set` mutations.

    AF2-D: This definition uses an existential witness (`∃ sst`) with
    objects-only field agreement because `apiInvariantBundle` predicates
    (scheduler, capability, IPC invariants) read only from `objects`.
    The theorem `apiInvariantBundle_frozenDirect_iff_frozen` (below) proves
    equivalence at freeze time. Non-objects fields (scheduler state,
    machine state) are frozen separately by `freezeSchedulerState`.
    The `∀ oid` quantifier ensures lookup equivalence modulo
    `freezeObject`, not bitwise state identity — this is strictly weaker
    than full state agreement but sufficient for all invariant predicates
    that only examine per-object structure. -/
def apiInvariantBundle_frozenDirect (fst : FrozenSystemState) : Prop :=
  ∃ (sst : SystemState),
    SeLe4n.Kernel.apiInvariantBundle sst ∧
    (∀ (oid : ObjId), (sst.objects.get? oid).map freezeObject = fst.objects.get? oid)

/-- R6-A.2: At freeze time, the direct and existential formulations are equivalent. -/
theorem apiInvariantBundle_frozenDirect_iff_frozen
    (ist : IntermediateState)
    (hInv : SeLe4n.Kernel.apiInvariantBundle ist.state) :
    apiInvariantBundle_frozenDirect (freeze ist) ↔
    apiInvariantBundle_frozen (freeze ist) := by
  constructor
  · intro _; exact ⟨ist, rfl, hInv⟩
  · intro ⟨ist', hFreeze, hInv'⟩
    exact ⟨ist'.state, hInv', fun oid => by
      rw [← hFreeze]; exact lookup_freeze_objects ist' oid⟩

/-- R6-A.2 (convenience): `freeze` preserves the direct frozen invariant. -/
theorem freeze_preserves_direct_invariants (ist : IntermediateState)
    (hInv : SeLe4n.Kernel.apiInvariantBundle ist.state) :
    apiInvariantBundle_frozenDirect (freeze ist) :=
  ⟨ist.state, hInv, fun oid => lookup_freeze_objects ist oid⟩

-- ============================================================================
-- AK7-B (F-H02 / HIGH): Extended frozen invariant coverage
-- ============================================================================

/-- AK7-B (F-H02): Alias for `apiInvariantBundle_frozenDirect` that makes
the observational scope explicit — only the `objects.get?` projection is
constrained to agree with the witness `SystemState`; scheduler, machine,
TLB, service, IRQ, CDT, and lifecycle fields are not. Existing call sites
that rely only on object-store identity should migrate to this alias to
make the scope self-documenting. The original name is retained as a
compatibility shim. -/
def apiInvariantBundle_frozenDirectObjectsOnly (fst : FrozenSystemState) : Prop :=
  apiInvariantBundle_frozenDirect fst

/-- AK7-B (F-H02): `apiInvariantBundle_frozenDirect` is definitionally
the "objects-only" variant. -/
theorem apiInvariantBundle_frozenDirect_eq_objectsOnly (fst : FrozenSystemState) :
    apiInvariantBundle_frozenDirect fst = apiInvariantBundle_frozenDirectObjectsOnly fst :=
  rfl

/-- AK7-B (F-H02 / HIGH): Strengthened frozen invariant that additionally
requires lookup-equivalence on every `FrozenMap` field and bitwise
equality on every non-map field. This closes the audit finding that
non-`objects` mutations vacuously preserved `apiInvariantBundle_frozenDirect`.

The conjuncts cover every field of `FrozenSystemState`:

- **Map fields (lookup-equivalent via `freezeMap`):** `objects` (with
  `freezeObject`), `interfaceRegistry`, `objectTypes`,
  `objectIndexSet`, plus scheduler sub-maps
  (`byPriority`, `threadPriority`, `membership`).
- **The ASID pool table:** copied, so its lookup (`asidLookup`) is the live
  state's.
- **Bitwise non-map fields:** `irqSignalLines`, `machine`, `objectIndex`, `tlb`,
  `cdt`, `scheduler.{current, activeDomain,
  domainTimeRemaining, domainSchedule, domainScheduleIndex,
  configDefaultTimeSlice, replenishQueue}`.

Any change to a field of `FrozenSystemState` that cannot be witnessed
by a `SystemState` satisfying `apiInvariantBundle` now falsifies the
predicate — closing the "vacuous preservation" hole cited in F-H02. -/
def apiInvariantBundle_frozenDirectFull (fst : FrozenSystemState) : Prop :=
  ∃ (sst : SystemState),
    SeLe4n.Kernel.apiInvariantBundle sst ∧
    -- --------------------------------------------------------------------
    -- FrozenMap fields: lookup-equivalence
    -- --------------------------------------------------------------------
    -- Core object store (with per-object freeze)
    (∀ (oid : ObjId), (sst.objects.get? oid).map freezeObject = fst.objects.get? oid) ∧
    -- Interrupt line states (copied) and the ASID table
    sst.irqSignalLines = fst.irqSignalLines ∧
    (∀ (asid : SeLe4n.ASID),
        sst.asidLookup asid = fst.asidLookup asid) ∧
    (∀ (iid : SeLe4n.InterfaceId),
        sst.interfaceRegistry.get? iid = fst.interfaceRegistry.get? iid) ∧
    -- Lifecycle metadata
    (∀ (oid : ObjId),
        sst.lifecycle.objectTypes.get? oid = fst.objectTypes.get? oid) ∧
    -- Shadow indices
    (∀ (oid : ObjId),
        sst.objectIndexSet.contains oid = fst.objectIndexSet.contains oid) ∧
    -- Scheduler sub-maps
    (∀ (p : SeLe4n.Priority),
        (sst.scheduler.runQueueOnCore bootCoreId).byPriorityTable.get? p = fst.scheduler.byPriority.get? p) ∧
    (∀ (tid : SeLe4n.ThreadId),
        (sst.scheduler.runQueueOnCore bootCoreId).threadPriorityTable.get? tid = fst.scheduler.threadPriority.get? tid) ∧
    (∀ (tid : SeLe4n.ThreadId),
        (sst.scheduler.runQueueOnCore bootCoreId).membershipTable.get? tid = fst.scheduler.membership.get? tid) ∧
    -- --------------------------------------------------------------------
    -- Non-map fields: bitwise equality
    -- --------------------------------------------------------------------
    sst.machine = fst.machine ∧
    sst.objectIndex = fst.objectIndex ∧
    sst.tlb = fst.tlb ∧
    sst.cdt = fst.cdt ∧
    (sst.scheduler.currentOnCore bootCoreId) = fst.scheduler.current ∧
    (sst.scheduler.activeDomainOnCore bootCoreId) = fst.scheduler.activeDomain ∧
    (sst.scheduler.domainTimeRemainingOnCore bootCoreId) = fst.scheduler.domainTimeRemaining ∧
    sst.scheduler.domainSchedule = fst.scheduler.domainSchedule ∧
    (sst.scheduler.domainScheduleIndexOnCore bootCoreId) = fst.scheduler.domainScheduleIndex ∧
    sst.scheduler.configDefaultTimeSlice = fst.scheduler.configDefaultTimeSlice ∧
    (sst.scheduler.replenishQueueOnCore bootCoreId).entries = fst.scheduler.replenishQueue.entries ∧
    -- WS-ZA ZA6.3: the frozen queue's size is the boot core's release count.
    sst.scheduler.releaseCountOnCore bootCoreId = fst.scheduler.replenishQueue.size ∧
    -- WS-SM SM7.C.1: the per-core TLB views are carried through freeze
    -- bitwise (the SMP generalisation of `sst.tlb = fst.tlb` above).
    sst.perCoreTlb = fst.perCoreTlb ∧
    -- WS-SM SM7.D.1: the per-core instruction-cache views are carried through
    -- freeze bitwise (the instruction-side twin of `perCoreTlb`).
    sst.perCoreICache = fst.perCoreICache ∧
    -- WS-SM SM7.D.1: the instruction-cache emission ledger is carried bitwise.
    sst.pendingIcacheMaintenance = fst.pendingIcacheMaintenance ∧
    -- WS-BP BP7.2: the physical-write ledger is carried bitwise.
    sst.pendingPhysicalWrites = fst.pendingPhysicalWrites ∧
    -- WS-SM SM8.C.8: the declassification audit trail is carried bitwise —
    -- a frozen snapshot records exactly the downgrades the live state did.
    sst.declassificationAuditLog = fst.declassificationAuditLog ∧
    -- WS-SM SM9.A.1a: the audit epoch is carried bitwise, so the frozen
    -- trail's timestamps name the same events the live state's did.
    sst.declassificationAuditEpoch = fst.declassificationAuditEpoch ∧
    -- WS-SM SM9.B.4: the refusal ledger is carried bitwise, so a frozen
    -- snapshot distinguishes "no declassification was attempted" from
    -- "attempts were made and refused" exactly as the live state does.
    sst.declassificationRefusals = fst.declassificationRefusals

/-- AK7-B (F-H02): The full variant implies the objects-only variant. -/
theorem apiInvariantBundle_frozenDirectFull_implies_objectsOnly
    (fst : FrozenSystemState) (h : apiInvariantBundle_frozenDirectFull fst) :
    apiInvariantBundle_frozenDirectObjectsOnly fst := by
  obtain ⟨sst, hInv, hObj, _⟩ := h
  exact ⟨sst, hInv, hObj⟩

/-- AG1-E: Freezing the scheduler preserves replenish queue entries.
The frozen `replenishQueue` contains exactly the runtime queue's entries, read
along the release links (WS-ZA ZA6.3), and counts them. -/
theorem freezeScheduler_replenishQueue_entries {st : SystemState} (h : st.releaseQueueRefined) :
    (freezeScheduler st).replenishQueue.entries = (st.scheduler.replenishQueueOnCore bootCoreId).entries :=
  SystemState.releaseEntriesOn_eq h bootCoreId

theorem freezeScheduler_replenishQueue_size {st : SystemState} (h : st.releaseQueueRefined) :
    (freezeScheduler st).replenishQueue.size =
      (st.scheduler.replenishQueueOnCore bootCoreId).entries.length := by
  show (st.releaseEntriesOn bootCoreId).length = _
  rw [SystemState.releaseEntriesOn_eq h bootCoreId]

/-- AK7-B (F-H02): At freeze time, the full frozen invariant holds whenever
the source intermediate state's `apiInvariantBundle` holds. This is the
direct counterpart to `freeze_preserves_direct_invariants`, but stronger
— the resulting `FrozenSystemState` carries lookup-equivalence on every
map field and bitwise agreement on every non-map field with the witness
state. -/
theorem freeze_preserves_direct_invariants_full (ist : IntermediateState)
    (hInv : SeLe4n.Kernel.apiInvariantBundle ist.state) :
    apiInvariantBundle_frozenDirectFull (freeze ist) := by
  refine ⟨ist.state, hInv,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- Map fields (9)
  · exact fun oid => lookup_freeze_objects ist oid
  · exact (freeze_irqSignalLines ist).symm
  · exact fun asid => lookup_freeze_asidPools ist asid
  · exact fun iid => lookup_freeze_interfaceRegistry ist iid
  · exact fun oid => lookup_freeze_objectTypes ist oid
  · exact fun oid => lookup_freeze_objectIndexSet ist oid
  · exact fun p => lookup_freeze_byPriority ist p (hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 bootCoreId)
  · exact fun tid => lookup_freeze_threadPriority ist tid (hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 bootCoreId)
  · exact fun tid => lookup_freeze_membership ist tid (hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 bootCoreId)
  -- Non-map fields (19)
  · exact (freeze_preserves_machine ist).symm
  · exact (freeze_preserves_objectIndex ist).symm
  · exact (freeze_preserves_tlb ist).symm
  · exact (freeze_preserves_cdt ist).symm
  · exact (freeze_preserves_current ist).symm
  · exact (freeze_preserves_activeDomain ist).symm
  · rfl
  · exact (freeze_preserves_domainSchedule ist).symm
  · rfl
  · exact (freeze_preserves_configDefaultTimeSlice ist).symm
  -- WS-ZA ZA6.3: the release queue is read along the links the agreement holds.
  · exact (freezeScheduler_replenishQueue_entries hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).symm
  · rw [(hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 bootCoreId).count]
    exact (freezeScheduler_replenishQueue_size hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).symm
  -- WS-SM SM7.C.1: perCoreTlb carried bitwise through freeze
  · exact (freeze_preserves_perCoreTlb ist).symm
  -- WS-SM SM7.D.1: perCoreICache carried bitwise through freeze
  · exact (freeze_preserves_perCoreICache ist).symm
  -- WS-SM SM7.D.1: the emission ledger carried bitwise through freeze
  · exact (freeze_preserves_pendingIcacheMaintenance ist).symm
  -- WS-BP BP7.2: the physical-write ledger carried bitwise through freeze
  · exact (freeze_preserves_pendingPhysicalWrites ist).symm
  -- WS-SM SM8.C.8: the declassification audit trail carried bitwise
  · exact (freeze_preserves_declassificationAuditLog ist).symm
  -- WS-SM SM9.A.1a: the audit epoch carried bitwise
  · exact (freeze_preserves_declassificationAuditEpoch ist).symm
  -- WS-SM SM9.B.4: the refusal ledger carried bitwise
  · exact (freeze_preserves_declassificationRefusals ist).symm

/-- R6-A.3: `FrozenMap.set` preserves the direct frozen invariant when the
    mutated object corresponds to a valid `SystemState` mutation.

    If the frozen state agrees on lookups with a valid `SystemState`,
    and we can find a new `SystemState` that (a) satisfies the invariant
    and (b) agrees with the post-mutation frozen objects, then the direct
    invariant is preserved after `FrozenMap.set`. -/
theorem frozenDirect_preserved_by_set
    (fst : FrozenSystemState)
    (hInv : apiInvariantBundle_frozenDirect fst)
    (objects' : FrozenMap ObjId FrozenKernelObject)
    (hCompat : ∀ (sst : SystemState),
      SeLe4n.Kernel.apiInvariantBundle sst →
      (∀ (oid : ObjId), (sst.objects.get? oid).map freezeObject = fst.objects.get? oid) →
      ∃ (sst' : SystemState),
        SeLe4n.Kernel.apiInvariantBundle sst' ∧
        (∀ (oid : ObjId), (sst'.objects.get? oid).map freezeObject = objects'.get? oid)) :
    apiInvariantBundle_frozenDirect { fst with objects := objects' } := by
  obtain ⟨sst, hSstInv, hSstLookup⟩ := hInv
  obtain ⟨sst', hSst'Inv, hSst'Lookup⟩ := hCompat sst hSstInv hSstLookup
  exact ⟨sst', hSst'Inv, hSst'Lookup⟩

-- ============================================================================
-- Builder–Frozen Commutativity Proofs
-- ============================================================================

/-! ### Builder–Frozen Operation Commutativity

These theorems establish that builder-phase (RHTable) operations commute with
`freeze`/`freezeMap` at the lookup level. The commutativity diagram is:

```
RHTable ──insert k v──> RHTable'
   │                        │
 freezeMap               freezeMap
   ↓                        ↓
FrozenMap ──set k v───> FrozenMap'
```

For value-only mutations (updating an existing key), the two paths yield
lookup-equivalent frozen maps. Key-addition operations (lifecycle retype)
are builder-only — they have no frozen counterpart.

**Sub-tasks:**
1. Store commutativity: builder insert then freeze ≡ freeze then frozen set
2. Lookup commutativity: `(freezeMap t).get? k = t.get? k`
3. Thread store/lookup commutativity: instantiation for objects table
4. CDT: the tree is copied unchanged (`freeze_preserves_cdt`)
5. Composition: sequential value updates commute with freeze
-/

-- ============================================================================
-- Sub-task 2: Lookup Commutativity
-- ============================================================================

/-- Lookup commutativity: reading a key from a frozen map yields the same
result as reading from the source RHTable. Direct alias of `freezeMap_get?_eq`
with the conventional left-to-right direction for commutativity. -/
theorem freezeMap_lookup_commutes [BEq κ] [Hashable κ] [LawfulBEq κ] (word : κ → Nat)
    (word_inj : ∀ a b, word a = word b → a = b)
    (rt : RHTable κ ν) (k : κ) (hExt : rt.invExt) :
    (freezeMap word word_inj rt).get? k = rt.get? k :=
  (freezeMap_get?_eq word word_inj rt k hExt).symm

-- ============================================================================
-- Sub-task 1: Store Commutativity
-- ============================================================================

/-- Store commutativity at the target key: for an existing key `k` in `rt`,
freezing after a builder insert returns `some v` at `k`, and so does a
frozen set after freezing. Both paths agree at the updated key. -/
theorem freezeMap_store_commutes_at_key [BEq κ] [Hashable κ] [LawfulBEq κ] (word : κ → Nat)
    (word_inj : ∀ a b, word a = word b → a = b)
    (rt : RHTable κ ν) (k : κ) (v : ν) (hExt : rt.invExt)
    (_hExists : rt.get? k ≠ none) :
    (freezeMap word word_inj (rt.insert k v)).get? k = some v := by
  rw [← freezeMap_get?_eq word word_inj (rt.insert k v) k (rt.insert_preserves_invExt k v hExt)]
  exact RHTable.get_after_insert_eq rt k v hExt

/-- Store commutativity for the frozen path at the target key: if `k` exists
in the source table, then `FrozenMap.set k v` succeeds and the result maps
`k` to `v`. -/
theorem freezeMap_frozenSet_at_key [BEq κ] [Hashable κ] [LawfulBEq κ] (word : κ → Nat)
    (word_inj : ∀ a b, word a = word b → a = b)
    (rt : RHTable κ ν) (k : κ) (v : ν) (hExt : rt.invExt)
    (hExists : rt.get? k ≠ none) :
    ∃ fm', (freezeMap word word_inj rt).set k v = some fm' ∧ fm'.get? k = some v := by
  obtain ⟨val, hVal⟩ := Option.ne_none_iff_exists'.mp hExists
  obtain ⟨i, hi, hk, _⟩ := freezeMap_total_coverage word word_inj rt k val hExt hVal
  cases hS : (freezeMap word word_inj rt).set k v with
  | none =>
    exact absurd (congrArg (freezeMap word word_inj rt).word hk)
      (FrozenMap.absent_of_set_none _ k v hS i hi)
  | some fm' =>
    refine ⟨fm', rfl, ?_⟩
    rw [FrozenMap.set_get? _ fm' k v k hS, if_pos rfl]

/-- Store commutativity at non-target keys: for `q ≠ k`, inserting `k`
in the builder phase does not affect `q`'s lookup after freezing. -/
theorem freezeMap_store_commutes_other_key [BEq κ] [Hashable κ] [LawfulBEq κ] (word : κ → Nat)
    (word_inj : ∀ a b, word a = word b → a = b)
    (rt : RHTable κ ν) (k q : κ) (v : ν) (hExt : rt.invExt)
    (hNe : ¬(k == q) = true) :
    (freezeMap word word_inj (rt.insert k v)).get? q = (freezeMap word word_inj rt).get? q := by
  rw [← freezeMap_get?_eq word word_inj (rt.insert k v) q (rt.insert_preserves_invExt k v hExt),
      RHTable.get_after_insert_ne rt k q v hNe hExt,
      freezeMap_get?_eq word word_inj rt q hExt]

/-- Store commutativity (combined): for an existing key `k`, both the builder
path (insert then freeze) and the frozen path (freeze then set) agree on all
lookups. At key `k` both return `some v`; at other keys both return the
original frozen value. -/
theorem freezeMap_store_commutes_all [BEq κ] [Hashable κ] [LawfulBEq κ] (word : κ → Nat)
    (word_inj : ∀ a b, word a = word b → a = b)
    (rt : RHTable κ ν) (k q : κ) (v : ν) (hExt : rt.invExt)
    (hExists : rt.get? k ≠ none) :
    (freezeMap word word_inj (rt.insert k v)).get? q =
    if (q == k) = true then some v else (freezeMap word word_inj rt).get? q := by
  by_cases hQK : (q == k) = true
  · have hQeq : q = k := eq_of_beq hQK
    subst hQeq
    simp
    exact freezeMap_store_commutes_at_key word word_inj rt q v hExt hExists
  · simp [hQK]
    exact freezeMap_store_commutes_other_key word word_inj rt k q v hExt
      (fun h => hQK (by rw [BEq.comm]; exact h))

-- ============================================================================
-- Sub-task 3: Thread Store/Lookup Commutativity
-- ============================================================================

/-- Thread lookup commutativity: looking up a thread (as an object) in the
frozen system state yields the same result as looking up in the builder
state and applying `freezeObject`. Instantiation of `lookup_freeze_objects`
for thread-typed objects. -/
theorem thread_lookup_commutes (ist : IntermediateState)
    (tid : SeLe4n.ThreadId) :
    (ist.state.objects.get? tid.toObjId).map freezeObject =
    (freeze ist).objects.get? tid.toObjId :=
  lookup_freeze_objects ist tid.toObjId

/-- Thread store commutativity at target key: after a builder-phase insert
of a TCB object at `tid`, freezing yields `some (freezeObject tcbObj)` at
that thread's key. -/
theorem thread_store_commutes_at_key (ist : IntermediateState)
    (tid : SeLe4n.ThreadId) (tcb : TCB)
    (_hExists : ist.state.objects.get? tid.toObjId ≠ none)
    (fm : FrozenMap SeLe4n.ObjId FrozenKernelObject) (hSeed : ∀ k, fm.get? k = none) :
    ((ist.state.objects.insert tid.toObjId (KernelObject.tcb tcb)).toList.foldl
      (fun fm kv => fm.insert kv.1 (freezeObject kv.2)) fm).get? tid.toObjId =
    some (FrozenKernelObject.tcb tcb) := by
  rw [freezeObjects_get? _
    (ObjectStore.invExt_insert ist.state.objects tid.toObjId _ ist.hAllTables.objects.1) fm hSeed]
  rw [ObjectStore.getElem?_insert_self ist.state.objects tid.toObjId _ ist.hAllTables.objects.1]
  rfl

/-- Thread store preserves non-object fields: modifying the objects table
(via `ObjectStore.insert`) does not affect the frozen interrupt line states, because
`freeze` copies them from `st.irqSignalLines`. If the pre- and post-update states
share the same `irqSignalLines`, the frozen states agree. -/
theorem thread_store_preserves_irqSignalLines_freeze
    (ist₁ ist₂ : IntermediateState)
    (hIrq : ist₁.state.irqSignalLines = ist₂.state.irqSignalLines) :
    (freeze ist₁).irqSignalLines = (freeze ist₂).irqSignalLines := hIrq

-- ============================================================================
-- Sub-task 5: Composition Theorem
-- ============================================================================

/-- Sequential value update composition: applying two builder-phase inserts
at existing keys and then freezing yields the same lookups as freezing and
applying two frozen sets. Stated at the lookup level for arbitrary query key.

The proof reduces to two applications of `freezeMap_store_commutes_all`,
using `insert_preserves_invExt` to thread the invariant through. -/
theorem freezeMap_sequential_stores_commute [BEq κ] [Hashable κ] [LawfulBEq κ] (word : κ → Nat)
    (word_inj : ∀ a b, word a = word b → a = b)
    (rt : RHTable κ ν) (k₁ k₂ : κ) (v₁ v₂ : ν) (q : κ)
    (hExt : rt.invExt)
    (hExists₁ : rt.get? k₁ ≠ none)
    (hExists₂ : (rt.insert k₁ v₁).get? k₂ ≠ none) :
    (freezeMap word word_inj ((rt.insert k₁ v₁).insert k₂ v₂)).get? q =
    if (q == k₂) = true then some v₂
    else if (q == k₁) = true then some v₁
    else (freezeMap word word_inj rt).get? q := by
  have hExt₁ := rt.insert_preserves_invExt k₁ v₁ hExt
  rw [freezeMap_store_commutes_all word word_inj (rt.insert k₁ v₁) k₂ q v₂ hExt₁ hExists₂]
  split
  · -- q == k₂: both sides are some v₂
    rfl
  · -- q ≠ k₂: reduce to single-insert commutativity
    rw [freezeMap_store_commutes_all word word_inj rt k₁ q v₁ hExt hExists₁]

/-- General composition: any single builder-phase insert at an existing key
commutes with freeze, and the `invExt` invariant is preserved. This enables
inductive reasoning about arbitrary-length sequences of value updates:
each step preserves `invExt` and commutes individually, so the composition
commutes by transitivity via `freezeMap_store_commutes_all`.

This theorem packages the key invariant threading: after an insert at an
existing key, the resulting table still has `invExt`, enabling the next
insert-then-freeze step. -/
theorem freezeMap_insert_step [BEq κ] [Hashable κ] [LawfulBEq κ] (word : κ → Nat)
    (word_inj : ∀ a b, word a = word b → a = b)
    (rt : RHTable κ ν) (k : κ) (v : ν) (hExt : rt.invExt)
    (hExists : rt.get? k ≠ none) :
    (rt.insert k v).invExt ∧
    ∀ q, (freezeMap word word_inj (rt.insert k v)).get? q =
      if (q == k) = true then some v else (freezeMap word word_inj rt).get? q :=
  ⟨rt.insert_preserves_invExt k v hExt,
   fun q => freezeMap_store_commutes_all word word_inj rt k q v hExt hExists⟩

end SeLe4n.Model
