-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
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

The core insight: `freezeMap rt` constructs a `FrozenMap` whose `indexMap`
maps each key to its sequential position in `rt.toList`, and whose `data`
array holds the corresponding values.

**Proof approach**: We prove the equivalence by cases on `rt.get? k`:
- **`none`**: No slot has key `k` → `toList` has no entry with key `k` →
  the indexMap foldl never inserts `k` → `indexMap.get? k = none` →
  `FrozenMap.get? k = none`.
- **`some v`**: Slot `p` has entry `(k, v)` → `toList` includes `(k, v)` →
  the indexMap foldl inserts `k` at some position `i` → `data[i] = v` →
  `FrozenMap.get? k = some v`.
-/

-- ============================================================================
-- Q6-A: freezeMap index construction — absent key preservation
-- ============================================================================

/-- Q6-A helper: If a key `k` is not BEq-equal to any entry key in the list,
and `k` is absent from the initial index table, then after the indexMap foldl,
`k` is still absent from the index table. -/
private theorem freezeMap_indexMap_absent [BEq κ] [Hashable κ] [LawfulBEq κ]
    (entries : List (κ × ν)) (k : κ)
    (init : RHTable κ Nat) (n : Nat) (hInitInv : init.invExt)
    (hInitAbsent : init.get? k = none)
    (hAbsent : ∀ p, p ∈ entries → ¬(p.1 == k) = true) :
    (entries.foldl (fun (acc, j) (k', _) => (acc.insert k' j, j + 1))
      (init, n)).1.get? k = none := by
  induction entries generalizing init n with
  | nil => simpa [List.foldl]
  | cons hd tl ih =>
    simp only [List.foldl]
    have hNe : ¬(hd.1 == k) = true := hAbsent hd (.head _)
    have hTlAbsent : ∀ p, p ∈ tl → ¬(p.1 == k) = true :=
      fun p hp => hAbsent p (.tail _ hp)
    have hInsInv := init.insert_preserves_invExt hd.1 n hInitInv
    have hInsAbsent : (init.insert hd.1 n).get? k = none :=
      RHTable.get_after_insert_ne init hd.1 k n hNe hInitInv
        ▸ hInitAbsent
    exact ih (init.insert hd.1 n) (n + 1) hInsInv hInsAbsent hTlAbsent

-- ============================================================================
-- Q6-A: freezeMap index construction — present key characterization
-- ============================================================================

/-- Q6-A helper: The indexMap foldl correctly maps the head entry's key to the
current counter value. For the entry at position 0 in the list, the result
indexMap maps its key to `n` (the starting counter). -/
private theorem freezeMap_indexMap_head [BEq κ] [Hashable κ] [LawfulBEq κ]
    (k : κ) (v : ν) (tl : List (κ × ν))
    (hAbsent : ∀ p, p ∈ tl → ¬(p.1 == k) = true)
    (init : RHTable κ Nat) (n : Nat) (hInitInv : init.invExt)
    (_hInitAbsent : init.get? k = none) :
    (((k, v) :: tl).foldl (fun (acc, j) (k', _) => (acc.insert k' j, j + 1))
      (init, n)).1.get? k = some n := by
  simp only [List.foldl]
  -- After inserting k → n, the new table has get? k = some n
  have hInsInv := init.insert_preserves_invExt k n hInitInv
  have hInsGet : (init.insert k n).get? k = some n :=
    RHTable.get_after_insert_eq init k n hInitInv
  -- Now we fold over tl, inserting keys that are ≠ k
  -- So k stays at value n
  suffices h : (tl.foldl (fun (acc, j) (k', _) => (acc.insert k' j, j + 1))
      (init.insert k n, n + 1)).1.get? k = some n from h
  -- Prove by induction that folding over tl doesn't change the value for k
  exact freezeMap_foldl_preserves_value tl k n (init.insert k n)
    (n + 1) hInsInv hInsGet hAbsent
where
  /-- Folding over entries that don't contain key `k` preserves `get? k`. -/
  freezeMap_foldl_preserves_value [BEq κ] [Hashable κ] [LawfulBEq κ]
      (entries : List (κ × ν)) (k : κ) (val : Nat)
      (init : RHTable κ Nat) (n : Nat)
      (hInitInv : init.invExt)
      (hInitGet : init.get? k = some val)
      (hAbsent : ∀ p, p ∈ entries → ¬(p.1 == k) = true) :
      (entries.foldl (fun (acc, j) (k', _) => (acc.insert k' j, j + 1))
        (init, n)).1.get? k = some val := by
    induction entries generalizing init n with
    | nil => simpa [List.foldl]
    | cons hd tl ih =>
      simp only [List.foldl]
      have hNe : ¬(hd.1 == k) = true := hAbsent hd (.head _)
      have hInsInv := init.insert_preserves_invExt hd.1 n hInitInv
      have hInsGet : (init.insert hd.1 n).get? k = some val := by
        rw [RHTable.get_after_insert_ne init hd.1 k n hNe hInitInv]
        exact hInitGet
      exact ih (init.insert hd.1 n) (n + 1) hInsInv hInsGet
        (fun p hp => hAbsent p (.tail _ hp))

-- ============================================================================
-- Q6-A: Core freezeMap lookup equivalence
-- ============================================================================

/-- Q6-A helper: General indexMap position lemma. If `(k, v)` is in `entries`
and no earlier entry has the same key (no duplicate keys property), then
after the indexMap foldl, `indexMap.get? k = some (n + position)` where
`position` is k's index in entries.

This is proven by induction on entries, using:
- `freezeMap_indexMap_head` for the case when k is the head
- `freezeMap_foldl_preserves_value` (inside indexMap_head) for preservation -/
private theorem freezeMap_indexMap_at_pos [BEq κ] [Hashable κ] [LawfulBEq κ]
    (entries : List (κ × ν)) (k : κ) (v : ν)
    (hMem : (k, v) ∈ entries)
    (hNoDup : ∀ (i j : Nat) (hi : i < entries.length) (hj : j < entries.length),
      (entries[i].1 == entries[j].1) = true → i = j)
    (init : RHTable κ Nat) (n : Nat) (hInitInv : init.invExt)
    (hInitAbsent : ∀ p, p ∈ entries → init.get? p.1 = none) :
    ∃ (pos : Nat) (_ : pos < entries.length),
      entries[pos] = (k, v) ∧
      (entries.foldl (fun (acc, j) (k', _) => (acc.insert k' j, j + 1))
        (init, n)).1.get? k = some (n + pos) := by
  induction entries generalizing init n with
  | nil => cases hMem
  | cons hd tl ih =>
    have hConsLen : (hd :: tl).length = tl.length + 1 := List.length_cons
    -- Helper: use noDupKeys to show head key differs from any tail entry key
    have noDup_head_tail : ∀ (j : Nat) (hj : j < tl.length),
        ¬((hd :: tl)[0].1 == tl[j].1) = true := by
      intro j hj hBeq
      have hj1 : j + 1 < (hd :: tl).length := by rw [hConsLen]; omega
      have h0 : 0 < (hd :: tl).length := by rw [hConsLen]; omega
      have hGetJ1 : (hd :: tl)[j + 1] = tl[j] := List.getElem_cons_succ ..
      have := hNoDup 0 (j + 1) h0 hj1 (by rw [hGetJ1]; exact hBeq)
      omega
    cases hMem with
    | head =>
      -- k = hd.1, v = hd.2, position = 0
      have h0Bound : 0 < ((k, v) :: tl).length := by rw [List.length_cons]; omega
      refine ⟨0, h0Bound, rfl, ?_⟩
      simp only [Nat.add_zero]
      have hTlAbsent : ∀ p, p ∈ tl → ¬(p.1 == k) = true := by
        intro p hP hBeq
        have ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hP
        exact noDup_head_tail j hj (by rw [hjEq, BEq.comm]; exact hBeq)
      exact freezeMap_indexMap_head k v tl hTlAbsent init n hInitInv
        (hInitAbsent (k, v) (.head _))
    | tail _ hTlMem =>
      simp only [List.foldl]
      have hHdNe : ¬(hd.1 == k) = true := by
        intro hBeq
        have ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hTlMem
        exact noDup_head_tail j hj (by rw [hjEq]; simp [hBeq])
      have hInsInv := init.insert_preserves_invExt hd.1 n hInitInv
      have hTlNoDup : ∀ (i j : Nat) (hi : i < tl.length) (hj : j < tl.length),
          (tl[i].1 == tl[j].1) = true → i = j := by
        intro i j hi hj hBeq
        have hi1 : i + 1 < (hd :: tl).length := by rw [hConsLen]; omega
        have hj1 : j + 1 < (hd :: tl).length := by rw [hConsLen]; omega
        have hGi : (hd :: tl)[i + 1] = tl[i] := List.getElem_cons_succ ..
        have hGj : (hd :: tl)[j + 1] = tl[j] := List.getElem_cons_succ ..
        have := hNoDup (i + 1) (j + 1) hi1 hj1 (by rw [hGi, hGj]; exact hBeq)
        omega
      have hInsAbsent : ∀ p, p ∈ tl → (init.insert hd.1 n).get? p.1 = none := by
        intro p hP
        have hPNe : ¬(hd.1 == p.1) = true := by
          intro hBeq
          have ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hP
          exact noDup_head_tail j hj (by rw [hjEq]; exact hBeq)
        rw [RHTable.get_after_insert_ne init hd.1 p.1 n hPNe hInitInv]
        exact hInitAbsent p (.tail _ hP)
      have ⟨pos, hPos, hEntry, hIdx⟩ := ih hTlMem hTlNoDup
        (init.insert hd.1 n) (n + 1) hInsInv hInsAbsent
      have hBound : pos + 1 < (hd :: tl).length := by rw [hConsLen]; omega
      have hEntryFull : (hd :: tl)[pos + 1] = (k, v) := by
        show (hd :: tl)[pos + 1] = (k, v)
        rw [List.getElem_cons_succ]; exact hEntry
      refine ⟨pos + 1, hBound, hEntryFull, ?_⟩
      have hArith : n + 1 + pos = n + (pos + 1) := by omega
      rw [hArith] at hIdx; exact hIdx

theorem freezeMap_get?_eq [BEq κ] [Hashable κ] [LawfulBEq κ]
    (rt : RHTable κ ν) (k : κ) (hExt : rt.invExt) :
    rt.get? k = (freezeMap rt).get? k := by
  cases hGet : rt.get? k with
  | none =>
    -- k is absent: indexMap has no entry for k, so FrozenMap.get? k = none
    unfold freezeMap FrozenMap.get?
    simp only []
    have hAbsent : ∀ v, (k, v) ∉ rt.toList :=
      toList_absent_of_get_none rt k hExt hGet
    have hAbsentEntries : ∀ p, p ∈ rt.toList → ¬(p.1 == k) = true := by
      intro p hP hBeq
      exact hAbsent p.2 (eq_of_beq hBeq ▸ hP)
    have hIdxNone := freezeMap_indexMap_absent rt.toList k
      (RHTable.empty 16) 0 (RHTable.empty_invExt 16 (by omega))
      (RHTable.getElem?_empty _ _ k)
      hAbsentEntries
    rw [hIdxNone]
  | some v =>
    -- k maps to v: find k in toList, show frozen map returns v
    have hMem := toList_contains_of_get rt k v hExt hGet
    -- toList has no duplicate keys
    have hNoDup : ∀ (i j : Nat) (hi : i < rt.toList.length) (hj : j < rt.toList.length),
        (rt.toList[i].1 == rt.toList[j].1) = true → i = j :=
      toList_noDupKeys rt hExt
    have hInitAbsent : ∀ p, p ∈ rt.toList →
        (RHTable.empty 16 (by omega) : RHTable κ Nat).get? p.1 = none :=
      fun p _ => RHTable.getElem?_empty _ _ p.1
    -- Get the position and indexMap value
    have ⟨pos, hPos, hEntry, hIdx⟩ := freezeMap_indexMap_at_pos
      rt.toList k v hMem hNoDup
      (RHTable.empty 16) 0 (RHTable.empty_invExt 16 (by omega)) hInitAbsent
    -- Now show FrozenMap.get? k = some v
    simp only [Nat.zero_add] at hIdx
    -- Compute (freezeMap rt).get? k step by step
    -- Step 1: indexMap.get? k = some pos
    have hIdxMap : (freezeMap rt).indexMap.get? k = some pos := hIdx
    -- Step 2: data array properties
    have hMapLen : (rt.toList.map (·.2)).length = rt.toList.length :=
      List.length_map _
    have hArrLen : (rt.toList.map (·.2)).toArray.size = rt.toList.length := by
      simp [List.size_toArray, hMapLen]
    have hPosData : pos < (freezeMap rt).data.size := hArrLen ▸ hPos
    -- Step 3: data[pos] = v
    have hDataVal : (freezeMap rt).data[pos]'hPosData = v := by
      show (rt.toList.map (·.2)).toArray[pos] = v
      have hArrIdx : pos < (rt.toList.map (·.2)).toArray.size := hPosData
      rw [List.getElem_toArray hArrIdx]
      rw [show (rt.toList.map (·.2))[pos] = (rt.toList[pos]).2 from
        List.getElem_map ..]
      rw [hEntry]
    -- Step 4: Combine via FrozenMap.get? definition
    have : (freezeMap rt).get? k = some v := by
      unfold FrozenMap.get?
      rw [hIdxMap]
      simp [hPosData, hDataVal]
    exact this.symm

-- ============================================================================
-- Q6-A: Value-mapped freeze (for objects field)
-- ============================================================================

/-- Q6-A helper: The indexMap foldl depends only on keys, not values.
Mapping values through an arbitrary function `f` does not change the resulting
indexMap. This enables the `lookup_freeze_objects` proof where values are
transformed by `freezeObject` before constructing the frozen map. -/
private theorem foldl_indexMap_map_values [BEq κ] [Hashable κ] [LawfulBEq κ]
    (entries : List (κ × α)) (f : α → β)
    (init : RHTable κ Nat) (n : Nat) :
    ((entries.map (fun (k, v) => (k, f v))).foldl
      (fun (acc, i) (k', _) => (acc.insert k' i, i + 1)) (init, n)) =
    (entries.foldl (fun (acc, i) (k', _) => (acc.insert k' i, i + 1))
      (init, n)) := by
  induction entries generalizing init n with
  | nil => simp [List.foldl]
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldl_cons]
    exact ih (init.insert hd.1 n) (n + 1)

/-- Q6-A helper: Extracting `.2` after mapping a pair function that transforms
only values is equivalent to mapping the value function then applying it. -/
private theorem map_snd_map_pair [BEq κ] [Hashable κ] [LawfulBEq κ]
    (entries : List (κ × α)) (f : α → β) :
    (entries.map (fun (k, v) => (k, f v))).map (·.2) =
    (entries.map (·.2)).map f := by
  induction entries with
  | nil => rfl
  | cons hd tl ih => simp [List.map_cons, ih]

/-- Q6-A helper: Freeze a map with a value transformation. Mirrors the custom
object freeze path in `freeze` but expressed as a general combinator, enabling
reuse of the `freezeMap_get?_eq` machinery. -/
private def freezeMapWith [BEq κ] [Hashable κ] [LawfulBEq κ]
    (rt : RHTable κ α) (f : α → β) : FrozenMap κ β :=
  let entries := rt.toList
  let mapped := entries.map (fun (k, v) => (k, f v))
  let data := (mapped.map (·.2)).toArray
  let indexMap := (mapped.foldl (fun (acc, i) (k', _) =>
    (acc.insert k' i, i + 1)) (RHTable.empty 16, 0)).1
  { data := data, indexMap := indexMap }

/-- Q6-A helper: `freezeMapWith` preserves lookup with value transformation. -/
private theorem freezeMapWith_get?_eq [BEq κ] [Hashable κ] [LawfulBEq κ]
    (rt : RHTable κ α) (f : α → β) (k : κ) (hExt : rt.invExt) :
    (rt.get? k).map f = (freezeMapWith rt f).get? k := by
  rw [freezeMap_get?_eq rt k hExt]
  -- Goal: ((freezeMap rt).get? k).map f = (freezeMapWith rt f).get? k
  unfold FrozenMap.get? freezeMapWith freezeMap
  simp only [foldl_indexMap_map_values]
  -- Now both sides use the same indexMap
  cases rt.toList.foldl (fun (acc, i) (k', _) => (acc.insert k' i, i + 1))
    (RHTable.empty 16, 0) |>.1 |>.get? k with
  | none => rfl
  | some idx =>
    simp only [Option.map, map_snd_map_pair]
    -- Case split on the underlying list length (both arrays derive from toList)
    by_cases hLen : idx < rt.toList.length
    · -- In bounds: both if-then-else return some, values agree via f
      simp [hLen]
    · -- Out of bounds: both return none
      simp [hLen]

/-- Q6-A: objects lookup preserved by freeze (with value transformation).
The objects field undergoes `freezeObject` during freeze, so the equivalence
relates `(get? k).map freezeObject` to the frozen map's `get? k`. -/
theorem lookup_freeze_objects (ist : IntermediateState) (k : SeLe4n.ObjId) :
    (ist.state.objects.get? k).map freezeObject = (freeze ist).objects.get? k := by
  -- (freeze ist).objects is definitionally freezeMapWith ist.state.objects freezeObject
  have hDef : (freeze ist).objects = freezeMapWith ist.state.objects freezeObject := rfl
  rw [hDef]
  exact freezeMapWith_get?_eq ist.state.objects freezeObject k ist.hAllTables.objects.1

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
    SystemState.taintWordsAt_eq, RHTable_getElem?_eq_get?, ← lookup_freeze_objects]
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
  rw [← lookup_freeze_objects, RHTable_getElem?_eq_get?]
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

/-- Q6-A: interfaceRegistry lookup preserved by freeze. -/
theorem lookup_freeze_interfaceRegistry (ist : IntermediateState) (k : SeLe4n.InterfaceId) :
    ist.state.interfaceRegistry.get? k = (freeze ist).interfaceRegistry.get? k := by
  exact freezeMap_get?_eq ist.state.interfaceRegistry k ist.hAllTables.interfaceRegistry.1

/-- Q6-A: objectTypes lookup preserved by freeze. -/
theorem lookup_freeze_objectTypes (ist : IntermediateState) (k : SeLe4n.ObjId) :
    ist.state.lifecycle.objectTypes.get? k = (freeze ist).objectTypes.get? k := by
  simp only [FrozenSystemState.objectTypes, freeze, SeLe4n.Erased.out_map,
    LifecycleMetadata.objectTypes]
  exact freezeMap_get?_eq ist.state.lifecycle.objectTypes k ist.hAllTables.objectTypes.1

/-- Q6-A: objectIndexSet membership preserved by freeze. -/
theorem lookup_freeze_objectIndexSet (ist : IntermediateState) (k : SeLe4n.ObjId) :
    ist.state.objectIndexSet.table.get? k =
      (freeze ist).objectIndexSet.get? k := by
  simp only [FrozenSystemState.objectIndexSet, freeze, SeLe4n.Erased.out_map,
    SystemState.objectIndexSet]
  exact freezeMap_get?_eq ist.state.objectIndexSet.table k
    ist.hAllTables.objectIndexSet.1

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
  exact freezeMap_get?_eq (ist.state.scheduler.runQueueOnCore bootCoreId).byPriorityTable p
    (ist.state.scheduler.runQueueOnCore bootCoreId).byPriorityTable_invExtK.1

/-- AK7-B: Lookup equivalence for `runQueue.threadPriority` across freeze. -/
theorem lookup_freeze_threadPriority (ist : IntermediateState) (tid : SeLe4n.ThreadId)
    (hR : ist.state.runQueueRefinedOnCore bootCoreId) :
    (ist.state.scheduler.runQueueOnCore bootCoreId).threadPriorityTable.get? tid =
      (freeze ist).scheduler.threadPriority.get? tid := by
  show _ = (freezeScheduler ist.state).threadPriority.get? tid
  rw [freezeScheduler_threadPriority_eq hR]
  exact freezeMap_get?_eq (ist.state.scheduler.runQueueOnCore bootCoreId).threadPriorityTable tid
    (ist.state.scheduler.runQueueOnCore bootCoreId).threadPriorityTable_invExtK.1

/-- AK7-B: Lookup equivalence for the run queue's membership across freeze. -/
theorem lookup_freeze_membership (ist : IntermediateState) (tid : SeLe4n.ThreadId)
    (hR : ist.state.runQueueRefinedOnCore bootCoreId) :
    (ist.state.scheduler.runQueueOnCore bootCoreId).membershipTable.get? tid =
      (freeze ist).scheduler.membership.get? tid := by
  show _ = (freezeScheduler ist.state).membership.get? tid
  rw [freezeScheduler_membership_eq hR]
  exact freezeMap_get?_eq (ist.state.scheduler.runQueueOnCore bootCoreId).membershipTable tid
    (ist.state.scheduler.runQueueOnCore bootCoreId).membershipTable_invExtK.1

-- ============================================================================
-- Q6-B: CNode Radix Lookup Equivalence
-- ============================================================================

/-- Q6-B shared helper: If slot `i` in the RHTable is occupied by entry `e`,
then `get? e.key ≠ none`. Proven via toList membership + contrapositive of
`toList_absent_of_get_none`. -/
private theorem get_ne_none_of_slot_occupied [BEq κ] [Hashable κ] [LawfulBEq κ]
    (rt : RHTable κ ν) (hExt : rt.invExt)
    (i : Nat) (hi : i < rt.capacity)
    (e : RHEntry κ ν) (hSlot : rt.slots[i]'(rt.hSlotsLen ▸ hi) = some e) :
    rt.get? e.key ≠ none := by
  intro hNone
  have hIdx : i < rt.slots.size := by rw [rt.hSlotsLen]; exact hi
  have hSlotInList : some e ∈ rt.slots.toList :=
    List.mem_of_getElem (show rt.slots.toList[i] = some e from by
      rw [Array.getElem_toList]; exact hSlot)
  have hInToList : (e.key, e.value) ∈ rt.toList := by
    unfold RHTable.toList RHTable.fold; rw [← Array.foldl_toList]
    exact foldl_toList_mem_backward rt.slots.toList [] e hSlotInList
  exact toList_absent_of_get_none rt e.key hExt hNone e.value hInToList

/-! ### Q6-B: CNode radix lookup equivalence

The `buildCNodeRadix` fold over an RHTable inserts each slot-capability pair
into a `CNodeRadix`. After the fold, looking up any slot in the radix tree
returns the same value as in the original RHTable, provided:
1. The RHTable satisfies `invExt` (for `noDupKeys`)
2. All slot keys map to distinct radix indices (`UniqueRadixIndices`)

This is proven by fold induction using `lookup_insert_self` and
`lookup_insert_ne` from Q4-C. -/

/-- Q6-B helper: Folding with a generic step function preserves `lookup`
for keys whose radix index doesn't collide with any occupied entry. The step
function must satisfy: `f acc none = acc` and `f acc (some e) = acc.insert ...`.
This avoids Lean 4's `match` compilation identity issue. -/
private theorem foldl_generic_preserves_lookup
    (slots : List (Option (RHEntry SeLe4n.Slot Capability)))
    (tree : CNodeRadix) (slot : SeLe4n.Slot) (cap : Capability)
    (f : CNodeRadix → Option (RHEntry SeLe4n.Slot Capability) → CNodeRadix)
    (hFNone : ∀ acc, f acc none = acc)
    (hFSome : ∀ acc e, f acc (some e) = acc.insert e.key e.value)
    (hLookup : tree.lookup slot = some cap)
    (hNoCollision : ∀ (i : Nat) (hi : i < slots.length)
      (ei : RHEntry SeLe4n.Slot Capability),
      slots[i] = some ei →
      extractBits ei.key.toNat 0 tree.radixWidth ≠
        extractBits slot.toNat 0 tree.radixWidth) :
    (slots.foldl f tree).lookup slot = some cap := by
  induction slots generalizing tree with
  | nil => simpa [List.foldl]
  | cons hd tl ih =>
    simp only [List.foldl]
    cases hHd : hd with
    | none =>
      rw [hFNone]
      exact ih tree hLookup (fun i hi ei hSi =>
        hNoCollision (i + 1) (by simp [List.length_cons]; omega) ei
          (by simp [hSi]))
    | some e =>
      rw [hFSome]
      have hNe := hNoCollision 0 (by simp) e (by simp [hHd])
      have hPres := CNodeRadix.lookup_insert_ne tree e.key slot e.value hNe
      have hRW := CNodeRadix.insert_radixWidth tree e.key e.value
      have hLookup' : (tree.insert e.key e.value).lookup slot = some cap := by
        rw [hPres]; exact hLookup
      exact ih (tree.insert e.key e.value) hLookup'
        (fun i hi ei hSi => by
          rw [hRW]
          exact hNoCollision (i + 1) (by simp [List.length_cons]; omega) ei
            (by simp [hSi]))

/-- Q6-B helper: Folding with a generic step function preserves
`lookup slot = none` when no entry has the same radix index as `slot`. -/
private theorem foldl_generic_preserves_none
    (slots : List (Option (RHEntry SeLe4n.Slot Capability)))
    (tree : CNodeRadix) (slot : SeLe4n.Slot)
    (f : CNodeRadix → Option (RHEntry SeLe4n.Slot Capability) → CNodeRadix)
    (hFNone : ∀ acc, f acc none = acc)
    (hFSome : ∀ acc e, f acc (some e) = acc.insert e.key e.value)
    (hLookup : tree.lookup slot = none)
    (hNoCollision : ∀ (i : Nat) (hi : i < slots.length)
      (ei : RHEntry SeLe4n.Slot Capability),
      slots[i] = some ei →
      extractBits ei.key.toNat 0 tree.radixWidth ≠
        extractBits slot.toNat 0 tree.radixWidth) :
    (slots.foldl f tree).lookup slot = none := by
  induction slots generalizing tree with
  | nil => simpa [List.foldl]
  | cons hd tl ih =>
    simp only [List.foldl]
    cases hHd : hd with
    | none =>
      rw [hFNone]
      exact ih tree hLookup (fun i hi ei hSi =>
        hNoCollision (i + 1) (by simp [List.length_cons]; omega) ei
          (by simp [hSi]))
    | some e =>
      rw [hFSome]
      have hNe := hNoCollision 0 (by simp) e (by simp [hHd])
      have hPres := CNodeRadix.lookup_insert_ne tree e.key slot e.value hNe
      have hRW := CNodeRadix.insert_radixWidth tree e.key e.value
      have hLookup' : (tree.insert e.key e.value).lookup slot = none := by
        rw [hPres]; exact hLookup
      exact ih (tree.insert e.key e.value) hLookup'
        (fun i hi ei' hSi' => by
          rw [hRW]
          exact hNoCollision (i + 1) (by simp [List.length_cons]; omega) ei'
            (by simp [hSi']))

/-- Q6-B helper: Folding with a generic step function establishes
`lookup slot = some cap` when the list contains an occupied entry with
key `slot` and value `cap`, and all occupied entries have pairwise
distinct radix indices. -/
private theorem foldl_generic_establishes_lookup
    (slots : List (Option (RHEntry SeLe4n.Slot Capability)))
    (tree : CNodeRadix) (slot : SeLe4n.Slot) (cap : Capability)
    (f : CNodeRadix → Option (RHEntry SeLe4n.Slot Capability) → CNodeRadix)
    (hFNone : ∀ acc, f acc none = acc)
    (hFSome : ∀ acc e, f acc (some e) = acc.insert e.key e.value)
    (hOcc : ∃ (i : Nat) (hi : i < slots.length) (ei : RHEntry SeLe4n.Slot Capability),
      slots[i] = some ei ∧ ei.key = slot ∧ ei.value = cap)
    (hNoDup : ∀ (i j : Nat) (hi : i < slots.length) (hj : j < slots.length)
      (ei ej : RHEntry SeLe4n.Slot Capability),
      slots[i] = some ei → slots[j] = some ej → ei.key = ej.key → i = j)
    (hRadixUniq : ∀ (i j : Nat) (hi : i < slots.length) (hj : j < slots.length)
      (ei ej : RHEntry SeLe4n.Slot Capability),
      slots[i] = some ei → slots[j] = some ej → i ≠ j →
      extractBits ei.key.toNat 0 tree.radixWidth ≠
        extractBits ej.key.toNat 0 tree.radixWidth) :
    (slots.foldl f tree).lookup slot = some cap := by
  induction slots generalizing tree with
  | nil => obtain ⟨i, hi, _⟩ := hOcc; simp at hi
  | cons hd tl ih =>
    simp only [List.foldl]
    have hConsLen := List.length_cons (a := hd) (as := tl)
    have hNoDupTl : ∀ i j (hi : i < tl.length) (hj : j < tl.length)
        (ei ej : RHEntry SeLe4n.Slot Capability),
        tl[i] = some ei → tl[j] = some ej → ei.key = ej.key → i = j := by
      intro i j hi hj ei ej hSi hSj hK
      have := hNoDup (i + 1) (j + 1)
        (by rw [hConsLen]; omega) (by rw [hConsLen]; omega) ei ej
        (by simp [hSi]) (by simp [hSj]) hK
      omega
    cases hHd : hd with
    | none =>
      rw [hFNone]
      have hOccTl : ∃ (i : Nat) (hi : i < tl.length)
          (ei : RHEntry SeLe4n.Slot Capability),
          tl[i] = some ei ∧ ei.key = slot ∧ ei.value = cap := by
        obtain ⟨i, hi, ei, hSi, hK, hV⟩ := hOcc
        cases i with
        | zero => simp [hHd] at hSi
        | succ n =>
          exact ⟨n, by rw [hConsLen] at hi; omega, ei,
            by simp at hSi; exact hSi, hK, hV⟩
      exact ih tree hOccTl hNoDupTl
        (fun i j hi hj ei ej hSi hSj hNe => by
          exact hRadixUniq (i + 1) (j + 1)
            (by rw [hConsLen]; omega) (by rw [hConsLen]; omega) ei ej
            (by simp [hSi]) (by simp [hSj]) (by omega))
    | some e =>
      rw [hFSome]
      have hRW := CNodeRadix.insert_radixWidth tree e.key e.value
      have hRadixUniqTl : ∀ i j (hi : i < tl.length) (hj : j < tl.length)
          (ei ej : RHEntry SeLe4n.Slot Capability),
          tl[i] = some ei → tl[j] = some ej → i ≠ j →
          extractBits ei.key.toNat 0 (tree.insert e.key e.value).radixWidth ≠
            extractBits ej.key.toNat 0 (tree.insert e.key e.value).radixWidth := by
        intro i j hi hj ei ej hSi hSj hNe
        exact hRadixUniq (i + 1) (j + 1)
          (by rw [hConsLen]; omega) (by rw [hConsLen]; omega) ei ej
          (by simp [hSi]) (by simp [hSj]) (by omega)
      obtain ⟨idx, hIdx, ei, hSi, hK, hV⟩ := hOcc
      cases idx with
      | zero =>
        -- hSi : (hd :: tl)[0] = some ei, hHd : hd = some e → derive ei = e
        have hEiEq : ei = e := by
          have h1 : hd = some ei := by simpa using hSi
          rw [hHd] at h1; exact (Option.some.inj h1).symm
        have hKe : e.key = slot := hEiEq ▸ hK
        have hVe : e.value = cap := hEiEq ▸ hV
        have hSelf : (tree.insert e.key e.value).lookup slot = some cap := by
          rw [← hKe, ← hVe]; exact CNodeRadix.lookup_insert_self tree e.key e.value
        exact foldl_generic_preserves_lookup tl
          (tree.insert e.key e.value) slot cap f hFNone hFSome hSelf
          (fun i hi ei' hSi' => by
            have hKeyNe : ei'.key ≠ slot := by
              intro hEq
              exact absurd (hNoDup 0 (i + 1)
                (by rw [hConsLen]; omega) (by rw [hConsLen]; omega)
                e ei' (by simp [hHd]) (by simp [hSi']) (hKe.trans hEq.symm)) (by omega)
            have hRI := hRadixUniq (i + 1) 0
              (by rw [hConsLen]; omega) (by rw [hConsLen]; omega)
              ei' e (by simp [hSi']) (by simp [hHd]) (by omega)
            rw [hKe] at hRI; exact hRI)
      | succ n =>
        simp at hSi
        have hOccTl : ∃ (i : Nat) (hi : i < tl.length)
            (ei' : RHEntry SeLe4n.Slot Capability),
            tl[i] = some ei' ∧ ei'.key = slot ∧ ei'.value = cap :=
          ⟨n, by rw [hConsLen] at hIdx; omega, ei, hSi, hK, hV⟩
        exact ih (tree.insert e.key e.value) hOccTl hNoDupTl hRadixUniqTl

/-- Q6-B: Forward direction of CNode slot lookup equivalence. If a slot has
a value in the RHTable-backed slots, the frozen `CNodeRadix` returns the same
value. Requires `slotsUnique` (for `noDupKeys`) and `UniqueRadixIndices`
(distinct slot keys map to distinct radix array positions). -/
theorem lookup_freeze_cnode_slots_some (cn : CNode) (slot : SeLe4n.Slot)
    (cap : Capability) (h : cn.slotsUnique)
    (hUri : UniqueRadixIndices cn.slots.table cn.radixWidth)
    (hGet : cn.slots.get? slot = some cap) :
    (freezeCNodeSlots cn).lookup slot = some cap := by
  -- WS-RC R4.A: unfold `UniqueSlotMap.get?` to underlying RHTable get?.
  have hGetTable : cn.slots.table.get? slot = some cap := hGet
  have ⟨p, hp, e, hSlotP, hKeyE, hValE⟩ :=
    RHTable.get_some_slot_entry cn.slots.table slot cap hGetTable
  have hKeyEq := eq_of_beq hKeyE
  -- Unfold to Array.foldl form, then convert to List.foldl
  unfold freezeCNodeSlots CNodeRadix.ofCNode buildCNodeRadix CNodeConfig.ofCNode
  unfold RHTable.fold; rw [← Array.foldl_toList]
  -- Use generic helper (avoids match compilation identity issues)
  have hSlotsSz : p < cn.slots.table.slots.size := by rw [cn.slots.table.hSlotsLen]; exact hp
  have hP' : p < cn.slots.table.slots.toList.length := by
    rw [Array.length_toList]; exact hSlotsSz
  refine foldl_generic_establishes_lookup cn.slots.table.slots.toList
    (CNodeRadix.empty _) slot cap _ (fun acc => rfl) (fun acc e => rfl) ?_ ?_ ?_
  · -- hOcc: entry exists at position p
    exact ⟨p, hP', e, by rw [Array.getElem_toList]; exact hSlotP,
      hKeyEq, hValE⟩
  · -- hNoDup: keys unique across occupied slots
    intro i j hi hj ei ej hSi hSj hK
    have hi' : i < cn.slots.table.slots.size := by rw [Array.length_toList] at hi; exact hi
    have hj' : j < cn.slots.table.slots.size := by rw [Array.length_toList] at hj; exact hj
    have hi'' : i < cn.slots.table.capacity := by rw [← cn.slots.table.hSlotsLen]; exact hi'
    have hj'' : j < cn.slots.table.capacity := by rw [← cn.slots.table.hSlotsLen]; exact hj'
    have hSi' : cn.slots.table.slots[i]'hi' = some ei := by
      rw [← Array.getElem_toList]; exact hSi
    have hSj' : cn.slots.table.slots[j]'hj' = some ej := by
      rw [← Array.getElem_toList]; exact hSj
    exact h.1.2.2.1 i j hi'' hj'' ei ej hSi' hSj' (beq_of_eq hK)
  · -- hRadixUniq: distinct entries have distinct radix indices
    intro i j hi hj ei ej hSi hSj hNe
    have hi' : i < cn.slots.table.slots.size := by rw [Array.length_toList] at hi; exact hi
    have hj' : j < cn.slots.table.slots.size := by rw [Array.length_toList] at hj; exact hj
    have hi'' : i < cn.slots.table.capacity := by rw [← cn.slots.table.hSlotsLen]; exact hi'
    have hj'' : j < cn.slots.table.capacity := by rw [← cn.slots.table.hSlotsLen]; exact hj'
    have hSi' : cn.slots.table.slots[i]'hi' = some ei := by
      rw [← Array.getElem_toList]; exact hSi
    have hSj' : cn.slots.table.slots[j]'hj' = some ej := by
      rw [← Array.getElem_toList]; exact hSj
    have hKeyNe : ei.key ≠ ej.key := by
      intro hEq
      exact absurd (h.1.2.2.1 i j hi'' hj'' ei ej hSi' hSj'
        (beq_of_eq hEq)) hNe
    have hGetEi := get_ne_none_of_slot_occupied cn.slots.table h.1 i hi'' ei hSi'
    have hGetEj := get_ne_none_of_slot_occupied cn.slots.table h.1 j hj'' ej hSj'
    show extractBits ei.key.toNat 0
        (CNodeRadix.empty cn.radixWidth).radixWidth ≠
      extractBits ej.key.toNat 0
        (CNodeRadix.empty cn.radixWidth).radixWidth
    simp [CNodeRadix.empty]
    exact hUri ei.key ej.key hGetEi hGetEj hKeyNe

/-- Q6-B: Backward direction of CNode slot lookup equivalence. If a slot is
absent from the RHTable and no present key has the same radix index, then the
frozen `CNodeRadix` also returns `none`. -/
theorem lookup_freeze_cnode_slots_none (cn : CNode) (slot : SeLe4n.Slot)
    (h : cn.slotsUnique)
    (hNone : cn.slots.get? slot = none)
    (hNoCollision : ∀ s, cn.slots.get? s ≠ none → s ≠ slot →
      extractBits s.toNat 0 cn.radixWidth ≠
        extractBits slot.toNat 0 cn.radixWidth) :
    (freezeCNodeSlots cn).lookup slot = none := by
  unfold freezeCNodeSlots CNodeRadix.ofCNode buildCNodeRadix CNodeConfig.ofCNode
  unfold RHTable.fold; rw [← Array.foldl_toList]
  refine foldl_generic_preserves_none cn.slots.table.slots.toList
    (CNodeRadix.empty _) slot _ (fun acc => rfl) (fun acc e => rfl)
    (CNodeRadix.lookup_empty cn.radixWidth slot) ?_
  intro i hi ei hSi
  simp [CNodeRadix.empty]
  have hi' : i < cn.slots.table.slots.size := by rw [Array.length_toList] at hi; exact hi
  have hi'' : i < cn.slots.table.capacity := by rw [← cn.slots.table.hSlotsLen]; exact hi'
  have hSi' : cn.slots.table.slots[i]'hi' = some ei := by
    rw [← Array.getElem_toList]; exact hSi
  have hGetNe := get_ne_none_of_slot_occupied cn.slots h.1 i hi'' ei hSi'
  have hKeyNe : ei.key ≠ slot := by intro hEq; rw [hEq] at hGetNe; exact hGetNe hNone
  exact hNoCollision ei.key hGetNe hKeyNe

-- ============================================================================
-- Q6-C: Structural Properties
-- ============================================================================

/-! ### Q6-C: Structural properties of freeze

Five structural properties establishing that the freeze operation preserves
key structural invariants beyond just lookup semantics. -/

/-- Q6-C2: `freezeMap` preserves entry count. The number of data entries
in the frozen map equals the length of the source table's `toList`. -/
theorem freezeMap_preserves_size [BEq κ] [Hashable κ] [LawfulBEq κ]
    (rt : RHTable κ ν) :
    (freezeMap rt).size = rt.toList.length := by
  unfold FrozenMap.size freezeMap
  simp [List.size_toArray, List.length_map]

/-- Q6-C3: `freezeMap` preserves membership. A key is in the frozen map's
indexMap iff it appears as a key in the source table. -/
theorem freezeMap_preserves_membership [BEq κ] [Hashable κ] [LawfulBEq κ]
    (rt : RHTable κ ν) (k : κ) (hExt : rt.invExt) :
    (rt.get? k).isSome = ((freezeMap rt).get? k).isSome := by
  rw [freezeMap_get?_eq rt k hExt]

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

/-- AK7-H helper: The foldl in `freezeMap` only stores counter values that
lie strictly below `entries.length`. Specifically, after folding over `l`
starting from `(init, n)` with a well-formed `init` whose values are all
`< n`, any value retrieved from the resulting indexMap is `< n + l.length`.

The `init.invExt` hypothesis is threaded through the induction so that
`RHTable.insert` preserves `invExt` and the lookup laws fire correctly. -/
private theorem freezeMap_foldl_values_bounded [BEq κ] [Hashable κ] [LawfulBEq κ]
    (l : List (κ × ν)) :
    ∀ (init : RHTable κ Nat) (n : Nat) (k : κ) (idx : Nat),
      init.invExt →
      (∀ k' idx', init.get? k' = some idx' → idx' < n) →
      (l.foldl (fun (acc, i) (k, _) => (acc.insert k i, i + 1)) (init, n)).1.get? k = some idx →
      idx < n + l.length := by
  classical
  induction l with
  | nil =>
    intro init n k idx _hExt hInitBound hGet
    simp [List.foldl] at hGet
    have : idx < n := hInitBound k idx hGet
    simpa using this
  | cons hd tl ih =>
    intro init n k idx hExt hInitBound hGet
    simp only [List.foldl] at hGet
    -- After one insert step, the new init's bound is that values are < n + 1.
    have hInsExt : (init.insert hd.1 n).invExt :=
      init.insert_preserves_invExt hd.1 n hExt
    have hNextBound : ∀ k' idx', (init.insert hd.1 n).get? k' = some idx' → idx' < n + 1 := by
      intro k' idx' hGet'
      by_cases hEq : (hd.1 == k') = true
      · have hEq' : hd.1 = k' := eq_of_beq hEq
        subst hEq'
        rw [RHTable.get_after_insert_eq init hd.1 n hExt] at hGet'
        cases hGet'; omega
      · rw [RHTable.get_after_insert_ne init hd.1 k' n hEq hExt] at hGet'
        have := hInitBound k' idx' hGet'
        omega
    have hRec := ih (init.insert hd.1 n) (n + 1) k idx hInsExt hNextBound hGet
    simp [List.length_cons]; omega

/-- AK7-H (F-M06 / MEDIUM): `freezeMap rt` produces a well-formed FrozenMap —
every index stored in the built `indexMap` is strictly less than the size
of the data array. This is the preservation proof required by
`FrozenMap.wellFormed`: `get?` can never silently fall through to `none`
because of an out-of-bounds index.

Proof: `data.size = toList.length` by `freezeMap_data_size`. The foldl
that builds `indexMap` starts with an empty RHTable (which vacuously
bounds all keys) and counter `0`, and at each insert puts the current
counter value (strictly less than the current counter + remaining
length). After folding `toList.length` entries, any stored value is
`< 0 + toList.length = data.size`. -/
theorem freezeMap_wellFormed [BEq κ] [Hashable κ] [LawfulBEq κ]
    (rt : RHTable κ ν) : (freezeMap rt).wellFormed := by
  classical
  intro k idx hGet
  -- Unfold the frozen map and reduce to the foldl bound.
  simp only [freezeMap] at hGet
  simp only [freezeMap, List.size_toArray, List.length_map]
  -- Initial RHTable.empty is vacuously bounded — it has no entries.
  have hEmpty : (RHTable.empty 16 (by omega) : RHTable κ Nat).invExt :=
    RHTable.empty_invExt 16 (by omega)
  have hInitBound : ∀ k' idx',
      (RHTable.empty 16 (by omega) : RHTable κ Nat).get? k' = some idx' → idx' < 0 := by
    intro k' idx' hGetInit
    rw [RHTable.getElem?_empty _ _ k'] at hGetInit
    cases hGetInit
  have := freezeMap_foldl_values_bounded rt.toList
    (RHTable.empty 16 (by omega)) 0 k idx hEmpty hInitBound hGet
  simpa using this

/-- Q6-C5: Total coverage — every key present in the source table has a valid
index in the frozen map's data array. -/
theorem freezeMap_total_coverage [BEq κ] [Hashable κ] [LawfulBEq κ]
    (rt : RHTable κ ν) (k : κ) (v : ν) (hExt : rt.invExt)
    (hGet : rt.get? k = some v) :
    ∃ idx, (freezeMap rt).indexMap.get? k = some idx ∧
      idx < (freezeMap rt).data.size := by
  -- Reuse the indexMap position machinery from the core proof
  have hMem := toList_contains_of_get rt k v hExt hGet
  have hNoDup := toList_noDupKeys rt hExt
  have hInitAbsent : ∀ p, p ∈ rt.toList →
      (RHTable.empty 16 (by omega) : RHTable κ Nat).get? p.1 = none :=
    fun p _ => RHTable.getElem?_empty _ _ p.1
  have ⟨pos, hPos, _, hIdx⟩ := freezeMap_indexMap_at_pos
    rt.toList k v hMem hNoDup
    (RHTable.empty 16) 0 (RHTable.empty_invExt 16 (by omega)) hInitAbsent
  simp only [Nat.zero_add] at hIdx
  refine ⟨pos, hIdx, ?_⟩
  -- Show pos < (freezeMap rt).data.size
  show pos < (freezeMap rt).data.size
  simp only [freezeMap, List.size_toArray, List.length_map]
  exact hPos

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
theorem frozen_lookup_transfer [BEq κ] [Hashable κ] [LawfulBEq κ]
    (rt : RHTable κ ν) (k : κ) (hExt : rt.invExt) :
    rt.get? k = (freezeMap rt).get? k :=
  freezeMap_get?_eq rt k hExt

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
        sst.objectIndexSet.table.get? oid = fst.objectIndexSet.get? oid) ∧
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
theorem freezeMap_lookup_commutes [BEq κ] [Hashable κ] [LawfulBEq κ]
    (rt : RHTable κ ν) (k : κ) (hExt : rt.invExt) :
    (freezeMap rt).get? k = rt.get? k :=
  (freezeMap_get?_eq rt k hExt).symm

-- ============================================================================
-- Sub-task 1: Store Commutativity
-- ============================================================================

/-- Store commutativity at the target key: for an existing key `k` in `rt`,
freezing after a builder insert returns `some v` at `k`, and so does a
frozen set after freezing. Both paths agree at the updated key. -/
theorem freezeMap_store_commutes_at_key [BEq κ] [Hashable κ] [LawfulBEq κ]
    (rt : RHTable κ ν) (k : κ) (v : ν) (hExt : rt.invExt)
    (_hExists : rt.get? k ≠ none) :
    (freezeMap (rt.insert k v)).get? k = some v := by
  rw [← freezeMap_get?_eq (rt.insert k v) k (rt.insert_preserves_invExt k v hExt)]
  exact RHTable.get_after_insert_eq rt k v hExt

/-- Store commutativity for the frozen path at the target key: if `k` exists
in the source table, then `FrozenMap.set k v` succeeds and the result maps
`k` to `v`. -/
theorem freezeMap_frozenSet_at_key [BEq κ] [Hashable κ] [LawfulBEq κ]
    (rt : RHTable κ ν) (k : κ) (v : ν) (hExt : rt.invExt)
    (hExists : rt.get? k ≠ none) :
    ∃ fm', (freezeMap rt).set k v = some fm' ∧ fm'.get? k = some v := by
  obtain ⟨val, hVal⟩ := Option.ne_none_iff_exists'.mp hExists
  have ⟨idx, hIdx, hBound⟩ := freezeMap_total_coverage rt k val hExt hVal
  have hSetDef : (freezeMap rt).set k v = some
      { data := (freezeMap rt).data.set idx v, indexMap := (freezeMap rt).indexMap } := by
    unfold FrozenMap.set; rw [hIdx]; simp [hBound]
  refine ⟨{ data := (freezeMap rt).data.set idx v, indexMap := (freezeMap rt).indexMap },
          hSetDef, ?_⟩
  show FrozenMap.get? _ k = some v
  unfold FrozenMap.get?
  simp only [hIdx]
  have hBound' : idx < ((freezeMap rt).data.set idx v).size := by
    rw [Array.size_set]; exact hBound
  rw [dif_pos hBound']
  congr 1
  exact Array.getElem_set_self ..

/-- Store commutativity at non-target keys: for `q ≠ k`, inserting `k`
in the builder phase does not affect `q`'s lookup after freezing. -/
theorem freezeMap_store_commutes_other_key [BEq κ] [Hashable κ] [LawfulBEq κ]
    (rt : RHTable κ ν) (k q : κ) (v : ν) (hExt : rt.invExt)
    (hNe : ¬(k == q) = true) :
    (freezeMap (rt.insert k v)).get? q = (freezeMap rt).get? q := by
  rw [← freezeMap_get?_eq (rt.insert k v) q (rt.insert_preserves_invExt k v hExt),
      RHTable.get_after_insert_ne rt k q v hNe hExt,
      freezeMap_get?_eq rt q hExt]

/-- Store commutativity (combined): for an existing key `k`, both the builder
path (insert then freeze) and the frozen path (freeze then set) agree on all
lookups. At key `k` both return `some v`; at other keys both return the
original frozen value. -/
theorem freezeMap_store_commutes_all [BEq κ] [Hashable κ] [LawfulBEq κ]
    (rt : RHTable κ ν) (k q : κ) (v : ν) (hExt : rt.invExt)
    (hExists : rt.get? k ≠ none) :
    (freezeMap (rt.insert k v)).get? q =
    if (q == k) = true then some v else (freezeMap rt).get? q := by
  by_cases hQK : (q == k) = true
  · have hQeq : q = k := eq_of_beq hQK
    subst hQeq
    simp
    exact freezeMap_store_commutes_at_key rt q v hExt hExists
  · simp [hQK]
    exact freezeMap_store_commutes_other_key rt k q v hExt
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
    (_hExists : ist.state.objects.get? tid.toObjId ≠ none) :
    (freezeMapWith ist.state.objects freezeObject |>.get? tid.toObjId) ≠ none →
    (freezeMapWith (ist.state.objects.insert tid.toObjId (KernelObject.tcb tcb))
      freezeObject).get? tid.toObjId =
    some (FrozenKernelObject.tcb tcb) := by
  intro _
  rw [← freezeMapWith_get?_eq
    (ist.state.objects.insert tid.toObjId (KernelObject.tcb tcb))
    freezeObject tid.toObjId
    (ist.state.objects.insert_preserves_invExt tid.toObjId _ ist.hAllTables.objects.1)]
  rw [RHTable.get_after_insert_eq ist.state.objects tid.toObjId _ ist.hAllTables.objects.1]
  simp [freezeObject]

/-- Thread store preserves non-object fields: modifying the objects table
(via `RHTable.insert`) does not affect the frozen interrupt line states, because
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
theorem freezeMap_sequential_stores_commute [BEq κ] [Hashable κ] [LawfulBEq κ]
    (rt : RHTable κ ν) (k₁ k₂ : κ) (v₁ v₂ : ν) (q : κ)
    (hExt : rt.invExt)
    (hExists₁ : rt.get? k₁ ≠ none)
    (hExists₂ : (rt.insert k₁ v₁).get? k₂ ≠ none) :
    (freezeMap ((rt.insert k₁ v₁).insert k₂ v₂)).get? q =
    if (q == k₂) = true then some v₂
    else if (q == k₁) = true then some v₁
    else (freezeMap rt).get? q := by
  have hExt₁ := rt.insert_preserves_invExt k₁ v₁ hExt
  rw [freezeMap_store_commutes_all (rt.insert k₁ v₁) k₂ q v₂ hExt₁ hExists₂]
  split
  · -- q == k₂: both sides are some v₂
    rfl
  · -- q ≠ k₂: reduce to single-insert commutativity
    rw [freezeMap_store_commutes_all rt k₁ q v₁ hExt hExists₁]

/-- General composition: any single builder-phase insert at an existing key
commutes with freeze, and the `invExt` invariant is preserved. This enables
inductive reasoning about arbitrary-length sequences of value updates:
each step preserves `invExt` and commutes individually, so the composition
commutes by transitivity via `freezeMap_store_commutes_all`.

This theorem packages the key invariant threading: after an insert at an
existing key, the resulting table still has `invExt`, enabling the next
insert-then-freeze step. -/
theorem freezeMap_insert_step [BEq κ] [Hashable κ] [LawfulBEq κ]
    (rt : RHTable κ ν) (k : κ) (v : ν) (hExt : rt.invExt)
    (hExists : rt.get? k ≠ none) :
    (rt.insert k v).invExt ∧
    ∀ q, (freezeMap (rt.insert k v)).get? q =
      if (q == k) = true then some v else (freezeMap rt).get? q :=
  ⟨rt.insert_preserves_invExt k v hExt,
   fun q => freezeMap_store_commutes_all rt k q v hExt hExists⟩

end SeLe4n.Model
