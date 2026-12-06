-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.Operations.RetypeWrappers
import SeLe4n.Kernel.Architecture.PageTeardown
import SeLe4n.Kernel.Architecture.PageTableInstall

/-!
# Erasing a carved object from the store

The store's one erase of a carved memory object — a frame, an untyped, an
address-space root or a page table (`retireCarvedObject`) — with its index row,
its index-set entry, its object-type metadata and, for a root, its ASID-table
entry and the ASID's invalidation.  The final-delete retire runs it on the
object whose last capability a delete or revoke destroyed
(`retireRecordedObject`, `Capability/FinalRetire.lean`), as seL4's `finaliseCap`
frees an object with its last capability; it is the identity on any other kind.

The compiled form erases one table at a time, each write out of line over the
state it is handed (`retireCarvedObject_eq_impl`), so every table is written in
place.  `retireCarvedObject_frame` is what the retire's proofs read: every key
holds what it held, or a carved object that is now absent.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================

/-- **Is the object at `oid` one a carve makes** — a frame, an untyped, since
slice 4b a VSpace root, since `v0.36.12` a page table, and since WS-SX SX53.2
part 8 an ASID pool (MakePool's carve)? -/
def carvedAt (st : SystemState) (oid : SeLe4n.ObjId) : Prop :=
  (∃ f, st.objects[oid]? = some (KernelObject.frame f)) ∨
    (∃ u, st.objects[oid]? = some (KernelObject.untyped u)) ∨
    (∃ r, st.objects[oid]? = some (KernelObject.vspaceRoot r)) ∨
    (∃ p, st.objects[oid]? = some (KernelObject.pageTable p)) ∨
    (∃ p, st.objects[oid]? = some (KernelObject.asidPool p))

/-- WS-SX SX53.2 part 7: **the ASID a root's delete releases**, seL4's
`deleteASID` check: the root's ASID when its entry still names the root
(`asidHolds`), and `ASID.invalid`, which names no entry and owes no
invalidation, otherwise.  A root whose pool was deleted keeps its ASID while
the entry is gone or names another root (the pool's slot made again and the
ASID assigned again), so its delete leaves that binding as it is and posts no
invalidation for it. -/
@[inline] def releasedAsid (st : SystemState) (id : SeLe4n.ObjId) (root : VSpaceRoot) :
    SeLe4n.ASID :=
  if st.asidHolds root.asid id then root.asid else SeLe4n.ASID.invalid

theorem releasedAsid_of_holds {st : SystemState} {id : SeLe4n.ObjId} {root : VSpaceRoot}
    (h : st.asidHolds root.asid id = true) : releasedAsid st id root = root.asid := by
  simp [releasedAsid, h]

/-- The released ASID is the root's own or `ASID.invalid`. -/
theorem releasedAsid_cases (st : SystemState) (id : SeLe4n.ObjId) (root : VSpaceRoot) :
    releasedAsid st id root = root.asid ∨ releasedAsid st id root = SeLe4n.ASID.invalid := by
  unfold releasedAsid; split <;> simp

/-- A released ASID other than `ASID.invalid` is bound to the root. -/
theorem asidLookup_of_releasedAsid {st : SystemState} {id : SeLe4n.ObjId} {root : VSpaceRoot}
    (h : releasedAsid st id root ≠ SeLe4n.ASID.invalid) :
    st.asidLookup (releasedAsid st id root) = some id := by
  unfold releasedAsid at h ⊢
  by_cases hH : st.asidHolds root.asid id = true
  · rw [if_pos hH]; exact SystemState.asidLookup_of_asidHolds hH
  · rw [if_neg hH] at h; exact absurd rfl h

/-- **A root bound by its own ASID releases it.** -/
theorem releasedAsid_of_lookup {st : SystemState} {id : SeLe4n.ObjId} {root : VSpaceRoot}
    (h : st.asidLookup root.asid = some id) : releasedAsid st id root = root.asid :=
  releasedAsid_of_holds (SystemState.asidHolds_of_asidLookup h)

/-- The object at `id` erased, with its ghost bookkeeping — its index row, its
index-set entry and its type — out of line, so the state is handed over and its
table written in place.  WS-UC UC2: the bookkeeping is ghost state, so its
writes compute nothing and the table erase is the whole of the compiled work. -/
@[noinline] def withObjectErased (st : SystemState) (id : SeLe4n.ObjId) : SystemState :=
  { st with
      objects := st.objects.erase id
      objectIndexGhost := st.objectIndexGhost.map (·.filter (· != id))
      objectIndexSetGhost := st.objectIndexSetGhost.map (·.erase id)
      lifecycle := { objectTypesGhost := st.lifecycle.objectTypesGhost.map (·.erase id) }
      idPools := returnObjId st.idPools id }

/-- WS-SX SX53.2 part 10: **the table's slot still names the pool at `id`**,
seL4's `deleteASIDPool` check `armKSASIDTable[base >> asidLowBits] == pool`,
read in place as the slot's word.  A pool its slot no longer names owes the
table nothing. -/
@[inline] def asidPoolHeld (st : SystemState) (id : SeLe4n.ObjId) (p : AsidPool) : Bool :=
  st.asidPools.poolWord p.slot == asidEntryWord id

theorem asidPoolHeld_iff (st : SystemState) (id : SeLe4n.ObjId) (p : AsidPool) :
    asidPoolHeld st id p = true ↔ st.asidPools.poolAt? p.slot = some id := by
  unfold asidPoolHeld AsidPoolTable.poolAt? asidEntryRoot? asidEntryWord
  constructor
  · intro h
    have h' : st.asidPools.poolWord p.slot = id.toNat + 1 := by simpa using h
    rw [h']
    simp [SeLe4n.ObjId.ofNat, SeLe4n.ObjId.toNat]
  · intro h
    split at h
    · cases h
    · rename_i hW
      simp only [Option.some.injEq] at h
      subst h
      simp only [SeLe4n.ObjId.ofNat, SeLe4n.ObjId.toNat, beq_iff_eq]
      omega

/-- **The ASID of entry `i` of the pool made for slot `slot`**:
`slot * asidPoolSize + i`, seL4's `asid_base + offset`. -/
@[inline] def asidPoolEntryAsid (slot i : Nat) : SeLe4n.ASID :=
  SeLe4n.ASID.ofNat (slot * asidPoolSize + i)

/-- **The invalidations a pool's delete records**, one for each entry below `n`
that binds a root, from the highest down (seL4's `deleteASIDPool` loop over the
pool's entries): each recorded after the writes still owed
(`recordPhysicalWrite`), as a root's release records its one.  `ASID.invalid`
(the first entry of slot `0`, which binds nothing) owes none. -/
noncomputable def asidPoolInvalidations (slot : Nat) (e : AsidPoolEntries) :
    Nat → SystemState → SystemState
  | 0, st => st
  | n + 1, st =>
    asidPoolInvalidations slot e n
      (if h : n < asidPoolSize then
        if e[n] = 0 ∨ asidPoolEntryAsid slot n = SeLe4n.ASID.invalid then st
        else st.recordPhysicalWrite
          (SeLe4n.Kernel.Architecture.PhysicalWrite.invalidateAsid (asidPoolEntryAsid slot n))
      else st)

/-- **Slot `k` of the pool table freed**, out of line, so the state is handed
over and the table written in place (`AsidPoolTable.clearSlot`, seL4's
`armKSASIDTable[k] = NULL`). -/
@[noinline] def withAsidPoolCleared (st : SystemState) (k : Nat) : SystemState :=
  { st with asidPools := st.asidPools.clearSlot k }

/-- WS-SX SX53.2 part 10: **what a pool's delete writes before the pool leaves
the store**, seL4's `deleteASIDPool`: while the table's slot still names the
pool (`asidPoolHeld`), an invalidation for every ASID the pool binds
(`asidPoolInvalidations`) and the slot freed (`withAsidPoolCleared`); nothing
otherwise.  No root is written: a root the pool bound keeps its ASID, a stale
root (`releasedAsid`). -/
noncomputable def asidPoolReleased (st : SystemState) (id : SeLe4n.ObjId) (p : AsidPool) :
    SystemState :=
  if asidPoolHeld st id p then
    withAsidPoolCleared (asidPoolInvalidations p.slot p.entries asidPoolSize st) p.slot
  else st

/-- **The invalidations write the ledger alone.** -/
theorem asidPoolInvalidations_eq (slot : Nat) (e : AsidPoolEntries) :
    ∀ (n : Nat) (st : SystemState), ∃ l d, asidPoolInvalidations slot e n st =
      { st with physicalWrites := l, physicalWritesDrained := d }
  | 0, st => ⟨st.physicalWrites, st.physicalWritesDrained, rfl⟩
  | n + 1, st => by
    unfold asidPoolInvalidations
    obtain ⟨l, d, h⟩ := asidPoolInvalidations_eq slot e n
      (if h : n < asidPoolSize then
        if e[n] = 0 ∨ asidPoolEntryAsid slot n = SeLe4n.ASID.invalid then st
        else st.recordPhysicalWrite
          (SeLe4n.Kernel.Architecture.PhysicalWrite.invalidateAsid (asidPoolEntryAsid slot n))
      else st)
    rw [h]
    refine ⟨l, d, ?_⟩
    split
    · split
      · rfl
      · rfl
    · rfl

/-- **A pool's release writes the ledger and the pool table alone**, the table
kept or the pool's slot freed. -/
theorem asidPoolReleased_eq (st : SystemState) (id : SeLe4n.ObjId) (p : AsidPool) :
    ∃ l d, asidPoolReleased st id p =
      { st with physicalWrites := l, physicalWritesDrained := d,
                asidPools := if asidPoolHeld st id p then st.asidPools.clearSlot p.slot
                  else st.asidPools } := by
  unfold asidPoolReleased
  split
  · obtain ⟨l, d, h⟩ := asidPoolInvalidations_eq p.slot p.entries asidPoolSize st
    rw [h]
    exact ⟨l, d, rfl⟩
  · exact ⟨st.physicalWrites, st.physicalWritesDrained, rfl⟩

@[simp] theorem asidPoolReleased_objects (st : SystemState) (id : SeLe4n.ObjId) (p : AsidPool) :
    (asidPoolReleased st id p).objects = st.objects := by
  obtain ⟨l, d, h⟩ := asidPoolReleased_eq st id p; rw [h]

@[simp] theorem asidPoolReleased_scheduler (st : SystemState) (id : SeLe4n.ObjId) (p : AsidPool) :
    (asidPoolReleased st id p).scheduler = st.scheduler := by
  obtain ⟨l, d, h⟩ := asidPoolReleased_eq st id p; rw [h]

/-- **A slot the release leaves naming a pool named it before.** -/
theorem asidPoolReleased_poolAt? {st : SystemState} {id : SeLe4n.ObjId} {p : AsidPool}
    {k : Nat} {o : SeLe4n.ObjId} (h : (asidPoolReleased st id p).asidPools.poolAt? k = some o) :
    st.asidPools.poolAt? k = some o := by
  obtain ⟨l, d, hE⟩ := asidPoolReleased_eq st id p
  rw [hE] at h
  dsimp only at h
  split at h
  · exact AsidPoolTable.poolAt?_of_clearSlot h
  · exact h

/-- **A pool's slot, read out of line** as a word: the value a pool's release
and its rounds take in place of the pool, so the pool itself is not live while
the state is handed over. -/
@[noinline] def asidPoolSlotOf (p : AsidPool) : Nat := p.slot

/-- **Entry `n` of the pool at `id`, read from the state as its word**: `0`
when `id` holds no pool or `n` is past the pool's last entry. -/
@[inline] def asidPoolEntryAt (st : SystemState) (id : SeLe4n.ObjId) (n : Nat) : Nat :=
  match st.asidPoolAt? id with
  | some p => if h : n < asidPoolSize then p.entries[n] else 0
  | none => 0

/-- **`asidPoolInvalidations` as it runs**: each entry read from the state the
step is handed (`asidPoolEntryAt`), so no pool read before the loop stays live
while the ledger is written in place.  `asidPoolInvalidationsAt_eq` is the
equality. -/
def asidPoolInvalidationsAt (slot : Nat) (id : SeLe4n.ObjId) :
    Nat → SystemState → SystemState
  | 0, st => st
  | n + 1, st =>
    asidPoolInvalidationsAt slot id n
      (if asidPoolEntryAt st id n = 0 ∨ asidPoolEntryAsid slot n = SeLe4n.ASID.invalid then st
       else st.recordPhysicalWrite
          (SeLe4n.Kernel.Architecture.PhysicalWrite.invalidateAsid (asidPoolEntryAsid slot n)))

theorem asidPoolInvalidationsAt_eq {slot : Nat} {id : SeLe4n.ObjId} {p : AsidPool} :
    ∀ (n : Nat) (st : SystemState), st.asidPoolAt? id = some p →
      asidPoolInvalidationsAt slot id n st = asidPoolInvalidations slot p.entries n st
  | 0, _, _ => rfl
  | n + 1, st, hP => by
    unfold asidPoolInvalidationsAt asidPoolInvalidations
    by_cases hn : n < asidPoolSize
    · simp only [asidPoolEntryAt, hP, dif_pos hn]
      apply asidPoolInvalidationsAt_eq n
      split
      · exact hP
      · exact hP
    · simp only [asidPoolEntryAt, hP, dif_neg hn, true_or, if_true]
      exact asidPoolInvalidationsAt_eq n st hP

/-- **`asidPoolReleased` as it runs**: the pool's slot passed as a word and its
entries read from the state (`asidPoolInvalidationsAt`), so no pool read
before the release stays live while the state is written in place.
`asidPoolReleased_eq_at` is the equality. -/
def asidPoolReleasedAt (st : SystemState) (id : SeLe4n.ObjId) (slot : Nat) : SystemState :=
  if st.asidPools.poolWord slot == asidEntryWord id then
    withAsidPoolCleared (asidPoolInvalidationsAt slot id asidPoolSize st) slot
  else st

theorem asidPoolReleased_eq_at {st : SystemState} {id : SeLe4n.ObjId} {p : AsidPool}
    (hP : st.asidPoolAt? id = some p) :
    asidPoolReleased st id p = asidPoolReleasedAt st id p.slot := by
  unfold asidPoolReleased asidPoolReleasedAt asidPoolHeld
  rw [asidPoolInvalidationsAt_eq asidPoolSize st hP]

/-- **The release reads no TLB state**: run over a state whose TLB, per-core
views and shootdown state are replaced, it writes what it writes over the
original and keeps the replacement. -/
theorem asidPoolInvalidations_tlb_with (slot : Nat) (e : AsidPoolEntries) :
    ∀ (n : Nat) (st : SystemState) t v sd,
      asidPoolInvalidations slot e n { st with tlb := t, perCoreTlb := v, tlbShootdown := sd } =
        { asidPoolInvalidations slot e n st with tlb := t, perCoreTlb := v, tlbShootdown := sd }
  | 0, _, _, _, _ => rfl
  | n + 1, st, t, v, sd => by
    unfold asidPoolInvalidations
    by_cases hn : n < asidPoolSize
    · simp only [dif_pos hn]
      by_cases he : e[n] = 0 ∨ asidPoolEntryAsid slot n = SeLe4n.ASID.invalid
      · simp only [if_pos he]
        exact asidPoolInvalidations_tlb_with slot e n st t v sd
      · simp only [if_neg he]
        rw [show ({ st with tlb := t, perCoreTlb := v, tlbShootdown := sd } : SystemState).recordPhysicalWrite
            (SeLe4n.Kernel.Architecture.PhysicalWrite.invalidateAsid (asidPoolEntryAsid slot n)) =
          { st.recordPhysicalWrite
            (SeLe4n.Kernel.Architecture.PhysicalWrite.invalidateAsid (asidPoolEntryAsid slot n)) with
              tlb := t, perCoreTlb := v, tlbShootdown := sd } from rfl]
        exact asidPoolInvalidations_tlb_with slot e n _ t v sd
    · simp only [dif_neg hn]
      exact asidPoolInvalidations_tlb_with slot e n st t v sd

theorem asidPoolReleased_tlb_with (st : SystemState) (id : SeLe4n.ObjId) (p : AsidPool)
    (t v sd) :
    asidPoolReleased { st with tlb := t, perCoreTlb := v, tlbShootdown := sd } id p =
      { asidPoolReleased st id p with tlb := t, perCoreTlb := v, tlbShootdown := sd } := by
  unfold asidPoolReleased
  rw [show asidPoolHeld { st with tlb := t, perCoreTlb := v, tlbShootdown := sd } id p =
    asidPoolHeld st id p from rfl]
  split
  · rw [asidPoolInvalidations_tlb_with]
    generalize asidPoolInvalidations p.slot p.entries asidPoolSize st = X
    rfl
  · rfl

/-- **Erase a carved object — a frame, an untyped, a VSpace root or a page table
— from the object store**, with its index row, its index-set entry and its
object-type metadata.  A no-op at a key holding anything else, so no other kind
of object can be erased through it.  The final-delete retire runs it once the
object's last capability is gone and its finalisation has unmapped and detached
what it held (`retireRecordedObject`): a frame or an untyped is then named only
by its recorder's child list, which the retire updates; a VSpace root is named
besides by its ASID's entry in its pool, which is cleared here with its
invalidation recorded (seL4's `deleteASID`), so the root's ASID is free for the
next assign; a page table by the
root it was installed in, from which the finalisation detached it; and (WS-SX
SX53.2 part 10) an ASID pool by its table slot, which is freed here with an
invalidation recorded for every ASID the pool binds (`asidPoolReleased`, seL4's
`deleteASIDPool`). -/
noncomputable def retireCarvedObject (st : SystemState) (id : SeLe4n.ObjId) : SystemState :=
  match st.asidPoolAt? id with
  | some p => withObjectErased (asidPoolReleased st id p) id
  | none =>
  if (st.getFrame? id).isSome || (st.getUntyped? id).isSome ||
      (st.getVSpaceRoot? id).isSome || (st.getPageTable? id).isSome then
    { st with
        -- WS-SX SX53.2 part 8: a root's released ASID entry is cleared in its
        -- pool object (`withAsidEntry`, seL4's `deleteASID` writing
        -- `poolPtr->array[asid] = 0`) before the root leaves the store.
        objects :=
          match st.getVSpaceRoot? id with
          | some root => (st.withAsidEntry (releasedAsid st id root) 0).objects.erase id
          | none => st.objects.erase id
        objectIndexGhost := st.objectIndexGhost.map (·.filter (· != id))
        objectIndexSetGhost := st.objectIndexSetGhost.map (·.erase id)
        lifecycle := { objectTypesGhost := st.lifecycle.objectTypesGhost.map (·.erase id) }
        idPools := returnObjId st.idPools id
        -- WS-BP BP7.2: a released ASID's translations are invalidated before
        -- the next carve can hand it to a new address space.  A root that
        -- holds no ASID (carved and never assigned, WS-SX SX53.2 part 4) has
        -- none to release, so none is invalidated: seL4's `deleteASID` runs
        -- only for a mapped root, and the HAL refuses an invalidation of the
        -- kernel's ASID 0.
        physicalWrites :=
          match st.getVSpaceRoot? id with
          | some root =>
            if releasedAsid st id root = SeLe4n.ASID.invalid then st.physicalWrites
            else st.physicalWrites.pushAfter st.physicalWritesDrained
              (SeLe4n.Kernel.Architecture.PhysicalWrite.invalidateAsid (releasedAsid st id root))
          | none => st.physicalWrites
        physicalWritesDrained :=
          match st.getVSpaceRoot? id with
          | some root =>
            if releasedAsid st id root = SeLe4n.ASID.invalid then st.physicalWritesDrained else false
          | none => st.physicalWritesDrained }
  else st

open SeLe4n.Kernel.RobinHood in
/-- WS-UC UC2: **the erase keeps the bookkeeping in agreement**: the key leaves
the object table, the index, the index set and the type table together. -/
theorem withObjectErased_preserves_bookkeepingAgrees (st : SystemState) (id : SeLe4n.ObjId)
    (h : st.bookkeepingAgrees) (hInv : st.objects.invExt)
    (hSz : st.objects.size < st.objects.capacity) (hPres : st.objects[id]? ≠ none) :
    (withObjectErased st id).bookkeepingAgrees := by
  have hObj : ∀ k, (withObjectErased st id).objects[k]? =
      if id = k then none else st.objects[k]? := by
    intro k
    show (st.objects.erase id)[k]? = _
    simp only [RHTable_getElem?_eq_get?]
    split
    · next e => subst e; exact RobinHood.RHTable.get_after_erase_eq _ _ hInv
    · next e => exact RobinHood.RHTable.get_after_erase_ne _ _ _ (fun hb => e (eq_of_beq hb)) hInv hSz
  have hI : (withObjectErased st id).objectIndex = st.objectIndex.filter (· != id) := by
    simp [withObjectErased]
  have hS : (withObjectErased st id).objectIndexSet = st.objectIndexSet.erase id := by
    simp [withObjectErased]
  have hT : (withObjectErased st id).lifecycle.objectTypes = st.lifecycle.objectTypes.erase id := by
    simp [withObjectErased]
  refine ⟨⟨fun k => ?_, ?_, fun k => ?_, fun k => ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hI, hObj k, List.mem_filter, h.index k]
    by_cases e : id = k
    · subst e; simp
    · simp [e, Ne.symm e]
  · rw [hI]; exact h.nodup.filter _
  · rw [hS, hObj k]
    by_cases e : id = k
    · subst e; simp [RHSet.contains_erase_self _ _ h.indexSetInv.1]
    · rw [RHSet.contains_erase_ne_K _ _ _ (fun hb => e (eq_of_beq hb)) h.indexSetInv, h.indexSet k,
        if_neg e]
  · unfold SystemState.lookupObjectTypeMeta
    rw [hT, hObj k]
    simp only [RHTable_getElem?_eq_get?]
    rw [RHTable_getElem?_erase_K _ _ h.typesInv k]
    by_cases e : id = k
    · subst e; simp
    · have hb : (id == k) = false := by simpa using e
      rw [hb, if_neg e]
      have := h.types k
      unfold SystemState.lookupObjectTypeMeta at this
      simpa only [RHTable_getElem?_eq_get?] using this
  · rw [hS]; exact RHSet.erase_preserves_invExtK _ _ h.indexSetInv
  · rw [hT]; exact RobinHood.RHTable.erase_preserves_invExtK _ _ h.typesInv
  · exact ⟨by simpa [withObjectErased] using h.presized.objectsBootSized⟩
  · intro j q hq x hx
    have hP : (withObjectErased st id).idPools = returnObjId st.idPools id := rfl
    rw [hP, returnObjId_getElem?] at hq
    cases hp : st.idPools[j]? with
    | none => rw [hp] at hq; cases hq
    | some p =>
      rw [hp] at hq
      simp only [Option.map_some, Option.some.injEq] at hq
      have hOld : x ∈ p.free.toList ∨ x = id := by
        split at hq
        · subst hq; exact ObjIdPool.mem_push_free hx
        · subst hq; exact Or.inl hx
      rw [hObj x]
      rcases hOld with hOld | rfl
      · split
        · rfl
        · exact h.poolsFresh j p hp x hOld
      · simp
  · exact h.poolsPlaced.of_extent (returnObjId_extent st.idPools id)
  · -- The index loses the erased id, which the return frees at most once more.
    have hMem : id ∈ st.objectIndex := (h.index id).mpr hPres
    have hLen : (st.objectIndex.filter (· != id)).length + 1 ≤ st.objectIndex.length := by
      have := List.length_le_of_nodup_subset (l := id :: st.objectIndex.filter (· != id))
        (m := st.objectIndex)
        (List.nodup_cons.mpr ⟨by simp, h.nodup.filter _⟩)
        (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hMem
          · exact (List.mem_filter.mp ha).1)
      simpa using this
    have hC := h.poolsCounted
    have hR := returnObjId_freeCount_le st.idPools id
    unfold SystemState.idPoolsCounted at hC ⊢
    rw [hI, show (withObjectErased st id).idPools = returnObjId st.idPools id from rfl]
    omega

/-- WS-SX SX53.2 part 8: `asid`'s entry cleared in its pool object, out of
line, so the state is handed over and the pool's array written in place
(`SystemState.withAsidEntry` of `0`). -/
@[noinline] def withAsidCleared (st : SystemState) (asid : SeLe4n.ASID) : SystemState :=
  st.withAsidEntry asid 0

/-- WS-UC UC1: a VSpace root's ASID released — its invalidation recorded after
the writes still owed (`recordPhysicalWrite`, whose compiled form writes the
ledger in place), so the ASID, its entry cleared (`withAsidCleared`), is free
for the next assign only once its translations are invalidated.
`ASID.invalid` (an unassigned root's) names no entry and owes no
invalidation. -/
@[inline] def withAsidReleased (st : SystemState) (asid : SeLe4n.ASID) : SystemState :=
  if asid = SeLe4n.ASID.invalid then st
  else st.recordPhysicalWrite (SeLe4n.Kernel.Architecture.PhysicalWrite.invalidateAsid asid)

/-- **`retireCarvedObject` as compiled**: a frame, an untyped, a page table or a
VSpace root is erased from the object table out of line over the state it is
handed (`withObjectErased`, whose bookkeeping writes are ghost), so the table is
written in place and the state record reused; a
VSpace root's ASID first leaves its pool object (`withAsidCleared`), and its
invalidation is recorded after the erase (`withAsidReleased`); an ASID pool's
release takes its slot as a word and reads its entries from the state
(`asidPoolReleasedAt`), so no pool read before it stays live while the state is
written.  WS-UC UC1: the root took the specification's body before,
whose every field read the one state, so each table it erased was shared and was
copied whole (1810 heap cells per root deleted, at the exerciser's object count).
`retireCarvedObject_eq_impl` is the equality. -/
def retireCarvedObjectImpl (st : SystemState) (id : SeLe4n.ObjId) : SystemState :=
  match st.getObjectType? id with
  | some .frame | some .untyped | some .pageTable =>
    withObjectErased st id
  | some .vspaceRoot =>
    match st.getVSpaceRoot? id with
    | some root =>
      -- the released ASID is read before the erase, so the erase holds no `st`
      let a := releasedAsid st id root
      withAsidReleased (withObjectErased (withAsidCleared st a) id) a
    | none => st
  | some .asidPool =>
    match st.asidPoolAt? id with
    | some p => withObjectErased (asidPoolReleasedAt st id (asidPoolSlotOf p)) id
    | none => st
  | _ => st

/-- **No pool at a key the memory-kind guard admits.** -/
theorem asidPoolAt?_none_of_memoryGuard {st : SystemState} {id : SeLe4n.ObjId}
    (hG : ((st.getFrame? id).isSome || (st.getUntyped? id).isSome ||
      (st.getVSpaceRoot? id).isSome || (st.getPageTable? id).isSome) = true) :
    st.asidPoolAt? id = none := by
  unfold SystemState.asidPoolAt?
  simp only [SystemState.getFrame?, SystemState.getUntyped?, SystemState.getVSpaceRoot?,
    SystemState.getPageTable?] at hG
  cases h : st.objects[id]? with
  | none => rfl
  | some o => rw [h] at hG; cases o <;> simp_all

/-- **The retire of a key that holds no pool** is the memory kinds' erase. -/
theorem retireCarvedObject_of_noPool {st : SystemState} {id : SeLe4n.ObjId}
    (hP : st.asidPoolAt? id = none) :
    retireCarvedObject st id =
      if (st.getFrame? id).isSome || (st.getUntyped? id).isSome ||
          (st.getVSpaceRoot? id).isSome || (st.getPageTable? id).isSome then
        { st with
            objects :=
              match st.getVSpaceRoot? id with
              | some root => (st.withAsidEntry (releasedAsid st id root) 0).objects.erase id
              | none => st.objects.erase id
            objectIndexGhost := st.objectIndexGhost.map (·.filter (· != id))
            objectIndexSetGhost := st.objectIndexSetGhost.map (·.erase id)
            lifecycle := { objectTypesGhost := st.lifecycle.objectTypesGhost.map (·.erase id) }
            idPools := returnObjId st.idPools id
            physicalWrites :=
              match st.getVSpaceRoot? id with
              | some root =>
                if releasedAsid st id root = SeLe4n.ASID.invalid then st.physicalWrites
                else st.physicalWrites.pushAfter st.physicalWritesDrained
                  (SeLe4n.Kernel.Architecture.PhysicalWrite.invalidateAsid (releasedAsid st id root))
              | none => st.physicalWrites
            physicalWritesDrained :=
              match st.getVSpaceRoot? id with
              | some root =>
                if releasedAsid st id root = SeLe4n.ASID.invalid then st.physicalWritesDrained
                else false
              | none => st.physicalWritesDrained }
      else st := by
  unfold retireCarvedObject; rw [hP]

/-- **The retire of a pool** is its release (`asidPoolReleased`), then its
erase. -/
theorem retireCarvedObject_of_pool {st : SystemState} {id : SeLe4n.ObjId} {p : AsidPool}
    (hP : st.asidPoolAt? id = some p) :
    retireCarvedObject st id = withObjectErased (asidPoolReleased st id p) id := by
  unfold retireCarvedObject; rw [hP]

/-- **A pool's retire as a record**: the erase of the pool, the ledger written
and the pool table kept or the pool's slot freed. -/
theorem retireCarvedObject_of_pool_eq {st : SystemState} {id : SeLe4n.ObjId} {p : AsidPool}
    (hP : st.asidPoolAt? id = some p) :
    ∃ l d, retireCarvedObject st id =
      { (withObjectErased st id) with
          physicalWrites := l
          physicalWritesDrained := d
          asidPools := (if asidPoolHeld st id p then st.asidPools.clearSlot p.slot
            else st.asidPools) } := by
  rw [retireCarvedObject_of_pool hP]
  obtain ⟨l, d, h⟩ := asidPoolReleased_eq st id p
  rw [h]
  exact ⟨l, d, rfl⟩

theorem retireCarvedObject_of_nonRoot {st : SystemState} {id : SeLe4n.ObjId}
    (hG : ((st.getFrame? id).isSome || (st.getUntyped? id).isSome ||
      (st.getVSpaceRoot? id).isSome || (st.getPageTable? id).isSome) = true)
    (hR : st.getVSpaceRoot? id = none) :
    retireCarvedObject st id = withObjectErased st id := by
  rw [retireCarvedObject_of_noPool (asidPoolAt?_none_of_memoryGuard hG)]
  unfold withObjectErased
  rw [if_pos hG, hR]

theorem retireCarvedObject_of_root {st : SystemState} {id : SeLe4n.ObjId}
    {r : VSpaceRoot} (hR : st.getVSpaceRoot? id = some r) :
    retireCarvedObject st id = withAsidReleased
      (withObjectErased (withAsidCleared st (releasedAsid st id r)) id) (releasedAsid st id r) := by
  rw [retireCarvedObject_of_noPool (asidPoolAt?_none_of_memoryGuard (by simp [hR]))]
  simp only [hR, Option.isSome_some, Bool.or_true, Bool.true_or, if_true]
  generalize releasedAsid st id r = a
  rw [show withAsidCleared st a = { st with objects := (st.withAsidEntry a 0).objects } from
    SystemState.withAsidEntry_eq_objects st a 0]
  generalize (st.withAsidEntry a 0).objects = X
  cases st
  by_cases hA : a = SeLe4n.ASID.invalid
  · simp only [withAsidReleased, SystemState.recordPhysicalWrite, withObjectErased, hA, if_true]
  · simp only [withAsidReleased, SystemState.recordPhysicalWrite, withObjectErased, hA, if_false]

@[csimp] theorem retireCarvedObject_eq_impl : @retireCarvedObject = @retireCarvedObjectImpl := by
  funext st id
  unfold retireCarvedObjectImpl
  have hGuard : ∀ o, st.objects[id]? = some o →
      ((st.getFrame? id).isSome || (st.getUntyped? id).isSome ||
        (st.getVSpaceRoot? id).isSome || (st.getPageTable? id).isSome) =
      (match o with
       | .frame _ | .untyped _ | .vspaceRoot _ | .pageTable _ => true
       | _ => false) := by
    intro o hO
    simp only [SystemState.getFrame?, SystemState.getUntyped?, SystemState.getPageTable?,
      SystemState.getVSpaceRoot?, hO]
    cases o <;> rfl
  cases hO : st.objects[id]? with
  | none =>
    rw [show st.getObjectType? id = none by simp [SystemState.getObjectType?, hO]]
    rw [retireCarvedObject_of_noPool (by unfold SystemState.asidPoolAt?; rw [hO])]
    rw [if_neg]
    simp [SystemState.getFrame?, SystemState.getUntyped?, SystemState.getPageTable?,
      SystemState.getVSpaceRoot?, hO]
  | some o =>
    have hG := hGuard o hO
    rw [show st.getObjectType? id = some o.objectType by simp [SystemState.getObjectType?, hO]]
    cases o with
    | frame f => exact retireCarvedObject_of_nonRoot hG (by unfold SystemState.getVSpaceRoot?; rw [hO])
    | untyped u => exact retireCarvedObject_of_nonRoot hG (by unfold SystemState.getVSpaceRoot?; rw [hO])
    | pageTable p => exact retireCarvedObject_of_nonRoot hG (by unfold SystemState.getVSpaceRoot?; rw [hO])
    | vspaceRoot r =>
      have hR : st.getVSpaceRoot? id = some r := by unfold SystemState.getVSpaceRoot?; rw [hO]
      simp only [hR]
      exact retireCarvedObject_of_root hR
    | asidPool q =>
      have hP : st.asidPoolAt? id = some q := by unfold SystemState.asidPoolAt?; rw [hO]
      simp only [hP]
      rw [retireCarvedObject_of_pool hP, asidPoolReleased_eq_at hP]
      rfl
    | _ =>
      rw [retireCarvedObject_of_noPool (by unfold SystemState.asidPoolAt?; rw [hO])]
      rw [if_neg (by rw [hG]; simp)]
      rfl

/-- The retire's guard, read back: the memory kinds' guard or a pool fires
exactly at a carved object. -/
theorem retireCarvedObject_guard_iff (st : SystemState) (id : SeLe4n.ObjId) :
    (((st.getFrame? id).isSome || (st.getUntyped? id).isSome ||
      (st.getVSpaceRoot? id).isSome || (st.getPageTable? id).isSome) = true ∨
      (st.asidPoolAt? id).isSome = true) ↔ carvedAt st id := by
  constructor
  · rintro (h | hQ)
    · rcases Bool.or_eq_true_iff.mp h with h'' | hP
      · rcases Bool.or_eq_true_iff.mp h'' with h' | hR
        · rcases Bool.or_eq_true_iff.mp h' with hF | hU
          · cases hG : st.getFrame? id with
            | none => rw [hG] at hF; cases hF
            | some f => exact Or.inl ⟨f, (SystemState.getFrame?_eq_some_iff st id f).mp hG⟩
          · cases hG : st.getUntyped? id with
            | none => rw [hG] at hU; cases hU
            | some u =>
              exact Or.inr (Or.inl ⟨u, (SystemState.getUntyped?_eq_some_iff st id u).mp hG⟩)
        · cases hG : st.getVSpaceRoot? id with
          | none => rw [hG] at hR; cases hR
          | some r =>
            exact Or.inr (Or.inr (Or.inl
              ⟨r, (SystemState.getVSpaceRoot?_eq_some_iff st id r).mp hG⟩))
      · cases hG : st.getPageTable? id with
        | none => rw [hG] at hP; cases hP
        | some p =>
          exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨p, (SystemState.getPageTable?_eq_some_iff st id p).mp hG⟩)))
    · unfold SystemState.asidPoolAt? at hQ
      cases hO : st.objects[id]? with
      | none => rw [hO] at hQ; cases hQ
      | some o =>
        rw [hO] at hQ
        cases o <;> first | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hO⟩))) | (simp at hQ)
  · rintro (⟨f, hf⟩ | ⟨u, hu⟩ | ⟨r, hr⟩ | ⟨p, hp⟩ | ⟨q, hq⟩)
    · left; simp [(SystemState.getFrame?_eq_some_iff st id f).mpr hf]
    · left; simp [(SystemState.getUntyped?_eq_some_iff st id u).mpr hu]
    · left; simp [(SystemState.getVSpaceRoot?_eq_some_iff st id r).mpr hr]
    · left; simp [(SystemState.getPageTable?_eq_some_iff st id p).mpr hp]
    · right; unfold SystemState.asidPoolAt?; rw [hq]; rfl

/-- WS-SX SX53.2 part 8: **the pool write a root's retire makes**: `id` held a
root its ASID's entry binds, `oid` is the pool the table names for that ASID's
slot, and the pool at `oid` after the write binds within the pool before it
(the root's entry cleared, seL4's `deleteASID`). -/
abbrev releasedPoolWrite (st st' : SystemState) (id oid : SeLe4n.ObjId) : Prop :=
  ∃ root p p', st.objects[id]? = some (KernelObject.vspaceRoot root) ∧
    st.asidLookup root.asid = some id ∧ st.asidPools.poolAt? root.asid.poolSlot = some oid ∧
    st.objects[oid]? = some (KernelObject.asidPool p) ∧
    st'.objects[oid]? = some (KernelObject.asidPool p') ∧ p'.bindsWithin p

theorem releasedPoolWrite.of_eq {st s s' : SystemState} {id oid : SeLe4n.ObjId}
    (h : releasedPoolWrite st s id oid) (hE : s'.objects[oid]? = s.objects[oid]?) :
    releasedPoolWrite st s' id oid := by
  obtain ⟨root, p, p', h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨root, p, p', h1, h2, h3, h4, hE.trans h5, h6⟩

/-- **A pool write read from an earlier state**: a step before it that kept the
table, every root and every pool leaves the write one of that earlier state. -/
theorem releasedPoolWrite.of_pre {st0 st st' : SystemState} {id oid : SeLe4n.ObjId}
    (h : releasedPoolWrite st0 st' id oid) (hT : st0.asidPools = st.asidPools)
    (hR : ∀ r, st0.objects[id]? = some (KernelObject.vspaceRoot r) →
      st.objects[id]? = some (KernelObject.vspaceRoot r))
    (hP : ∀ k p, st0.asidPoolAt? k = some p → st.asidPoolAt? k = some p) :
    releasedPoolWrite st st' id oid := by
  obtain ⟨root, p, p', h1, h2, h3, h4, h5, h6⟩ := h
  have hB : SystemState.poolsBindWithin st st0 := fun k q hq =>
    ⟨q, hP k q hq, AsidPool.bindsWithin.refl _⟩
  have h4' : st.objects[oid]? = some (KernelObject.asidPool p) := by
    have := hP oid p (by unfold SystemState.asidPoolAt?; rw [h4])
    unfold SystemState.asidPoolAt? at this
    revert this
    cases st.objects[oid]? with
    | none => intro h; cases h
    | some o => cases o <;> first | (intro h; cases h; rfl) | (intro h; cases h)
  exact ⟨root, p, p', hR root h1, SystemState.asidLookup_of_poolsBindWithin hT hB h2,
    hT ▸ h3, h4', h5, h6⟩

/-- **The clear of a root's released entry is its retire's pool write**, or
leaves the key as it was. -/
theorem releasedEntryClear_objects {st : SystemState} {id : SeLe4n.ObjId} {root : VSpaceRoot}
    (hR : st.getVSpaceRoot? id = some root) (k : SeLe4n.ObjId) :
    (st.withAsidEntry (releasedAsid st id root) 0).objects[k]? = st.objects[k]? ∨
      releasedPoolWrite st (st.withAsidEntry (releasedAsid st id root) 0) id k := by
  rcases SystemState.withAsidEntry_zero_objects st (releasedAsid st id root) k with
    e | ⟨hV, hT, p, p', h1, h2, hB⟩
  · exact .inl e
  · right
    have hL := asidLookup_of_releasedAsid hV
    have hA : releasedAsid st id root = root.asid := by
      rcases releasedAsid_cases st id root with e | e
      · exact e
      · exact absurd e hV
    rw [hA] at hL hT
    exact ⟨root, p, p', (SystemState.getVSpaceRoot?_eq_some_iff st id root).mp hR, hL, hT, h1,
      h2, hB⟩

/-- **Retiring one carved object**: the key erased held a carved object; a
pool may have its entry for the root's ASID cleared (WS-SX SX53.2 part 8,
`withAsidEntry`), and stays a pool that binds within itself; every other key
is unchanged.  Stated with
the headroom an erase needs (`size < capacity`), which the final-delete retire
reads before it erases and which an erase preserves. -/
theorem retireCarvedObject_frame (st : SystemState) (id : SeLe4n.ObjId)
    (hObjInv : st.objects.invExt) (hSize : st.objects.size < st.objects.capacity) :
    (retireCarvedObject st id).objects.invExt ∧
    (retireCarvedObject st id).objects.size < (retireCarvedObject st id).objects.capacity ∧
    (retireCarvedObject st id).scheduler = st.scheduler ∧
    (∀ oid : SeLe4n.ObjId, (retireCarvedObject st id).objects[oid]? = st.objects[oid]? ∨
      (carvedAt st oid ∧ (retireCarvedObject st id).objects[oid]? = none) ∨
      releasedPoolWrite st (retireCarvedObject st id) id oid) ∧
    (st.objects[id]? = none ∨ carvedAt st id → (retireCarvedObject st id).objects[id]? = none) := by
  cases hP : st.asidPoolAt? id with
  | some q =>
    rw [retireCarvedObject_of_pool hP]
    have hAt : carvedAt st id :=
      (retireCarvedObject_guard_iff st id).mp (.inr (by rw [hP]; rfl))
    have hE : (withObjectErased (asidPoolReleased st id q) id).objects = st.objects.erase id := by
      simp [withObjectErased]
    have hS : (withObjectErased (asidPoolReleased st id q) id).scheduler = st.scheduler := by
      simp [withObjectErased]
    have hSelf : (st.objects.erase id)[id]? = none :=
      SeLe4n.Kernel.RobinHood.RHTable.get_after_erase_eq st.objects id hObjInv
    rw [hE, hS]
    refine ⟨SeLe4n.Kernel.RobinHood.RHTable.erase_preserves_invExt st.objects id hObjInv hSize,
      SeLe4n.Kernel.RobinHood.RHTable.erase_size_lt_capacity st.objects id hSize, rfl,
      fun oid => ?_, fun _ => hSelf⟩
    by_cases hK : oid = id
    · subst hK; exact Or.inr (Or.inl ⟨hAt, hSelf⟩)
    · have hNe : ¬(id == oid) = true := by
        intro h; exact hK (eq_of_beq h).symm
      exact Or.inl
        (SeLe4n.Kernel.RobinHood.RHTable.get_after_erase_ne st.objects id oid hNe hObjInv hSize)
  | none =>
  rw [retireCarvedObject_of_noPool hP]
  by_cases hC : ((st.getFrame? id).isSome || (st.getUntyped? id).isSome ||
      (st.getVSpaceRoot? id).isSome || (st.getPageTable? id).isSome) = true
  · rw [if_pos hC]
    have hAt := (retireCarvedObject_guard_iff st id).mp (.inl hC)
    -- the table erased: `st`'s, or the pool entry's write over it
    obtain ⟨W, hW, hWI, hWSize, hWK⟩ : ∃ W : SystemState, (match st.getVSpaceRoot? id with
        | some root => (st.withAsidEntry (releasedAsid st id root) 0).objects.erase id
        | none => st.objects.erase id) = W.objects.erase id ∧ W.objects.invExt ∧
        W.objects.size < W.objects.capacity ∧
        ∀ k, W.objects[k]? = st.objects[k]? ∨ releasedPoolWrite st W id k := by
      cases hR : st.getVSpaceRoot? id with
      | none => exact ⟨st, rfl, hObjInv, hSize, fun _ => .inl rfl⟩
      | some root =>
        refine ⟨st.withAsidEntry (releasedAsid st id root) 0, rfl,
          SystemState.withAsidEntry_objects_invExt _ _ hObjInv, ?_,
          releasedEntryClear_objects hR⟩
        rw [SystemState.withAsidEntry_objects_size, SystemState.withAsidEntry_objects_capacity]
        exact hSize
    have hSelf : (W.objects.erase id)[id]? = none :=
      SeLe4n.Kernel.RobinHood.RHTable.get_after_erase_eq W.objects id hWI
    simp only [hW]
    refine ⟨SeLe4n.Kernel.RobinHood.RHTable.erase_preserves_invExt W.objects id hWI hWSize,
      SeLe4n.Kernel.RobinHood.RHTable.erase_size_lt_capacity W.objects id hWSize,
      by first | rfl | trivial, fun oid => ?_, fun _ => hSelf⟩
    by_cases hK : oid = id
    · subst hK; exact Or.inr (Or.inl ⟨hAt, hSelf⟩)
    · have hNe : ¬(id == oid) = true := by
        intro h; exact hK (eq_of_beq h).symm
      have hE : (W.objects.erase id)[oid]? = W.objects[oid]? :=
        SeLe4n.Kernel.RobinHood.RHTable.get_after_erase_ne W.objects id oid hNe hWI hWSize
      rcases hWK oid with e | hp
      · exact Or.inl (hE.trans e)
      · exact Or.inr (Or.inr (hp.of_eq hE))
  · rw [if_neg hC]
    refine ⟨hObjInv, hSize, rfl, fun _ => Or.inl rfl, ?_⟩
    rintro (h | hAt)
    · exact h
    · rcases (retireCarvedObject_guard_iff st id).mpr hAt with h | h
      · exact absurd h hC
      · rw [hP] at h; cases h

/-- The retire's table: the specification's objects, written from the state
the pool entry's clear leaves (`st` itself but at a root). -/
private theorem retireCarvedObject_objects_cases (st : SystemState) (id : SeLe4n.ObjId)
    (hC : ((st.getFrame? id).isSome || (st.getUntyped? id).isSome ||
      (st.getVSpaceRoot? id).isSome || (st.getPageTable? id).isSome) = true) :
    (retireCarvedObject st id).objects =
      (match st.getVSpaceRoot? id with
       | some root => st.withAsidEntry (releasedAsid st id root) 0
       | none => st).objects.erase id := by
  rw [retireCarvedObject_of_noPool (asidPoolAt?_none_of_memoryGuard hC), if_pos hC]
  cases st.getVSpaceRoot? id <;> rfl

/-- **The retire of a key holding no pool leaves the pool table.** -/
theorem retireCarvedObject_asidPools_of_noPool {st : SystemState} {id : SeLe4n.ObjId}
    (hP : st.asidPoolAt? id = none) : (retireCarvedObject st id).asidPools = st.asidPools := by
  rw [retireCarvedObject_of_noPool hP]; split <;> rfl

/-- WS-SX SX53.2 part 10: **the retire's table slots only lose their pools**: a
pool's retire frees its slot, and no retire names a pool. -/
theorem retireCarvedObject_poolTableSub (st : SystemState) (id : SeLe4n.ObjId) :
    SystemState.poolTableSub st (retireCarvedObject st id) := by
  intro k o h
  cases hP : st.asidPoolAt? id with
  | some q =>
    rw [retireCarvedObject_of_pool hP] at h
    exact asidPoolReleased_poolAt? (by simpa [withObjectErased] using h)
  | none => rwa [retireCarvedObject_asidPools_of_noPool hP] at h

/-- WS-SX SX53.2 part 10: **the one slot a retire frees named the object it
retires**: every other slot reads as it did. -/
theorem retireCarvedObject_poolAt?_cases (st : SystemState) (id : SeLe4n.ObjId) (k : Nat) :
    (retireCarvedObject st id).asidPools.poolAt? k = st.asidPools.poolAt? k ∨
      ((retireCarvedObject st id).asidPools.poolAt? k = none ∧ st.asidPools.poolAt? k = some id) := by
  cases hP : st.asidPoolAt? id with
  | some q =>
    have hTab : (retireCarvedObject st id).asidPools = (asidPoolReleased st id q).asidPools := by
      rw [retireCarvedObject_of_pool hP]; rfl
    rw [hTab]
    obtain ⟨l, d, hE⟩ := asidPoolReleased_eq st id q
    rw [hE]
    dsimp only
    split
    · rename_i hH
      rw [AsidPoolTable.poolAt?_clearSlot]
      split
      · rename_i hk
        subst hk
        exact .inr ⟨rfl, (asidPoolHeld_iff st id q).mp hH⟩
      · exact .inl rfl
    · exact .inl rfl
  | none => exact .inl (by rw [retireCarvedObject_asidPools_of_noPool hP])

/-- **The retire of `id` leaves every other key**, but a pool whose entry for
the erased root's ASID it clears, which binds within itself. -/
theorem retireCarvedObject_objects_ne (st : SystemState) (id oid : SeLe4n.ObjId) (hK : oid ≠ id)
    (hInv : st.objects.invExt) (hSz : st.objects.size < st.objects.capacity) :
    (retireCarvedObject st id).objects[oid]? = st.objects[oid]? ∨
      releasedPoolWrite st (retireCarvedObject st id) id oid := by
  have hNe : ¬(id == oid) = true := fun h => hK (eq_of_beq h).symm
  cases hP : st.asidPoolAt? id with
  | some q =>
    left
    rw [retireCarvedObject_of_pool hP]
    simp only [withObjectErased, asidPoolReleased_objects]
    exact SeLe4n.Kernel.RobinHood.RHTable.get_after_erase_ne st.objects id oid hNe hInv hSz
  | none =>
  by_cases hC : ((st.getFrame? id).isSome || (st.getUntyped? id).isSome ||
      (st.getVSpaceRoot? id).isSome || (st.getPageTable? id).isSome) = true
  · rw [retireCarvedObject_objects_cases st id hC]
    cases hR : st.getVSpaceRoot? id with
    | none =>
      left; exact SeLe4n.Kernel.RobinHood.RHTable.get_after_erase_ne st.objects id oid hNe hInv hSz
    | some root =>
      dsimp only
      have hE : ((st.withAsidEntry (releasedAsid st id root) 0).objects.erase id)[oid]? =
          (st.withAsidEntry (releasedAsid st id root) 0).objects[oid]? :=
        SeLe4n.Kernel.RobinHood.RHTable.get_after_erase_ne _ id oid hNe
          (SystemState.withAsidEntry_objects_invExt _ _ hInv)
          (by rw [SystemState.withAsidEntry_objects_size,
            SystemState.withAsidEntry_objects_capacity]; exact hSz)
      rcases releasedEntryClear_objects hR oid with e | hp
      · exact .inl (hE.trans e)
      · exact .inr (hp.of_eq (by rw [retireCarvedObject_objects_cases st id hC, hR]; exact hE))
  · left; rw [retireCarvedObject_of_noPool hP, if_neg hC]

/-- **The retire keeps every root but the one it erases.** -/
theorem retireCarvedObject_getVSpaceRoot?_ne (st : SystemState) (id oid : SeLe4n.ObjId)
    (hK : oid ≠ id) (hInv : st.objects.invExt) (hSz : st.objects.size < st.objects.capacity) :
    (retireCarvedObject st id).getVSpaceRoot? oid = st.getVSpaceRoot? oid := by
  unfold SystemState.getVSpaceRoot?
  rcases retireCarvedObject_objects_ne st id oid hK hInv hSz with e | ⟨_, p, p', -, -, -, h1, h2, -⟩
  · rw [e]
  · rw [h1, h2]

/-- **The retire's pools are the entry clear's**: the pool objects the retire
of a key holding no pool leaves are those the clear of the erased root's
released entry leaves (none cleared but at a root), the erased object being no
pool. -/
theorem retireCarvedObject_asidPoolAt? (st : SystemState) (id : SeLe4n.ObjId)
    (hP : st.asidPoolAt? id = none)
    (hInv : st.objects.invExt) (hSz : st.objects.size < st.objects.capacity) (o : SeLe4n.ObjId) :
    (retireCarvedObject st id).asidPoolAt? o =
      (match st.getVSpaceRoot? id with
       | some root => st.withAsidEntry (releasedAsid st id root) 0
       | none => st).asidPoolAt? o := by
  by_cases hC : ((st.getFrame? id).isSome || (st.getUntyped? id).isSome ||
      (st.getVSpaceRoot? id).isSome || (st.getPageTable? id).isSome) = true
  · have hAt := (retireCarvedObject_guard_iff st id).mp (.inl hC)
    unfold SystemState.asidPoolAt?
    rw [retireCarvedObject_objects_cases st id hC]
    generalize hW : (match st.getVSpaceRoot? id with
       | some root => st.withAsidEntry (releasedAsid st id root) 0
       | none => st) = W
    have hWI : W.objects.invExt := by
      rw [← hW]; split
      · exact SystemState.withAsidEntry_objects_invExt _ _ hInv
      · exact hInv
    have hWSize : W.objects.size < W.objects.capacity := by
      rw [← hW]; split
      · rw [SystemState.withAsidEntry_objects_size, SystemState.withAsidEntry_objects_capacity]
        exact hSz
      · exact hSz
    -- the erased key holds no pool in `W`: it held a carved object, which the
    -- clear keeps
    have hWid : ∀ p, W.objects[id]? ≠ some (KernelObject.asidPool p) := by
      intro p hp
      rw [← hW] at hp
      split at hp
      · rcases SystemState.withAsidEntry_objects st _ 0 id with e | ⟨⟨q, hq⟩, -⟩
        · rw [e] at hp
          rcases hAt with ⟨f, hf⟩ | ⟨u, hu⟩ | ⟨r, hr⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ <;> simp_all [SystemState.asidPoolAt?]
        · rcases hAt with ⟨f, hf⟩ | ⟨u, hu⟩ | ⟨r, hr⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ <;> simp_all [SystemState.asidPoolAt?]
      · rcases hAt with ⟨f, hf⟩ | ⟨u, hu⟩ | ⟨r, hr⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ <;> simp_all [SystemState.asidPoolAt?]
    by_cases e : o = id
    · subst e
      rw [show (W.objects.erase o)[o]? = none from
        SeLe4n.Kernel.RobinHood.RHTable.get_after_erase_eq W.objects o hWI]
      cases hO : W.objects[o]? with
      | none => rfl
      | some v => cases v <;> first | rfl | exact absurd hO (hWid _)
    · have hNe : ¬(id == o) = true := fun h => e (eq_of_beq h).symm
      have hE : (W.objects.erase id)[o]? = W.objects[o]? :=
        SeLe4n.Kernel.RobinHood.RHTable.get_after_erase_ne W.objects id o hNe hWI hWSize
      rw [hE]
  · have hR : st.getVSpaceRoot? id = none := by
      cases h : st.getVSpaceRoot? id with
      | none => rfl
      | some _ => rw [h] at hC; simp at hC
    rw [hR]
    rw [retireCarvedObject_of_noPool hP, if_neg hC]

/-- **The retire's ASID bindings at a key holding no pool are the entry
clear's.** -/
theorem retireCarvedObject_asidLookup (st : SystemState) (id : SeLe4n.ObjId)
    (hP : st.asidPoolAt? id = none)
    (hInv : st.objects.invExt) (hSz : st.objects.size < st.objects.capacity) :
    (retireCarvedObject st id).asidLookup =
      (match st.getVSpaceRoot? id with
       | some root => st.withAsidEntry (releasedAsid st id root) 0
       | none => st).asidLookup := by
  apply SystemState.asidLookup_congr
  apply SystemState.asidPoolView_congr
  · rw [retireCarvedObject_asidPools_of_noPool hP]; split <;> simp
  · exact retireCarvedObject_asidPoolAt? st id hP hInv hSz

/-- **The retire binds within every pool**: it clears at most one entry, or
erases one pool. -/
theorem retireCarvedObject_poolsBindWithin (st : SystemState) (id : SeLe4n.ObjId)
    (hInv : st.objects.invExt) (hSz : st.objects.size < st.objects.capacity) :
    SystemState.poolsBindWithin st (retireCarvedObject st id) := by
  intro o p' h
  cases hP : st.asidPoolAt? id with
  | some q =>
    rw [retireCarvedObject_of_pool hP] at h
    unfold SystemState.asidPoolAt? at h ⊢
    simp only [withObjectErased, asidPoolReleased_objects] at h
    by_cases e : o = id
    · subst e
      have hn : (st.objects.erase o)[o]? = none :=
        SeLe4n.Kernel.RobinHood.RHTable.get_after_erase_eq st.objects o hInv
      rw [hn] at h
      cases h
    · have hNe : ¬(id == o) = true := fun h => e (eq_of_beq h).symm
      have hn : (st.objects.erase id)[o]? = st.objects[o]? :=
        SeLe4n.Kernel.RobinHood.RHTable.get_after_erase_ne st.objects id o hNe hInv hSz
      rw [hn] at h
      exact ⟨p', h, AsidPool.bindsWithin.refl _⟩
  | none =>
    rw [retireCarvedObject_asidPoolAt? st id hP hInv hSz] at h
    split at h
    · exact SystemState.withAsidEntry_zero_poolsBindWithin st _ o p' h
    · exact ⟨p', h, AsidPool.bindsWithin.refl _⟩

/-- WS-SX SX53.2 part 10: **the retire binds no ASID**: its slots only lose
their pools and its pools bind within the pools before. -/
theorem retireCarvedObject_asidLookup_sub (st : SystemState) (id : SeLe4n.ObjId)
    (hInv : st.objects.invExt) (hSz : st.objects.size < st.objects.capacity)
    {a : SeLe4n.ASID} {r : SeLe4n.ObjId} (h : (retireCarvedObject st id).asidLookup a = some r) :
    st.asidLookup a = some r :=
  SystemState.asidLookup_of_poolTableSub (retireCarvedObject_poolTableSub st id)
    (retireCarvedObject_poolsBindWithin st id hInv hSz) h

/-- WS-SX SX53.2 part 10: **an ASID a pool's retire unbinds is one the pool
bound while its slot named it**: any other ASID keeps its root, as its slot
still names the pool object it named and that object is not the pool erased. -/
theorem retireCarvedObject_asidLookup_of_pool {st : SystemState} {id : SeLe4n.ObjId}
    {p : AsidPool} (hP : st.asidPoolAt? id = some p)
    (hInv : st.objects.invExt) (hSz : st.objects.size < st.objects.capacity)
    {b : SeLe4n.ASID} {r : SeLe4n.ObjId} (h : st.asidLookup b = some r) :
    (retireCarvedObject st id).asidLookup b = some r ∨
      (asidPoolHeld st id p = true ∧ p.entries[b.entryIndex]'b.entryIndex_lt ≠ 0 ∧
        b = asidPoolEntryAsid p.slot b.entryIndex) := by
  unfold SystemState.asidLookup at h ⊢
  by_cases hI : b = SeLe4n.ASID.invalid
  · rw [if_pos hI] at h; cases h
  rw [if_neg hI] at h ⊢
  unfold SystemState.asidPoolView at h ⊢
  cases hq : st.asidPools.poolAt? b.poolSlot with
  | none => rw [hq] at h; cases h
  | some q =>
    rw [hq] at h
    dsimp only at h
    cases hp' : st.asidPoolAt? q with
    | none => rw [hp'] at h; cases h
    | some p' =>
      rw [hp'] at h
      dsimp only at h
      by_cases hs : p'.slot = b.poolSlot
      · rw [if_pos hs] at h
        dsimp only at h
        by_cases hqi : q = id
        · subst hqi
          rw [hP] at hp'; cases hp'
          right
          refine ⟨(asidPoolHeld_iff st q p).mpr (by rw [hs]; exact hq), ?_, ?_⟩
          · intro h0
            unfold AsidPoolEntries.root? at h
            rw [h0] at h; cases h
          · unfold asidPoolEntryAsid
            rw [hs]
            unfold SeLe4n.ASID.poolSlot SeLe4n.ASID.entryIndex
            cases b with
            | mk v => exact congrArg SeLe4n.ASID.mk (Nat.div_add_mod' v asidPoolSize).symm
        · left
          have hTab : (retireCarvedObject st id).asidPools = (asidPoolReleased st id p).asidPools := by
            rw [retireCarvedObject_of_pool hP]; rfl
          have hT' : (retireCarvedObject st id).asidPools.poolAt? b.poolSlot = some q := by
            rw [hTab]
            obtain ⟨l, d, hE⟩ := asidPoolReleased_eq st id p
            rw [hE]
            dsimp only
            split
            · rename_i hH
              rw [AsidPoolTable.poolAt?_clearSlot, if_neg]
              · exact hq
              · intro hk
                have := (asidPoolHeld_iff st id p).mp hH
                rw [hk, hq] at this
                exact hqi (Option.some.inj this)
            · exact hq
          have hO' : (retireCarvedObject st id).asidPoolAt? q = some p' := by
            rw [retireCarvedObject_of_pool hP]
            unfold SystemState.asidPoolAt? at hp' ⊢
            simp only [withObjectErased, asidPoolReleased_objects]
            have hNe : ¬(id == q) = true := fun h => hqi (eq_of_beq h).symm
            have hn : (st.objects.erase id)[q]? = st.objects[q]? :=
              SeLe4n.Kernel.RobinHood.RHTable.get_after_erase_ne st.objects id q hNe hInv hSz
            rw [hn]
            exact hp'
          rw [hT']
          dsimp only
          rw [hO']
          dsimp only
          rw [if_pos hs]
          exact h
      · rw [if_neg hs] at h; cases h

/-- WS-SX SX53.2 part 10: **the shootdown rounds a pool's delete posts**, one
acknowledged round (`asidReleaseRound`) for each entry below `n` that binds a
root, from the highest down: seL4's `deleteASIDPool` invalidating every ASID
its pool binds.  `ASID.invalid` gets none (`asidReleaseRound_invalid`). -/
noncomputable def asidPoolReleaseRounds (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (slot : Nat)
    (e : AsidPoolEntries) : Nat → SystemState → SystemState
  | 0, st => st
  | n + 1, st =>
    asidPoolReleaseRounds executingCore slot e n
      (if h : n < asidPoolSize then
        if e[n] = 0 then st else asidReleaseRound executingCore (asidPoolEntryAsid slot n) st
      else st)

/-- **A pool's delete rounds**: every bound ASID's round while the table's slot
named the pool when the delete began (`held`), none otherwise. -/
noncomputable def asidPoolDeleteRounds (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (held : Bool) (p : AsidPool) (st : SystemState) : SystemState :=
  if held then asidPoolReleaseRounds executingCore p.slot p.entries asidPoolSize st else st

/-- **The rounds write the scalar TLB, the per-core views and the shootdown
state, and nothing else.** -/
theorem asidPoolReleaseRounds_eq_with (ec : SeLe4n.Kernel.Concurrency.CoreId) (slot : Nat)
    (e : AsidPoolEntries) :
    ∀ (n : Nat) (st : SystemState), ∃ t v sd, asidPoolReleaseRounds ec slot e n st =
      { st with tlb := t, perCoreTlb := v, tlbShootdown := sd }
  | 0, st => ⟨st.tlb, st.perCoreTlb, st.tlbShootdown, rfl⟩
  | n + 1, st => by
    unfold asidPoolReleaseRounds
    have hStep : ∃ t v sd, (if h : n < asidPoolSize then
        if e[n] = 0 then st else asidReleaseRound ec (asidPoolEntryAsid slot n) st
      else st) = { st with tlb := t, perCoreTlb := v, tlbShootdown := sd } := by
      split
      · split
        · exact ⟨st.tlb, st.perCoreTlb, st.tlbShootdown, rfl⟩
        · exact asidReleaseRound_eq_with ec _ st
      · exact ⟨st.tlb, st.perCoreTlb, st.tlbShootdown, rfl⟩
    obtain ⟨t0, v0, sd0, h0⟩ := hStep
    rw [h0]
    obtain ⟨t, v, sd, h⟩ := asidPoolReleaseRounds_eq_with ec slot e n
      { st with tlb := t0, perCoreTlb := v0, tlbShootdown := sd0 }
    rw [h]
    exact ⟨t, v, sd, rfl⟩

theorem asidPoolDeleteRounds_eq_with (ec : SeLe4n.Kernel.Concurrency.CoreId) (held : Bool)
    (p : AsidPool) (st : SystemState) :
    ∃ t v sd, asidPoolDeleteRounds ec held p st =
      { st with tlb := t, perCoreTlb := v, tlbShootdown := sd } := by
  unfold asidPoolDeleteRounds
  split
  · exact asidPoolReleaseRounds_eq_with ec _ _ _ st
  · exact ⟨st.tlb, st.perCoreTlb, st.tlbShootdown, rfl⟩

/-- **The round reads no state but the TLB's**: run over a state whose scalar
TLB, per-core views and shootdown state equal another's, it writes there what
it writes over the other. -/
theorem asidReleaseRound_congr (ec : SeLe4n.Kernel.Concurrency.CoreId) (a : SeLe4n.ASID)
    {u s : SystemState} (h1 : u.tlb = s.tlb) (h2 : u.perCoreTlb = s.perCoreTlb)
    (h3 : u.tlbShootdown = s.tlbShootdown) :
    asidReleaseRound ec a u =
      { u with tlb := (asidReleaseRound ec a s).tlb,
               perCoreTlb := (asidReleaseRound ec a s).perCoreTlb,
               tlbShootdown := (asidReleaseRound ec a s).tlbShootdown } := by
  unfold asidReleaseRound
  split
  · rw [← h1, ← h2, ← h3]
  · simp only [Architecture.tlbShootdownBroadcastCoalescing, Architecture.tlbInvalidateOnCore,
      Architecture.setTlbOnCore, Architecture.tlbOnCore, h1, h2, h3]

theorem asidPoolReleaseRounds_congr (ec : SeLe4n.Kernel.Concurrency.CoreId) (slot : Nat)
    (e : AsidPoolEntries) :
    ∀ (n : Nat) {u s : SystemState}, u.tlb = s.tlb → u.perCoreTlb = s.perCoreTlb →
      u.tlbShootdown = s.tlbShootdown →
      asidPoolReleaseRounds ec slot e n u =
        { u with tlb := (asidPoolReleaseRounds ec slot e n s).tlb,
                 perCoreTlb := (asidPoolReleaseRounds ec slot e n s).perCoreTlb,
                 tlbShootdown := (asidPoolReleaseRounds ec slot e n s).tlbShootdown }
  | 0, u, s, h1, h2, h3 => by
    simp only [asidPoolReleaseRounds]
    rw [← h1, ← h2, ← h3]
  | n + 1, u, s, h1, h2, h3 => by
    unfold asidPoolReleaseRounds
    by_cases hn : n < asidPoolSize
    · simp only [dif_pos hn]
      by_cases he : e[n] = 0
      · simp only [if_pos he]
        exact asidPoolReleaseRounds_congr ec slot e n h1 h2 h3
      · simp only [if_neg he]
        rw [asidReleaseRound_congr ec _ h1 h2 h3]
        exact asidPoolReleaseRounds_congr ec slot e n rfl rfl rfl
    · simp only [dif_neg hn]
      exact asidPoolReleaseRounds_congr ec slot e n h1 h2 h3

theorem asidPoolDeleteRounds_congr (ec : SeLe4n.Kernel.Concurrency.CoreId) (held : Bool)
    (p : AsidPool) {u s : SystemState} (h1 : u.tlb = s.tlb) (h2 : u.perCoreTlb = s.perCoreTlb)
    (h3 : u.tlbShootdown = s.tlbShootdown) :
    asidPoolDeleteRounds ec held p u =
      { u with tlb := (asidPoolDeleteRounds ec held p s).tlb,
               perCoreTlb := (asidPoolDeleteRounds ec held p s).perCoreTlb,
               tlbShootdown := (asidPoolDeleteRounds ec held p s).tlbShootdown } := by
  unfold asidPoolDeleteRounds
  split
  · exact asidPoolReleaseRounds_congr ec _ _ _ h1 h2 h3
  · rw [← h1, ← h2, ← h3]

/-- **A pool's rounds and its retire commute**: the rounds write the TLB state
alone and read nothing else, and the retire writes no TLB state. -/
theorem asidPoolDeleteRounds_retireCarvedObject (ec : SeLe4n.Kernel.Concurrency.CoreId)
    (held : Bool) {st : SystemState} {x : SeLe4n.ObjId} {p : AsidPool}
    (hP : st.asidPoolAt? x = some p) :
    asidPoolDeleteRounds ec held p (retireCarvedObject st x) =
      retireCarvedObject (asidPoolDeleteRounds ec held p st) x := by
  obtain ⟨t, v, sd, hR⟩ := asidPoolDeleteRounds_eq_with ec held p st
  obtain ⟨l, d, hRel⟩ := asidPoolReleased_eq st x p
  have hF : (retireCarvedObject st x).tlb = st.tlb ∧
      (retireCarvedObject st x).perCoreTlb = st.perCoreTlb ∧
      (retireCarvedObject st x).tlbShootdown = st.tlbShootdown := by
    rw [retireCarvedObject_of_pool hP, hRel]; exact ⟨rfl, rfl, rfl⟩
  rw [asidPoolDeleteRounds_congr ec held p hF.1 hF.2.1 hF.2.2, hR,
    retireCarvedObject_of_pool hP,
    retireCarvedObject_of_pool (show ({ st with tlb := t, perCoreTlb := v, tlbShootdown := sd } :
      SystemState).asidPoolAt? x = some p from hP),
    asidPoolReleased_tlb_with st x p t v sd, hRel]
  rfl

/-- **`asidPoolReleaseRounds` as it runs**: each entry read from the state the
step is handed (`asidPoolEntryAt`; a round writes no object), so no pool read
before the loop stays live while the rounds write the state in place.
`asidPoolReleaseRoundsAt_eq` is the equality. -/
def asidPoolReleaseRoundsAt (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (slot : Nat)
    (id : SeLe4n.ObjId) : Nat → SystemState → SystemState
  | 0, st => st
  | n + 1, st =>
    asidPoolReleaseRoundsAt executingCore slot id n
      (if asidPoolEntryAt st id n = 0 then st
       else asidReleaseRound executingCore (asidPoolEntryAsid slot n) st)

theorem asidPoolReleaseRoundsAt_eq (ec : SeLe4n.Kernel.Concurrency.CoreId) {slot : Nat}
    {id : SeLe4n.ObjId} {p : AsidPool} :
    ∀ (n : Nat) (st : SystemState), st.asidPoolAt? id = some p →
      asidPoolReleaseRoundsAt ec slot id n st = asidPoolReleaseRounds ec slot p.entries n st
  | 0, _, _ => rfl
  | n + 1, st, hP => by
    unfold asidPoolReleaseRoundsAt asidPoolReleaseRounds
    by_cases hn : n < asidPoolSize
    · simp only [asidPoolEntryAt, hP, dif_pos hn]
      apply asidPoolReleaseRoundsAt_eq ec n
      split
      · exact hP
      · unfold SystemState.asidPoolAt? at hP ⊢
        rw [asidReleaseRound_objects]; exact hP
    · simp only [asidPoolEntryAt, hP, dif_neg hn, if_true]
      exact asidPoolReleaseRoundsAt_eq ec n st hP

/-- **`asidPoolDeleteRounds` as it runs**: the pool's slot passed as a word, the
held check read in place, and the entries read from the state. -/
@[inline] def asidPoolDeleteRoundsAt (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (id : SeLe4n.ObjId) (slot : Nat) (st : SystemState) : SystemState :=
  if st.asidPools.poolWord slot == asidEntryWord id then
    asidPoolReleaseRoundsAt executingCore slot id asidPoolSize st
  else st

theorem asidPoolDeleteRounds_eq_at (ec : SeLe4n.Kernel.Concurrency.CoreId) {st : SystemState}
    {id : SeLe4n.ObjId} {p : AsidPool} (hP : st.asidPoolAt? id = some p) :
    asidPoolDeleteRounds ec (asidPoolHeld st id p) p st = asidPoolDeleteRoundsAt ec id p.slot st := by
  unfold asidPoolDeleteRounds asidPoolDeleteRoundsAt asidPoolHeld
  rw [asidPoolReleaseRoundsAt_eq ec asidPoolSize st hP]

/-- **The retire after a recorded object leaves its recorder** (`x`, the state
`st` the unrecord leaves): a root's erase with its ASID's acknowledged round, a
pool's erase with a round for every ASID it binds (WS-SX SX53.2 part 10,
seL4's `deleteASIDPool`), and any other carved object's erase
(`retireCarvedObject`, the identity on any other kind). -/
noncomputable def retireRecordedTail (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (x : SeLe4n.ObjId)
    (st : SystemState) : SystemState :=
  match st.getVSpaceRoot? x with
  | some root => asidReleaseRound executingCore (releasedAsid st x root) (retireCarvedObject st x)
  | none =>
    match st.asidPoolAt? x with
    | some p => asidPoolDeleteRounds executingCore (asidPoolHeld st x p) p (retireCarvedObject st x)
    | none => retireCarvedObject st x

/-- **`retireRecordedTail` as it runs**: a pool's rounds posted before its
retire, over the state with the pool still in it (`asidPoolDeleteRoundsAt`,
its entries read in place), so no pool read before the retire stays live while
the state is written in place; the two commute
(`asidPoolDeleteRounds_retireCarvedObject`).  `retireRecordedTail_eq_impl` is
the equality. -/
def retireRecordedTailImpl (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (x : SeLe4n.ObjId) (st : SystemState) : SystemState :=
  match st.getVSpaceRoot? x with
  | some root => asidReleaseRound executingCore (releasedAsid st x root) (retireCarvedObject st x)
  | none =>
    match st.asidPoolAt? x with
    | some p => retireCarvedObject (asidPoolDeleteRoundsAt executingCore x (asidPoolSlotOf p) st) x
    | none => retireCarvedObject st x

@[csimp] theorem retireRecordedTail_eq_impl : @retireRecordedTail = @retireRecordedTailImpl := by
  funext ec x st
  unfold retireRecordedTail retireRecordedTailImpl
  split
  · rfl
  · split
    · rename_i p hP
      rw [show asidPoolSlotOf p = p.slot from rfl, ← asidPoolDeleteRounds_eq_at ec hP,
        asidPoolDeleteRounds_retireCarvedObject ec _ hP]
    · rfl

/-- **The object kinds the erase of a carved object can touch**: an absent key,
a frame, an untyped, an address-space root, a page table, or (WS-SX SX53.2
part 8) the ASID pool whose entry a root's erase clears.  None is a CNode or a
TCB, and none is a kind the IPC bundle or the scheduler reads. -/
def memoryKindOrAbsent : Option KernelObject → Prop
  | none => True
  | some (.vspaceRoot _) => True
  | some (.frame _) => True
  | some (.untyped _) => True
  | some (.pageTable _) => True
  | some (.asidPool _) => True
  | _ => False

end SeLe4n.Kernel
