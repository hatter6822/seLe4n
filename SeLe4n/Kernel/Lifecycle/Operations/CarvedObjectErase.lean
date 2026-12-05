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
slice 4b a VSpace root, and since `v0.36.12` a page table? -/
def carvedAt (st : SystemState) (oid : SeLe4n.ObjId) : Prop :=
  (∃ f, st.objects[oid]? = some (KernelObject.frame f)) ∨
    (∃ u, st.objects[oid]? = some (KernelObject.untyped u)) ∨
    (∃ r, st.objects[oid]? = some (KernelObject.vspaceRoot r)) ∨
    (∃ p, st.objects[oid]? = some (KernelObject.pageTable p))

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

/-- Two states with one ASID binding map release alike. -/
theorem releasedAsid_congr {st st' : SystemState} (h : st'.asidLookup = st.asidLookup)
    (id : SeLe4n.ObjId) (root : VSpaceRoot) : releasedAsid st' id root = releasedAsid st id root := by
  unfold releasedAsid
  have hE : ∀ s : SystemState, s.asidHolds root.asid id = decide (s.asidLookup root.asid = some id) :=
    fun s => by
      cases hH : s.asidHolds root.asid id
      · symm; rw [decide_eq_false_iff_not]; intro hL
        rw [SystemState.asidHolds_of_asidLookup hL] at hH; cases hH
      · symm; rw [decide_eq_true_iff]; exact SystemState.asidLookup_of_asidHolds hH
  rw [hE st', hE st, h]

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
root it was installed in, from which the finalisation detached it. -/
noncomputable def retireCarvedObject (st : SystemState) (id : SeLe4n.ObjId) : SystemState :=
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
invalidation is recorded after the erase (`withAsidReleased`).  WS-UC UC1: the root took the specification's body before,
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
  | _ => st

theorem retireCarvedObject_of_nonRoot {st : SystemState} {id : SeLe4n.ObjId}
    (hG : ((st.getFrame? id).isSome || (st.getUntyped? id).isSome ||
      (st.getVSpaceRoot? id).isSome || (st.getPageTable? id).isSome) = true)
    (hR : st.getVSpaceRoot? id = none) :
    retireCarvedObject st id = withObjectErased st id := by
  unfold retireCarvedObject withObjectErased
  rw [if_pos hG, hR]

theorem retireCarvedObject_of_root {st : SystemState} {id : SeLe4n.ObjId}
    {r : VSpaceRoot} (hR : st.getVSpaceRoot? id = some r) :
    retireCarvedObject st id = withAsidReleased
      (withObjectErased (withAsidCleared st (releasedAsid st id r)) id) (releasedAsid st id r) := by
  unfold retireCarvedObject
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
    unfold retireCarvedObject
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
    | _ =>
      unfold retireCarvedObject
      rw [if_neg (by rw [hG]; simp)]
      rfl

/-- The retire's guard, read back: it fires exactly at a carved object. -/
theorem retireCarvedObject_guard_iff (st : SystemState) (id : SeLe4n.ObjId) :
    ((st.getFrame? id).isSome || (st.getUntyped? id).isSome ||
      (st.getVSpaceRoot? id).isSome || (st.getPageTable? id).isSome) = true ↔ carvedAt st id := by
  constructor
  · intro h
    rcases Bool.or_eq_true_iff.mp h with h'' | hP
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
          exact Or.inr (Or.inr (Or.inl ⟨r, (SystemState.getVSpaceRoot?_eq_some_iff st id r).mp hG⟩))
    · cases hG : st.getPageTable? id with
      | none => rw [hG] at hP; cases hP
      | some p =>
        exact Or.inr (Or.inr (Or.inr ⟨p, (SystemState.getPageTable?_eq_some_iff st id p).mp hG⟩))
  · rintro (⟨f, hf⟩ | ⟨u, hu⟩ | ⟨r, hr⟩ | ⟨p, hp⟩)
    · simp [(SystemState.getFrame?_eq_some_iff st id f).mpr hf]
    · simp [(SystemState.getUntyped?_eq_some_iff st id u).mpr hu]
    · simp [(SystemState.getVSpaceRoot?_eq_some_iff st id r).mpr hr]
    · simp [(SystemState.getPageTable?_eq_some_iff st id p).mpr hp]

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
  unfold retireCarvedObject
  by_cases hC : ((st.getFrame? id).isSome || (st.getUntyped? id).isSome ||
      (st.getVSpaceRoot? id).isSome || (st.getPageTable? id).isSome) = true
  · rw [if_pos hC]
    have hAt := (retireCarvedObject_guard_iff st id).mp hC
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
    · exact absurd ((retireCarvedObject_guard_iff st id).mpr hAt) hC

/-- The retire's table: the specification's objects, written from the state
the pool entry's clear leaves (`st` itself but at a root). -/
private theorem retireCarvedObject_objects_cases (st : SystemState) (id : SeLe4n.ObjId)
    (hC : ((st.getFrame? id).isSome || (st.getUntyped? id).isSome ||
      (st.getVSpaceRoot? id).isSome || (st.getPageTable? id).isSome) = true) :
    (retireCarvedObject st id).objects =
      (match st.getVSpaceRoot? id with
       | some root => st.withAsidEntry (releasedAsid st id root) 0
       | none => st).objects.erase id := by
  unfold retireCarvedObject; rw [if_pos hC]
  cases st.getVSpaceRoot? id <;> rfl

/-- **The retire leaves the pool table.** -/
@[simp] theorem retireCarvedObject_asidPools (st : SystemState) (id : SeLe4n.ObjId) :
    (retireCarvedObject st id).asidPools = st.asidPools := by
  unfold retireCarvedObject; split <;> rfl

/-- **The retire of `id` leaves every other key**, but a pool whose entry for
the erased root's ASID it clears, which binds within itself. -/
theorem retireCarvedObject_objects_ne (st : SystemState) (id oid : SeLe4n.ObjId) (hK : oid ≠ id)
    (hInv : st.objects.invExt) (hSz : st.objects.size < st.objects.capacity) :
    (retireCarvedObject st id).objects[oid]? = st.objects[oid]? ∨
      releasedPoolWrite st (retireCarvedObject st id) id oid := by
  by_cases hC : ((st.getFrame? id).isSome || (st.getUntyped? id).isSome ||
      (st.getVSpaceRoot? id).isSome || (st.getPageTable? id).isSome) = true
  · rw [retireCarvedObject_objects_cases st id hC]
    have hNe : ¬(id == oid) = true := fun h => hK (eq_of_beq h).symm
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
  · left; unfold retireCarvedObject; rw [if_neg hC]

/-- **The retire keeps every root but the one it erases.** -/
theorem retireCarvedObject_getVSpaceRoot?_ne (st : SystemState) (id oid : SeLe4n.ObjId)
    (hK : oid ≠ id) (hInv : st.objects.invExt) (hSz : st.objects.size < st.objects.capacity) :
    (retireCarvedObject st id).getVSpaceRoot? oid = st.getVSpaceRoot? oid := by
  unfold SystemState.getVSpaceRoot?
  rcases retireCarvedObject_objects_ne st id oid hK hInv hSz with e | ⟨_, p, p', -, -, -, h1, h2, -⟩
  · rw [e]
  · rw [h1, h2]

/-- **The retire's pools are the entry clear's**: the pool objects the retire
leaves are those the clear of the erased root's released entry leaves (none
cleared but at a root), the erased object being no pool. -/
theorem retireCarvedObject_asidPoolAt? (st : SystemState) (id : SeLe4n.ObjId)
    (hInv : st.objects.invExt) (hSz : st.objects.size < st.objects.capacity) (o : SeLe4n.ObjId) :
    (retireCarvedObject st id).asidPoolAt? o =
      (match st.getVSpaceRoot? id with
       | some root => st.withAsidEntry (releasedAsid st id root) 0
       | none => st).asidPoolAt? o := by
  by_cases hC : ((st.getFrame? id).isSome || (st.getUntyped? id).isSome ||
      (st.getVSpaceRoot? id).isSome || (st.getPageTable? id).isSome) = true
  · have hAt := (retireCarvedObject_guard_iff st id).mp hC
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
          rcases hAt with ⟨f, hf⟩ | ⟨u, hu⟩ | ⟨r, hr⟩ | ⟨t, ht⟩ <;> simp_all
        · rcases hAt with ⟨f, hf⟩ | ⟨u, hu⟩ | ⟨r, hr⟩ | ⟨t, ht⟩ <;> simp_all
      · rcases hAt with ⟨f, hf⟩ | ⟨u, hu⟩ | ⟨r, hr⟩ | ⟨t, ht⟩ <;> simp_all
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
    unfold retireCarvedObject; rw [if_neg hC]

/-- **The retire's ASID bindings are the entry clear's.** -/
theorem retireCarvedObject_asidLookup (st : SystemState) (id : SeLe4n.ObjId)
    (hInv : st.objects.invExt) (hSz : st.objects.size < st.objects.capacity) :
    (retireCarvedObject st id).asidLookup =
      (match st.getVSpaceRoot? id with
       | some root => st.withAsidEntry (releasedAsid st id root) 0
       | none => st).asidLookup := by
  apply SystemState.asidLookup_congr
  apply SystemState.asidPoolView_congr
  · rw [retireCarvedObject_asidPools]; split <;> simp
  · exact retireCarvedObject_asidPoolAt? st id hInv hSz

/-- **The retire binds within every pool**: it clears at most one entry. -/
theorem retireCarvedObject_poolsBindWithin (st : SystemState) (id : SeLe4n.ObjId)
    (hInv : st.objects.invExt) (hSz : st.objects.size < st.objects.capacity) :
    SystemState.poolsBindWithin st (retireCarvedObject st id) := by
  intro o p' h
  rw [retireCarvedObject_asidPoolAt? st id hInv hSz] at h
  split at h
  · exact SystemState.withAsidEntry_zero_poolsBindWithin st _ o p' h
  · exact ⟨p', h, AsidPool.bindsWithin.refl _⟩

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
