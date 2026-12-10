-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Architecture.PageTableInstall

/-!
# Every installed table is referenced from one place

WS-SX SX53.3 part 3.1 (D101): seL4's `unique_table_refs` and `valid_vs_lookup`
(l4v): a mapped page-table capability is unique, so a table object sits at one
`(asid, vaddr)` in one address space.  In seLe4n the table's own install record
plays the capability's part: every slot an address space holds names a page
table whose record is that slot (`tableRefsRecorded`).  The record is one value
per table, so two slots naming one table are the same slot of the same root
(`tableRefsRecorded.unique`): a write to a table's entries changes what one
slot reads and no other, which the entry arrays' agreement with the address
space rests on.

The install (`pageTableMap`) adds a slot and the record together, and refuses a
table already recorded; the unmap (`pageTableUnmap`) clears the record and,
when the record is live, takes the slot and the slots beneath it out.  Both keep
the fact (`pageTableMap_preserves_tableRefsRecorded`,
`pageTableUnmap_preserves_tableRefsRecorded`); a step that rewrites no address
space and no page table keeps it by frame (`tableRefsRecorded_of_frame`).
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- **Every slot an address space holds names a page table recorded there**:
seL4's `unique_table_refs` with `valid_vs_lookup`, stated over the table's
install record. -/
def tableRefsRecorded (st : SystemState) : Prop :=
  ∀ (rootId : SeLe4n.ObjId) (root : VSpaceRoot) (s : PageTableSlot),
    st.objects[rootId]? = some (.vspaceRoot root) → s ∈ root.tables →
    ∃ pt, st.objects[s.table]? = some (.pageTable pt) ∧
      pt.installedIn = some ⟨rootId, s.level, s.index⟩

/-- **Two slots naming one table are one slot of one address space.** -/
theorem tableRefsRecorded.unique {st : SystemState} (h : tableRefsRecorded st)
    {r₁ r₂ : SeLe4n.ObjId} {root₁ root₂ : VSpaceRoot} {s₁ s₂ : PageTableSlot}
    (h₁ : st.objects[r₁]? = some (.vspaceRoot root₁)) (hs₁ : s₁ ∈ root₁.tables)
    (h₂ : st.objects[r₂]? = some (.vspaceRoot root₂)) (hs₂ : s₂ ∈ root₂.tables)
    (hT : s₁.table = s₂.table) : r₁ = r₂ ∧ s₁ = s₂ := by
  obtain ⟨p₁, hp₁, hi₁⟩ := h r₁ root₁ s₁ h₁ hs₁
  obtain ⟨p₂, hp₂, hi₂⟩ := h r₂ root₂ s₂ h₂ hs₂
  rw [hT, hp₂] at hp₁
  cases hp₁
  rw [hi₂] at hi₁
  simp only [Option.some.injEq, PageTableInstall.mk.injEq] at hi₁
  obtain ⟨hr, hl, hx⟩ := hi₁
  refine ⟨hr.symm, ?_⟩
  cases s₁; cases s₂
  simp only at hl hx hT
  rw [hl, hx, hT]

/-- **A step that keeps every address space and every page table keeps the
fact.** -/
theorem tableRefsRecorded_of_frame {st st' : SystemState} (h : tableRefsRecorded st)
    (hR : ∀ (id : SeLe4n.ObjId) (root : VSpaceRoot),
      st'.objects[id]? = some (KernelObject.vspaceRoot root) →
      st.objects[id]? = some (KernelObject.vspaceRoot root))
    (hP : ∀ (id : SeLe4n.ObjId) (pt : PageTableObject),
      st.objects[id]? = some (KernelObject.pageTable pt) →
      st'.objects[id]? = some (KernelObject.pageTable pt)) :
    tableRefsRecorded st' := by
  intro rootId root s hr hs
  obtain ⟨pt, hpt, hi⟩ := h rootId root s (hR rootId root hr) hs
  exact ⟨pt, hP _ _ hpt, hi⟩

/-- **The entry write keeps the fact**: it changes no root's slots and no
table's record. -/
theorem tableRefsRecorded_writeSlotEntry {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hInv : tableRefsRecorded st) (h : writeSlotEntry rootId level index d e st = .ok ((), st')) :
    tableRefsRecorded st' := by
  intro r R s hr hs
  obtain ⟨R0, hR0, hEq⟩ := writeSlotEntry_root_back hObjInv h hr
  have hs0 : s ∈ R0.tables := by rw [← hEq]; exact hs
  obtain ⟨pt, hpt, hi⟩ := hInv r R0 s hR0 hs0
  obtain ⟨pt', hpt', hE⟩ := writeSlotEntry_table_fwd hObjInv h hpt
  refine ⟨pt', hpt', ?_⟩
  rw [← hi, ← hE]; rfl

/-- A table whose record is clear is named by no slot. -/
theorem tableRefsRecorded.not_named {st : SystemState} (h : tableRefsRecorded st)
    {tableId : SeLe4n.ObjId} {table : PageTableObject}
    (hT : st.objects[tableId]? = some (.pageTable table)) (hI : table.installedIn = none)
    {rootId : SeLe4n.ObjId} {root : VSpaceRoot} {s : PageTableSlot}
    (hr : st.objects[rootId]? = some (.vspaceRoot root)) (hs : s ∈ root.tables) :
    s.table ≠ tableId := by
  intro hEq
  obtain ⟨pt, hpt, hi⟩ := h rootId root s hr hs
  rw [hEq, hT] at hpt
  cases hpt
  rw [hI] at hi
  cases hi

/-- **The install keeps the fact**: the slot it adds names the table it
records there, and the table it records was named by no slot, its record
clear (`pageTableMap` refuses a recorded one). -/
theorem pageTableMap_preserves_tableRefsRecorded {tableId rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hInv : tableRefsRecorded st)
    (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) : tableRefsRecorded st' := by
  obtain ⟨table, root, level, st1, st2, hT, hR, hNI, -, -, -, h1, h2, hW⟩ :=
    pageTableMap_ok tableId rootId vaddr st st' h
  have hT' := (SystemState.getPageTable?_eq_some_iff st tableId table).1 hT
  have hR' := (SystemState.getVSpaceRoot?_eq_some_iff st rootId root).1 hR
  have hNe : tableId ≠ rootId := by intro e; rw [e, hR'] at hT'; cases hT'
  have hClear : table.installedIn = none := by
    simp [PageTableObject.installedIn, hNI]
  have hInv1 := storeObject_preserves_objects_invExt st st1 _ _ hObjInv h1
  have hInv1' : (recordPhysicalWrites st1 (slotStore? st1 (root.withTableSlot level
      (PageTableSlot.indexOf level vaddr) tableId) level
      (PageTableSlot.indexOf level vaddr)).toList).objects.invExt := by
    rw [recordPhysicalWrites_objects]; exact hInv1
  refine tableRefsRecorded_writeSlotEntry (storeObject_preserves_objects_invExt _ _ _ _ hInv1' h2)
    ?_ hW
  -- what the two stores leave at every key
  have hAt : ∀ oid, oid ≠ tableId → oid ≠ rootId → st2.objects[oid]? = st.objects[oid]? := by
    intro oid h₁ h₂
    rw [storeObject_objects_ne _ _ _ _ _ h₂ hInv1' h2, recordPhysicalWrites_objects,
      storeObject_objects_ne _ _ _ _ _ h₁ hObjInv h1]
  have hAtR : st2.objects[rootId]? = some (.vspaceRoot (root.withTableSlot level
      (PageTableSlot.indexOf level vaddr) tableId)) :=
    storeObject_objects_eq _ _ _ _ hInv1' h2
  have hAtT : st2.objects[tableId]? = some (.pageTable (table.installedAt rootId level
      (PageTableSlot.indexOf level vaddr))) := by
    rw [storeObject_objects_ne _ _ _ _ _ hNe hInv1' h2, recordPhysicalWrites_objects]
    exact storeObject_objects_eq _ _ _ _ hObjInv h1
  -- a slot the pre-state held names neither stored key
  have hOld : ∀ (r : SeLe4n.ObjId) (rt : VSpaceRoot) (s : PageTableSlot),
      st.objects[r]? = some (KernelObject.vspaceRoot rt) →
      s ∈ rt.tables → ∃ pt, st2.objects[s.table]? = some (.pageTable pt) ∧
        pt.installedIn = some ⟨r, s.level, s.index⟩ := by
    intro r rt s hr hs
    obtain ⟨pt, hpt, hi⟩ := hInv r rt s hr hs
    have hN1 : s.table ≠ tableId := hInv.not_named hT' hClear hr hs
    have hN2 : s.table ≠ rootId := by intro e; rw [e, hR'] at hpt; cases hpt
    exact ⟨pt, by rw [hAt _ hN1 hN2]; exact hpt, hi⟩
  intro r rt s hr hs
  by_cases hEq : r = rootId
  · subst hEq
    rw [hAtR] at hr
    cases hr
    simp only [VSpaceRoot.withTableSlot, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | hs
    · exact hOld _ _ s hR' hs
    · subst hs
      exact ⟨_, hAtT, by simp [PageTableObject.installedAt, PageTableObject.installedIn]⟩
  · have hNT : r ≠ tableId := by intro e; rw [e, hAtT] at hr; cases hr
    rw [hAt r hNT hEq] at hr
    exact hOld r rt s hr hs

/-- A slot naming a recorded table is the slot its record names. -/
theorem tableRefsRecorded.named_is_record {st : SystemState} (h : tableRefsRecorded st)
    {tableId : SeLe4n.ObjId} {table : PageTableObject} {inst : PageTableInstall}
    (hT : st.objects[tableId]? = some (.pageTable table)) (hI : table.installedIn = some inst)
    {rootId : SeLe4n.ObjId} {root : VSpaceRoot} {s : PageTableSlot}
    (hr : st.objects[rootId]? = some (.vspaceRoot root)) (hs : s ∈ root.tables)
    (hEq : s.table = tableId) : rootId = inst.root ∧ s = inst.slotFor tableId := by
  obtain ⟨pt, hpt, hi⟩ := h rootId root s hr hs
  rw [hEq, hT] at hpt
  cases hpt
  rw [hI] at hi
  simp only [Option.some.injEq] at hi
  subst hi
  refine ⟨rfl, ?_⟩
  cases s
  simp only at hEq
  subst hEq
  rfl

/-- Clearing the record of a table no slot names keeps the fact. -/
theorem tableRefsRecorded_clear {st st0 st' : SystemState} {tableId : SeLe4n.ObjId}
    {p : PageTableObject} (hInv : tableRefsRecorded st) (hObjInv : st.objects.invExt)
    (h0 : st0.objects = st.objects)
    (hStore : storeObject tableId (.pageTable p) st0 = .ok ((), st'))
    (hUn : ∀ (r : SeLe4n.ObjId) (rt : VSpaceRoot) (s : PageTableSlot),
      st.objects[r]? = some (KernelObject.vspaceRoot rt) →
      s ∈ rt.tables → s.table ≠ tableId) : tableRefsRecorded st' := by
  have hInv0 : st0.objects.invExt := h0 ▸ hObjInv
  have hAt : ∀ oid, oid ≠ tableId → st'.objects[oid]? = st.objects[oid]? := by
    intro oid hn
    rw [storeObject_objects_ne _ _ _ _ _ hn hInv0 hStore, h0]
  intro r rt s hr hs
  have hNT : r ≠ tableId := by
    intro e; rw [e, storeObject_objects_eq _ _ _ _ hInv0 hStore] at hr; cases hr
  rw [hAt r hNT] at hr
  obtain ⟨pt, hpt, hi⟩ := hInv r rt s hr hs
  exact ⟨pt, by rw [hAt _ (hUn r rt s hr hs)]; exact hpt, hi⟩

/-- **The unmap keeps the fact**: the record it clears is named by no slot
the unmap leaves, since the one slot naming it is the slot its record names,
which a live unmap takes out with the slots beneath it and a stale record's
root no longer holds. -/
theorem pageTableUnmap_preserves_tableRefsRecorded {tableId : SeLe4n.ObjId}
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hInv : tableRefsRecorded st)
    (h : pageTableUnmap tableId st = .ok ((), st')) : tableRefsRecorded st' := by
  unfold pageTableUnmap at h
  cases hT : st.getPageTable? tableId with
  | none => rw [hT] at h; cases h
  | some table =>
  have hT' := (SystemState.getPageTable?_eq_some_iff st tableId table).1 hT
  rw [hT] at h
  simp only at h
  cases hI : table.installedIn with
  | none => rw [hI] at h; cases h; exact hInv
  | some inst =>
  rw [hI] at h
  simp only at h
  cases hR : st.getVSpaceRoot? inst.root with
  | none =>
    rw [hR] at h
    refine tableRefsRecorded_clear hInv hObjInv (recordPhysicalWrites_objects _ _) h ?_
    intro r rt s hr hs hEq
    obtain ⟨hr', -⟩ := hInv.named_is_record hT' hI hr hs hEq
    subst hr'
    rw [(SystemState.getVSpaceRoot?_eq_some_iff st _ rt).2 hr] at hR
    cases hR
  | some root =>
  have hR' := (SystemState.getVSpaceRoot?_eq_some_iff st _ root).1 hR
  rw [hR] at h
  simp only at h
  by_cases hC : root.tables.contains (inst.slotFor tableId) = true
  · rw [if_pos hC] at h
    cases h1 : storeObject tableId (.pageTable table.uninstalled) st with
    | error e => rw [h1] at h; cases h
    | ok p1 =>
    obtain ⟨u, st1⟩ := p1; cases u
    rw [h1] at h
    simp only at h
    cases h2 : storeObject inst.root (.vspaceRoot (root.withoutSubtree inst tableId))
        (performDetachWrites st1 root inst tableId) with
    | error e => rw [h2] at h; cases h
    | ok p2 =>
    obtain ⟨⟨⟩, st2⟩ := p2
    rw [h2] at h
    have hW := h
    clear h
    have h := h2
    clear h2
    have hNe : tableId ≠ inst.root := by intro e; rw [e, hR'] at hT'; cases hT'
    have hInv1 := storeObject_preserves_objects_invExt st st1 _ _ hObjInv h1
    have hInv1' : (performDetachWrites st1 root inst tableId).objects.invExt := by
      rw [performDetachWrites_objects]; exact hInv1
    refine tableRefsRecorded_writeSlotEntry (storeObject_preserves_objects_invExt _ _ _ _ hInv1' h)
      ?_ hW
    have hAt : ∀ oid, oid ≠ tableId → oid ≠ inst.root →
        st2.objects[oid]? = st.objects[oid]? := by
      intro oid h₁ h₂
      rw [storeObject_objects_ne _ _ _ _ _ h₂ hInv1' h, performDetachWrites_objects,
        storeObject_objects_ne _ _ _ _ _ h₁ hObjInv h1]
    have hAtT : st2.objects[tableId]? = some (.pageTable table.uninstalled) := by
      rw [storeObject_objects_ne _ _ _ _ _ hNe hInv1' h, performDetachWrites_objects]
      exact storeObject_objects_eq _ _ _ _ hObjInv h1
    have hAtR : st2.objects[inst.root]? = some (.vspaceRoot (root.withoutSubtree inst tableId)) :=
      storeObject_objects_eq _ _ _ _ hInv1' h
    -- a slot the unmap leaves, held before, names neither stored key
    have hKeep : ∀ (r : SeLe4n.ObjId) (rt : VSpaceRoot) (s : PageTableSlot),
        st.objects[r]? = some (KernelObject.vspaceRoot rt) →
        s ∈ rt.tables → (r = inst.root → s ≠ inst.slotFor tableId) →
        ∃ pt, st2.objects[s.table]? = some (.pageTable pt) ∧
          pt.installedIn = some ⟨r, s.level, s.index⟩ := by
      intro r rt s hr hs hNot
      obtain ⟨pt, hpt, hi⟩ := hInv r rt s hr hs
      have hN1 : s.table ≠ tableId := by
        intro hEq
        obtain ⟨hr', hs'⟩ := hInv.named_is_record hT' hI hr hs hEq
        exact hNot hr' hs'
      have hN2 : s.table ≠ inst.root := by intro e; rw [e, hR'] at hpt; cases hpt
      exact ⟨pt, by rw [hAt _ hN1 hN2]; exact hpt, hi⟩
    intro r rt s hr hs
    by_cases hEq : r = inst.root
    · subst hEq
      rw [hAtR] at hr
      cases hr
      have hMem : s ∈ root.tables := by
        have := hs
        simp only [VSpaceRoot.withoutSubtree, VSpaceRoot.withoutTablesBeneath,
          List.mem_filter] at this
        exact this.1
      exact hKeep _ _ s hR' hMem (fun _ => (withoutSubtree_tables_beneath hs).1)
    · have hNT : r ≠ tableId := by intro e; rw [e, hAtT] at hr; cases hr
      rw [hAt r hNT hEq] at hr
      exact hKeep r rt s hr hs (fun e => absurd e hEq)
  · rw [if_neg hC] at h
    refine tableRefsRecorded_clear hInv hObjInv (recordPhysicalWrites_objects _ _) h ?_
    intro r rt s hr hs hEq
    obtain ⟨hr', hs'⟩ := hInv.named_is_record hT' hI hr hs hEq
    subst hr'
    rw [hR'] at hr
    cases hr
    subst hs'
    exact hC (List.elem_eq_true_of_mem hs)

end SeLe4n.Kernel.Architecture
