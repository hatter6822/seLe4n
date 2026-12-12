-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Architecture.TableReferences
import SeLe4n.Kernel.Architecture.VSpace

/-!
# Every mapping has its tables

WS-SX SX53.3 part 3.2: in seL4 a page is mapped only through the leaf table its
walk reaches (`lookupPTSlot`), so every translation an address space holds sits
beneath an installed table at every level.  seLe4n keeps the translations in a
flat map beside the tables, so the fact is stated: every translation of an
address space with a table page has its walk complete
(`VSpaceRoot.mappingsCovered`, `VSpaceRoot.walkComplete`).  The kernel's own
boot root, with no table page, takes no table and no user map, and is outside
it.

The table install (`pageTableMap`) installs only at a missing level, so with
this fact no translation sits beneath a table it installs: the fresh table's
entries, all invalid, agree with the flat map, which part 3.3's agreement rests
on.  The install only adds a slot and the unmap (`pageTableUnmap`) erases every
translation beneath the slots it removes, so both keep the fact
(`pageTableMap_preserves_mappingsCovered`,
`pageTableUnmap_preserves_mappingsCovered`); a step that rewrites no address
space keeps it by frame (`mappingsCovered_of_frame`).
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- **Every translation of the address space has its walk complete**, when the
address space has a table page for a walk to start at. -/
def _root_.SeLe4n.Model.VSpaceRoot.mappingsCovered (root : VSpaceRoot) : Prop :=
  root.tableBase.isSome = true →
    ∀ (v : SeLe4n.VAddr) (e : SeLe4n.PAddr × PagePermissions),
      root.mappings[v]? = some e → root.walkComplete v = true

/-- **Every address space's translations have their tables.** -/
def mappingsCovered (st : SystemState) : Prop :=
  ∀ (rootId : SeLe4n.ObjId) (root : VSpaceRoot),
    st.objects[rootId]? = some (.vspaceRoot root) → root.mappingsCovered

/-- A level's slot is present exactly when the root holds a slot at that level
and index. -/
theorem slotAt?_isSome_iff (root : VSpaceRoot) (l i : Nat) :
    (root.slotAt? l i).isSome = true ↔ ∃ s ∈ root.tables, s.level = l ∧ s.index = i := by
  unfold VSpaceRoot.slotAt?
  simp [List.find?_isSome, Bool.and_eq_true, beq_iff_eq]

/-- The walk to `v` is complete exactly when every level holds the slot `v`'s
walk passes through. -/
theorem walkComplete_iff (root : VSpaceRoot) (v : SeLe4n.VAddr) :
    root.walkComplete v = true ↔ ∀ l ∈ VSpaceRoot.translationLevels,
      ∃ s ∈ root.tables, s.level = l ∧ s.index = PageTableSlot.indexOf l v := by
  unfold VSpaceRoot.walkComplete
  simp only [List.all_eq_true, slotAt?_isSome_iff]

/-- A root holding every slot another holds completes every walk it does. -/
theorem walkComplete_of_tables_sub {r r' : VSpaceRoot} (hSub : ∀ s ∈ r.tables, s ∈ r'.tables)
    {v : SeLe4n.VAddr} (h : r.walkComplete v = true) : r'.walkComplete v = true := by
  rw [walkComplete_iff] at h ⊢
  intro l hl
  obtain ⟨s, hs, h1, h2⟩ := h l hl
  exact ⟨s, hSub s hs, h1, h2⟩

/-- An address's level-`L` index is its deeper index shifted up. -/
theorem indexOf_shift {L l : Nat} (hLt : L < l) (hl : l ≤ 3) (v : SeLe4n.VAddr) :
    PageTableSlot.indexOf l v >>> (9 * (l - L)) = PageTableSlot.indexOf L v := by
  unfold PageTableSlot.indexOf PageTableSlot.shift
  rw [← Nat.shiftRight_add]
  congr 1
  omega

/-- **A walk the unmapped table did not translate survives the unmap**: the
slots it removes are the table's and those beneath it, and an address not
beneath the table passes through neither. -/
theorem walkComplete_withoutTablesBeneath {root : VSpaceRoot} {inst : PageTableInstall}
    {table : SeLe4n.ObjId} {v : SeLe4n.VAddr} (hv : addressBeneath inst.level inst.index v = false)
    (h : root.walkComplete v = true) : (root.withoutTablesBeneath inst table).walkComplete v = true := by
  rw [walkComplete_iff] at h ⊢
  intro l hl
  obtain ⟨s, hs, h1, h2⟩ := h l hl
  have hl3 : l ≤ 3 := by
    simp only [VSpaceRoot.translationLevels, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> decide
  refine ⟨s, ?_, h1, h2⟩
  simp only [VSpaceRoot.withoutTablesBeneath, List.mem_filter, hs, true_and, Bool.and_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  unfold addressBeneath at hv
  refine ⟨fun hEq => ?_, ?_⟩
  · subst hEq
    simp only [PageTableInstall.slotFor] at h1 h2
    rw [h1, ← h2] at hv
    simp at hv
  · unfold PageTableInstall.coversSlot
    cases hc : (decide (inst.level < s.level) && s.index >>> (9 * (s.level - inst.level)) == inst.index)
    · rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨hLt, hIx⟩ := hc
      rw [h2, h1, indexOf_shift (h1 ▸ hLt) hl3] at hIx
      rw [hIx] at hv
      simp at hv

/-- **A step that keeps every address space keeps the fact.** -/
theorem mappingsCovered_of_frame {st st' : SystemState} (h : mappingsCovered st)
    (hR : ∀ (id : SeLe4n.ObjId) (root : VSpaceRoot),
      st'.objects[id]? = some (KernelObject.vspaceRoot root) →
      st.objects[id]? = some (KernelObject.vspaceRoot root)) :
    mappingsCovered st' :=
  fun rootId root hr => h rootId root (hR rootId root hr)

/-- **The entry write keeps the fact**: it changes no root's translations,
slots or table page. -/
theorem mappingsCovered_writeSlotEntry {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hInv : mappingsCovered st) (h : writeSlotEntry rootId level index d e st = .ok ((), st')) :
    mappingsCovered st' := by
  intro r R hr
  obtain ⟨R0, hR0, hEq⟩ := writeSlotEntry_root_back hObjInv h hr
  have hC := hInv r R0 hR0
  rw [← hEq] at hC
  exact hC

/-- **The install keeps the fact**: it adds a slot and no translation. -/
theorem pageTableMap_preserves_mappingsCovered {tableId rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hInv : mappingsCovered st)
    (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) : mappingsCovered st' := by
  obtain ⟨table, root, level, st1, st2, hT, hR, -, -, -, -, h1, h2, hW⟩ :=
    pageTableMap_ok tableId rootId vaddr st st' h
  have hT' := (SystemState.getPageTable?_eq_some_iff st tableId table).1 hT
  have hR' := (SystemState.getVSpaceRoot?_eq_some_iff st rootId root).1 hR
  have hNe : tableId ≠ rootId := by intro e; rw [e, hR'] at hT'; cases hT'
  have hInv1 := storeObject_preserves_objects_invExt st st1 _ _ hObjInv h1
  have hInv1' : (recordPhysicalWrites st1 (slotStore? st1 (root.withTableSlot level
      (PageTableSlot.indexOf level vaddr) tableId) level
      (PageTableSlot.indexOf level vaddr)).toList).objects.invExt := by
    rw [recordPhysicalWrites_objects]; exact hInv1
  refine mappingsCovered_writeSlotEntry (storeObject_preserves_objects_invExt _ _ _ _ hInv1' h2)
    ?_ hW
  intro r rt hr
  by_cases hEq : r = rootId
  · subst hEq
    rw [storeObject_objects_eq _ _ _ _ hInv1' h2] at hr
    cases hr
    intro hBase v e hv
    exact walkComplete_of_tables_sub
      (fun s hs => by simp [VSpaceRoot.withTableSlot, hs])
      (hInv r root hR' hBase v e hv)
  · have hNT : r ≠ tableId := by
      intro e
      rw [e, storeObject_objects_ne _ _ _ _ _ hNe hInv1' h2, recordPhysicalWrites_objects,
        storeObject_objects_eq _ _ _ _ hObjInv h1] at hr
      cases hr
    rw [storeObject_objects_ne _ _ _ _ _ hEq hInv1' h2, recordPhysicalWrites_objects,
      storeObject_objects_ne _ _ _ _ _ hNT hObjInv h1] at hr
    exact hInv r rt hr

/-- **The unmap's root keeps the fact**: every translation it keeps was not
beneath the table, and so kept every slot of its walk. -/
theorem withoutSubtree_mappingsCovered {root : VSpaceRoot} {inst : PageTableInstall}
    {table : SeLe4n.ObjId} (hK : root.mappings.invExtK) (h : root.mappingsCovered) :
    (root.withoutSubtree inst table).mappingsCovered := by
  intro hBase v e hv
  have hOld := withoutSubtree_mappings_sub hK hv
  cases hb : addressBeneath inst.level inst.index v
  · exact walkComplete_withoutTablesBeneath hb (h hBase v e hOld)
  · rw [withoutSubtree_mappings_beneath hK hb] at hv
    cases hv

/-- Clearing a table's record keeps the fact: no address space is written. -/
theorem mappingsCovered_storeTable {st st0 st' : SystemState} {tableId : SeLe4n.ObjId}
    {p : PageTableObject} (hInv : mappingsCovered st) (hObjInv : st.objects.invExt)
    (h0 : st0.objects = st.objects)
    (hStore : storeObject tableId (.pageTable p) st0 = .ok ((), st')) : mappingsCovered st' := by
  have hInv0 : st0.objects.invExt := h0 ▸ hObjInv
  intro r rt hr
  have hNT : r ≠ tableId := by
    intro e; rw [e, storeObject_objects_eq _ _ _ _ hInv0 hStore] at hr; cases hr
  rw [storeObject_objects_ne _ _ _ _ _ hNT hInv0 hStore, h0] at hr
  exact hInv r rt hr

/-- **The unmap keeps the fact**: a live unmap's root drops the table's slot and
those beneath it together with every translation beneath them
(`withoutSubtree_mappingsCovered`); every other arm writes only the table. -/
theorem pageTableUnmap_preserves_mappingsCovered {tableId : SeLe4n.ObjId}
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hInv : mappingsCovered st)
    (hWF : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st.objects[oid]? = some (.vspaceRoot root) → root.mappings.invExtK)
    (h : pageTableUnmap tableId st = .ok ((), st')) : mappingsCovered st' := by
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
    exact mappingsCovered_storeTable hInv hObjInv (recordPhysicalWrites_objects _ _) h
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
    refine mappingsCovered_writeSlotEntry (storeObject_preserves_objects_invExt _ _ _ _ hInv1' h)
      ?_ hW
    intro r rt hr
    by_cases hEq : r = inst.root
    · subst hEq
      rw [storeObject_objects_eq _ _ _ _ hInv1' h] at hr
      cases hr
      exact withoutSubtree_mappingsCovered (hWF _ root hR') (hInv _ root hR')
    · have hNT : r ≠ tableId := by
        intro e
        rw [e, storeObject_objects_ne _ _ _ _ _ hNe hInv1' h, performDetachWrites_objects,
          storeObject_objects_eq _ _ _ _ hObjInv h1] at hr
        cases hr
      rw [storeObject_objects_ne _ _ _ _ _ hEq hInv1' h, performDetachWrites_objects,
        storeObject_objects_ne _ _ _ _ _ hNT hObjInv h1] at hr
      exact hInv r rt hr
  · rw [if_neg hC] at h
    exact mappingsCovered_storeTable hInv hObjInv (recordPhysicalWrites_objects _ _) h

/-- **A map onto a complete walk keeps the root's fact**: the new translation's
walk is complete and every other translation is as it was. -/
theorem mapPage_mappingsCovered {root root' : VSpaceRoot} {vaddr : SeLe4n.VAddr}
    {paddr : SeLe4n.PAddr} {perms : PagePermissions} (hExt : root.mappings.invExt)
    (hReady : root.walkComplete vaddr = true) (h : root.mappingsCovered)
    (hMap : root.mapPage vaddr paddr perms = some root') : root'.mappingsCovered := by
  have hShape : root'.tables = root.tables ∧ root'.tableBase = root.tableBase := by
    unfold VSpaceRoot.mapPage at hMap
    split at hMap
    · cases hMap
    · split at hMap
      · cases hMap
      · split at hMap
        · cases hMap
        · cases hMap; exact ⟨rfl, rfl⟩
  have hWalk : ∀ v, root'.walkComplete v = root.walkComplete v := by
    intro v; unfold VSpaceRoot.walkComplete VSpaceRoot.slotAt?; rw [hShape.1]
  intro hBase v e hv
  rw [hWalk]
  by_cases hEq : vaddr = v
  · subst hEq; exact hReady
  · have hOld := VSpaceRoot.lookup_mapPage_ne root root' vaddr v paddr perms hEq hExt hMap
    simp only [VSpaceRoot.lookup] at hOld
    rw [hOld] at hv
    exact h (hShape.2 ▸ hBase) v e hv

/-- **An unmap keeps the root's fact**: it removes a translation and no slot. -/
theorem unmapPage_mappingsCovered {root root' : VSpaceRoot} {vaddr : SeLe4n.VAddr}
    (hK : root.mappings.invExtK) (h : root.mappingsCovered)
    (hUnmap : root.unmapPage vaddr = some root') : root'.mappingsCovered := by
  obtain ⟨e0, hHad⟩ : ∃ e0, root.mappings[vaddr]? = some e0 := by
    unfold VSpaceRoot.unmapPage at hUnmap
    cases hL : root.mappings[vaddr]? with
    | none => rw [hL] at hUnmap; cases hUnmap
    | some e0 => exact ⟨e0, rfl⟩
  have hShape : root'.tables = root.tables ∧ root'.tableBase = root.tableBase := by
    unfold VSpaceRoot.unmapPage at hUnmap
    rw [hHad] at hUnmap
    cases hUnmap; exact ⟨rfl, rfl⟩
  have hWalk : ∀ v, root'.walkComplete v = root.walkComplete v := by
    intro v; unfold VSpaceRoot.walkComplete VSpaceRoot.slotAt?; rw [hShape.1]
  intro hBase v e hv
  have hBase0 := hShape.2 ▸ hBase
  rw [hWalk]
  by_cases hEq : vaddr = v
  · subst hEq; exact h hBase0 vaddr e0 hHad
  · have hOld := VSpaceRoot.lookup_unmapPage_ne root root' vaddr v hEq hK hUnmap
    simp only [VSpaceRoot.lookup] at hOld
    rw [hOld] at hv
    exact h hBase0 v e hv

/-- Storing an address space that keeps the fact keeps it. -/
theorem mappingsCovered_storeRoot {st st0 st' : SystemState} {rootId : SeLe4n.ObjId}
    {root' : VSpaceRoot} (hInv : mappingsCovered st) (hObjInv : st.objects.invExt)
    (h0 : st0.objects = st.objects) (hRoot : root'.mappingsCovered)
    (hStore : storeObject rootId (.vspaceRoot root') st0 = .ok ((), st')) : mappingsCovered st' := by
  have hInv0 : st0.objects.invExt := h0 ▸ hObjInv
  intro r rt hr
  by_cases hEq : r = rootId
  · subst hEq
    rw [storeObject_objects_eq _ _ _ _ hInv0 hStore] at hr
    cases hr; exact hRoot
  · rw [storeObject_objects_ne _ _ _ _ _ hEq hInv0 hStore, h0] at hr
    exact hInv r rt hr

/-- **The map keeps the fact** where the address space's walk to the address is
complete, which the live map checks first (`asidTranslationReady`, seL4's
`lookupPTSlot` finding the leaf table). -/
theorem vspaceMapPage_preserves_mappingsCovered {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {paddr : SeLe4n.PAddr} {perms : PagePermissions} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (hInv : mappingsCovered st)
    (hExt : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st.objects[oid]? = some (.vspaceRoot root) → root.mappings.invExt)
    (hReady : asidTranslationReady st asid vaddr = true)
    (h : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) : mappingsCovered st' := by
  unfold vspaceMapPage at h
  cases hRes : resolveAsidRoot st asid with
  | none => rw [hRes] at h; cases h
  | some p =>
  obtain ⟨rootId, root⟩ := p
  rw [hRes] at h
  simp only at h
  obtain ⟨-, hObj, -⟩ := resolveAsidRoot_some_implies_obj st asid rootId root hRes
  have hWalk : root.walkComplete vaddr = true := by
    simp only [asidTranslationReady, hRes, VSpaceRoot.translationReady, Bool.and_eq_true] at hReady
    exact hReady.2
  split at h
  · cases h
  · split at h
    · cases h
    · cases hM : root.mapPage vaddr paddr perms with
      | none => rw [hM] at h; cases h
      | some root' =>
        rw [hM] at h
        obtain ⟨stS, hS, hW⟩ := storeThenWriteEntry_ok h
        exact mappingsCovered_writeSlotEntry
          (storeObject_preserves_objects_invExt (recordPhysicalWrites st _) _ _ _ hObjInv hS)
          (mappingsCovered_storeRoot hInv hObjInv (recordPhysicalWrites_objects _ _)
            (mapPage_mappingsCovered (hExt _ _ hObj) hWalk (hInv _ _ hObj) hM) hS) hW

/-- **The unmap keeps the fact.** -/
theorem vspaceUnmapPage_preserves_mappingsCovered {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hInv : mappingsCovered st)
    (hWF : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st.objects[oid]? = some (.vspaceRoot root) → root.mappings.invExtK)
    (h : vspaceUnmapPage asid vaddr st = .ok ((), st')) : mappingsCovered st' := by
  unfold vspaceUnmapPage at h
  cases hRes : resolveAsidRoot st asid with
  | none => rw [hRes] at h; cases h
  | some p =>
  obtain ⟨rootId, root⟩ := p
  rw [hRes] at h
  simp only at h
  obtain ⟨-, hObj, -⟩ := resolveAsidRoot_some_implies_obj st asid rootId root hRes
  cases hU : root.unmapPage vaddr with
  | none => rw [hU] at h; cases h
  | some root' =>
    rw [hU] at h
    obtain ⟨stS, hS, hW⟩ := storeThenWriteEntry_ok h
    exact mappingsCovered_writeSlotEntry
      (storeObject_preserves_objects_invExt (recordPhysicalWrites st _) _ _ _ hObjInv hS)
      (mappingsCovered_storeRoot hInv hObjInv (recordPhysicalWrites_objects _ _)
        (unmapPage_mappingsCovered (hWF _ _ hObj) (hInv _ _ hObj) hU) hS) hW

/-- **A store keeps the fact** when what it stores, if an address space, keeps
it. -/
theorem mappingsCovered_store {st st' : SystemState} {oid : SeLe4n.ObjId} {obj : KernelObject}
    (hInv : mappingsCovered st) (hObjInv : st.objects.invExt)
    (hObj : ∀ r, obj = .vspaceRoot r → r.mappingsCovered)
    (hStore : storeObject oid obj st = .ok ((), st')) : mappingsCovered st' := by
  intro r rt hr
  by_cases hEq : r = oid
  · subst hEq
    rw [storeObject_objects_eq _ _ _ _ hObjInv hStore] at hr
    exact hObj rt (Option.some.inj hr)
  · rw [storeObject_objects_ne _ _ _ _ _ hEq hObjInv hStore] at hr
    exact hInv r rt hr

end SeLe4n.Kernel.Architecture
