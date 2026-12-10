-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.TableEntryDetach
import SeLe4n.Kernel.MappingCoverageLifecycle

/-!
# The frame steps, the retype and the delete keep the table entries agreeing

WS-SX SX53.3 part 3.3, second half: `Architecture.tableEntriesAgree` kept by
the writers the first half left out.

* The epoch tag writes a root's epochs, a frame and a CNode, and nothing a
  table entry reads: every root keeps its slots, its table page, its top level
  and its translations, and every page table is left as it was
  (`tableLinksKept`).  The frame map, the unmap and the remap change one
  translation, then write the page's leaf entry to its descriptor, or to the
  invalid entry (WS-SX SX53.3 part 3.5.2), which is the one entry the leaf
  clause reads at that address (WS-SX SX53.3 part 3.5.3,
  `tableFactsKept_storeRootThenLeaf`): they keep every slot recorded and the
  agreement (`tableFactsKept`).  The map inserts only a page-aligned address
  and the unmap only removes one, so every translation stays page aligned.
* The carve stores its child at an id no object held: a root with no slot,
  a fresh top level and no translation, or a table installed nowhere with every entry invalid
  (`CarveRequest.object_pageTable_clear`); no slot names the id, since every
  slot names a page table (`tableRefsRecorded`).
* The finalising delete: the slot delete writes a CNode or a thread; the
  finalisation's detach is covered by
  `detachPageTablesState_orphaned_preserves_tableEntriesAgree`, and its unmap
  pass is a frame step; the retire erases a page table only through its own
  final capability, after its detach (`slotRetireTarget_pageTable`), so no
  slot names it, and a retired root takes its slots with it.  The zombie and
  the revoke loops are those steps repeated.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture

-- ============================================================================
-- Steps that keep every table link
-- ============================================================================

/-- **A step that keeps every table link, every translation and every epoch**:
every root after it was a root before it, holding the same slots on the same
table page with the same top level, the same translations and the same epochs
(WS-SX SX53.3 part 3.5.4: the leaf clause reads them), and every page table is
the same object before and after. -/
def tableLinksKept (st st' : SystemState) : Prop :=
  (∀ (id : SeLe4n.ObjId) (r' : VSpaceRoot), st'.objects[id]? = some (.vspaceRoot r') →
    ∃ r, st.objects[id]? = some (.vspaceRoot r) ∧ r'.tables = r.tables ∧
      r'.tableBase = r.tableBase ∧ r'.topEntries = r.topEntries ∧ r'.mappings = r.mappings ∧
      r'.mappingEpochs = r.mappingEpochs) ∧
  (∀ (id : SeLe4n.ObjId) (t : PageTableObject),
    st'.objects[id]? = some (.pageTable t) ↔ st.objects[id]? = some (.pageTable t))

theorem tableLinksKept.trans {s1 s2 s3 : SystemState} (h₁ : tableLinksKept s1 s2)
    (h₂ : tableLinksKept s2 s3) : tableLinksKept s1 s3 := by
  refine ⟨fun id r3 h3 => ?_, fun id t => (h₂.2 id t).trans (h₁.2 id t)⟩
  obtain ⟨r2, h2, a1, a2, a3, a4, a5⟩ := h₂.1 id r3 h3
  obtain ⟨r1, h1, b1, b2, b3, b4, b5⟩ := h₁.1 id r2 h2
  exact ⟨r1, h1, a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5⟩

theorem tableLinksKept_of_objects {st st' : SystemState} (h : st'.objects = st.objects) :
    tableLinksKept st st' := by
  refine ⟨fun id r' hr' => ⟨r', h ▸ hr', rfl, rfl, rfl, rfl, rfl⟩, fun id t => ?_⟩
  rw [h]

/-- Two states holding the same page tables at an id read the same table
there. -/
theorem getPageTable?_eq_of_iff {st st' : SystemState} {x : SeLe4n.ObjId}
    (h : ∀ t, st'.objects[x]? = some (.pageTable t) ↔ st.objects[x]? = some (.pageTable t)) :
    st'.getPageTable? x = st.getPageTable? x := by
  cases hp : st.getPageTable? x with
  | some t =>
    exact (SystemState.getPageTable?_eq_some_iff _ _ t).2
      ((h t).2 ((SystemState.getPageTable?_eq_some_iff _ _ t).1 hp))
  | none =>
    cases hp' : st'.getPageTable? x with
    | none => rfl
    | some t =>
      rw [(SystemState.getPageTable?_eq_some_iff _ _ t).2
        ((h t).1 ((SystemState.getPageTable?_eq_some_iff _ _ t).1 hp'))] at hp
      cases hp

/-- A step keeping every table link reads the same page table at every id. -/
theorem tableLinksKept.getPageTable? {st st' : SystemState} (h : tableLinksKept st st')
    (x : SeLe4n.ObjId) : st'.getPageTable? x = st.getPageTable? x :=
  getPageTable?_eq_of_iff (h.2 x)

/-- **A step keeping every table link and every translation keeps the
agreement.** -/
theorem tableEntriesAgree_of_tableLinksKept {st st' : SystemState} (hK : tableLinksKept st st')
    (h : tableEntriesAgree st) : tableEntriesAgree st' :=
  tableEntriesAgree_of_frame h hK.1 (fun x t' ht' => ⟨t', (hK.2 x t').1 ht', rfl, fun h => h⟩)
    (fun _ _ s _ _ => by rw [hK.getPageTable? s.table])

/-- **A store over no page table, of no page table, and of a root only where
the root it replaces held the same slots, table page and top level, keeps every
table link.** -/
theorem tableLinksKept_store {st st' : SystemState} {oid : SeLe4n.ObjId} {obj : KernelObject}
    (hObjInv : st.objects.invExt) (hOld : ∀ pt, st.objects[oid]? ≠ some (.pageTable pt))
    (hNew : ∀ pt, obj ≠ .pageTable pt)
    (hObj : ∀ r', obj = .vspaceRoot r' → ∃ r, st.objects[oid]? = some (.vspaceRoot r) ∧
      r'.tables = r.tables ∧ r'.tableBase = r.tableBase ∧ r'.topEntries = r.topEntries ∧
      r'.mappings = r.mappings ∧ r'.mappingEpochs = r.mappingEpochs)
    (hStore : storeObject oid obj st = .ok ((), st')) : tableLinksKept st st' := by
  refine ⟨fun id r' hr' => ?_, fun id t => ?_⟩
  · by_cases hEq : id = oid
    · subst hEq
      rw [storeObject_objects_eq _ _ _ _ hObjInv hStore] at hr'
      exact hObj r' (Option.some.inj hr')
    · rw [storeObject_objects_ne _ _ _ _ _ hEq hObjInv hStore] at hr'
      exact ⟨r', hr', rfl, rfl, rfl, rfl, rfl⟩
  · by_cases hEq : id = oid
    · subst hEq
      rw [storeObject_objects_eq _ _ _ _ hObjInv hStore]
      exact ⟨fun e => absurd (Option.some.inj e) (hNew t), fun e => absurd e (hOld t)⟩
    · rw [storeObject_objects_ne _ _ _ _ _ hEq hObjInv hStore]

/-- **Objects agreeing off the derivation links keep every table link**: they
differ only in CNodes and threads. -/
theorem tableLinksKept_of_agree {st st' : SystemState}
    (h : SystemState.objectsAgreeOffDerivationLinks st' st) : tableLinksKept st st' := by
  refine ⟨fun id r' hr' => ⟨r', (vspaceRoot_iff_of_agree h id r').1 hr', rfl, rfl, rfl, rfl, rfl⟩,
    fun oid t => ?_⟩
  rcases h oid with hE | ⟨cn, cn', h1, h2, -⟩ | ⟨u, u', h1, h2, -⟩
  · rw [hE]
  all_goals exact ⟨fun hp => by first | (rw [h1] at hp; cases hp) | (rw [h2] at hp; cases hp),
    fun hp => by first | (rw [h1] at hp; cases hp) | (rw [h2] at hp; cases hp)⟩

/-- **A finalisation write keeps every table link**: it writes no root and no
page table. -/
theorem tableLinksKept_of_finaliseWriteAny {st st' : SystemState} (h : finaliseWriteAny st st') :
    tableLinksKept st st' :=
  ⟨fun id r' hr' => ⟨r', (h.roots_iff id r').1 hr', rfl, rfl, rfl, rfl, rfl⟩, fun _ t =>
    ⟨fun hp => h.keeps' hp (not_finaliseWritableAny_pageTable t),
     fun hp => h.keeps hp (not_finaliseWritableAny_pageTable t)⟩⟩

/-- **A step keeping every table link keeps every slot recorded**: every root
holds the slots it held, and every page table is the one it was. -/
theorem tableRefsRecorded_of_tableLinksKept {st st' : SystemState} (hK : tableLinksKept st st')
    (h : tableRefsRecorded st) : tableRefsRecorded st' := by
  intro r R' s hr hs
  obtain ⟨R, hR, hT, -, -, -, -⟩ := hK.1 r R' hr
  obtain ⟨pt, hpt, hi⟩ := h r R s hR (hT ▸ hs)
  exact ⟨pt, (hK.2 _ pt).2 hpt, hi⟩

-- ============================================================================
-- Steps that keep the slots recorded and the agreement
-- ============================================================================

/-- **A step that keeps every slot recorded and the agreement**: from a state
whose slots are recorded and whose table entries agree with its table links, it
reaches one where both still hold.  A leaf entry write is one: it changes a
leaf table's entries, so it keeps no table link, but the agreement reads no
leaf table's entries. -/
def tableFactsKept (st st' : SystemState) : Prop :=
  tableRefsRecorded st → tableEntriesAgree st → tableRefsRecorded st' ∧ tableEntriesAgree st'

theorem tableFactsKept.refl (st : SystemState) : tableFactsKept st st :=
  fun hR hA => ⟨hR, hA⟩

theorem tableFactsKept.trans {s1 s2 s3 : SystemState} (h₁ : tableFactsKept s1 s2)
    (h₂ : tableFactsKept s2 s3) : tableFactsKept s1 s3 :=
  fun hR hA => let h := h₁ hR hA; h₂ h.1 h.2

theorem tableFactsKept.of_tableLinksKept {st st' : SystemState} (hK : tableLinksKept st st') :
    tableFactsKept st st' :=
  fun hR hA => ⟨tableRefsRecorded_of_tableLinksKept hK hR, tableEntriesAgree_of_tableLinksKept hK hA⟩

theorem tableFactsKept_of_objects {st st' : SystemState} (h : st'.objects = st.objects) :
    tableFactsKept st st' :=
  tableFactsKept.of_tableLinksKept (tableLinksKept_of_objects h)

/-- **What a frame step's root leaves at the leaves, given what the root before
it held**: every translation of the root before page aligned and every epoch
of it a translation's, the root after has the address page aligned, every
translation page aligned, every epoch a translation's, and at the address the
epoch word `x`. -/
def leafStepFacts (r r' : VSpaceRoot) (v : SeLe4n.VAddr) (x : UInt64) : Prop :=
  (∀ (w : SeLe4n.VAddr) (e : SeLe4n.PAddr × PagePermissions),
      r.mappings[w]? = some e → w.toNat % SeLe4n.pageBytes = 0) →
  (∀ (w : SeLe4n.VAddr) (n : Nat), r.mappingEpochs[w]? = some n → ∃ e, r.mappings[w]? = some e) →
    v.toNat % SeLe4n.pageBytes = 0 ∧
    (∀ (w : SeLe4n.VAddr) (e : SeLe4n.PAddr × PagePermissions),
      r'.mappings[w]? = some e → w.toNat % SeLe4n.pageBytes = 0) ∧
    (∀ (w : SeLe4n.VAddr) (n : Nat), r'.mappingEpochs[w]? = some n →
      ∃ e, r'.mappings[w]? = some e) ∧
    mappingEpochWord r' v = x

/-- **A root stored over itself with its slots, table page and top level kept
and its translation or epoch at `v` alone changed, then the leaf entry of `v`
written with the new translation's descriptor and the new epoch word, keeps
every slot recorded and the agreement**: the root store keeps every table link
but the translation and the epoch, the entry write lands in a leaf table the
links do not read (`tableLinkEntriesAgree_writeSlotEntry_leaf`), and the two
together keep the leaves agreeing (`leafEntriesAgree_storeRootThenLeaf`). -/
theorem tableFactsKept_storeRootThenLeaf {st st' : SystemState} {rootId : SeLe4n.ObjId}
    {r r' : VSpaceRoot} {v : SeLe4n.VAddr} {d x : UInt64}
    (hObjInv : st.objects.invExt) (hR : st.objects[rootId]? = some (.vspaceRoot r))
    (hT : r'.tables = r.tables) (hB : r'.tableBase = r.tableBase)
    (hE : r'.topEntries = r.topEntries)
    (hOther : ∀ w, w ≠ v → r'.mappings[w]? = r.mappings[w]? ∧
      r'.mappingEpochs[w]? = r.mappingEpochs[w]?)
    (hD : mappingDescriptorWord r' v = d)
    (hAl : leafStepFacts r r' v x)
    (h : storeThenWriteEntry rootId (.vspaceRoot r') rootId 4 (leafEntryIndex v) d x st =
      .ok ((), st')) :
    tableFactsKept st st' ∧ st'.objects.invExt := by
  obtain ⟨st1, hS, hW⟩ := storeThenWriteEntry_ok h
  have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hS
  have hO1 := storeObject_objects_eq _ _ _ _ hObjInv hS
  have hN1 : ∀ k, k ≠ rootId → st1.objects[k]? = st.objects[k]? := fun k hk =>
    storeObject_objects_ne _ _ _ _ _ hk hObjInv hS
  have hRoot1 : ∀ (id : SeLe4n.ObjId) (R' : VSpaceRoot), st1.objects[id]? = some (.vspaceRoot R') →
      ∃ R, st.objects[id]? = some (.vspaceRoot R) ∧ R'.tables = R.tables ∧
        R'.tableBase = R.tableBase ∧ R'.topEntries = R.topEntries := by
    intro id R' hR'
    by_cases hid : id = rootId
    · subst hid; rw [hO1] at hR'; cases hR'; exact ⟨r, hR, hT, hB, hE⟩
    · exact ⟨R', by rw [← hN1 id hid]; exact hR', rfl, rfl, rfl⟩
  have hTab1 : ∀ (id : SeLe4n.ObjId) (t : PageTableObject),
      st1.objects[id]? = some (.pageTable t) ↔ st.objects[id]? = some (.pageTable t) := by
    intro id t
    by_cases hid : id = rootId
    · subst hid; rw [hO1, hR]; constructor <;> (intro e; cases e)
    · rw [hN1 id hid]
  refine ⟨fun hRefs hA => ?_, writeSlotEntry_preserves_objects_invExt hI1 hW⟩
  have hRefs1 : tableRefsRecorded st1 := by
    intro x X s hx hs
    obtain ⟨X0, hx0, hT0, -, -⟩ := hRoot1 x X hx
    obtain ⟨pt, hpt, hi⟩ := hRefs x X0 s hx0 (hT0 ▸ hs)
    exact ⟨pt, (hTab1 _ pt).2 hpt, hi⟩
  have hLink1 : tableLinkEntriesAgree st1 :=
    tableLinkEntriesAgree_of_frame hA.1 hRoot1
      (fun x t' ht' => ⟨t', (hTab1 x t').1 ht', rfl, fun h => h⟩)
      (fun _ _ s _ _ => by rw [getPageTable?_eq_of_iff (hTab1 s.table)])
  exact ⟨tableRefsRecorded_writeSlotEntry hI1 hRefs1 hW,
    tableLinkEntriesAgree_writeSlotEntry_leaf hI1 hRefs1 hLink1 hW,
    leafEntriesAgree_storeRootThenLeaf hObjInv hRefs hA.1 hA.2 hR hT hB hOther hD
      (fun hb => hAl (hA.2 rootId r hR hb).1 (hA.2 rootId r hR hb).2.1) h⟩

/-- Every root of a well-formed teardown state has well-formed translations. -/
theorem teardownWellFormed.mappingsWellFormed {st : SystemState} (hW : teardownWellFormed st) :
    vspaceMappingsWellFormed st :=
  hW.2.2.2.2.2.2.2.2

/-- **What an unmap leaves at the leaves**: its root keeps its slots, table
page and top level, its translation and epoch at the address are gone and every
other is as it was, and the address, mapped before, was page aligned. -/
theorem unmapPage_leafFacts {root root' : VSpaceRoot} {vaddr : SeLe4n.VAddr}
    (hK : root.mappings.invExtK) (hKE : root.mappingEpochs.invExtK)
    (hU : root.unmapPage vaddr = some root') :
    root'.tables = root.tables ∧ root'.tableBase = root.tableBase ∧
      root'.topEntries = root.topEntries ∧
      (∀ w, w ≠ vaddr → root'.mappings[w]? = root.mappings[w]? ∧
        root'.mappingEpochs[w]? = root.mappingEpochs[w]?) ∧
      mappingDescriptorWord root' vaddr = 0 ∧ leafStepFacts root root' vaddr 0 := by
  obtain ⟨e0, hHad⟩ : ∃ e0, root.mappings[vaddr]? = some e0 := by
    unfold VSpaceRoot.unmapPage at hU
    cases hL : root.mappings[vaddr]? with
    | none => rw [hL] at hU; cases hU
    | some e0 => exact ⟨e0, rfl⟩
  have hR' : root' = { root with
        mappings := root.mappings.erase vaddr,
        mappingEpochs := root.mappingEpochs.erase vaddr } := by
    unfold VSpaceRoot.unmapPage at hU
    rw [hHad] at hU; cases hU; rfl
  subst hR'
  have hM : ∀ w, ({ root with
        mappings := root.mappings.erase vaddr,
        mappingEpochs := root.mappingEpochs.erase vaddr } : VSpaceRoot).mappings[w]? =
      if vaddr == w then none else root.mappings[w]? := fun w => by
    simp only [RHTable_getElem?_eq_get?]; exact RHTable_getElem?_erase_K _ _ hK w
  have hE : ∀ w, ({ root with
        mappings := root.mappings.erase vaddr,
        mappingEpochs := root.mappingEpochs.erase vaddr } : VSpaceRoot).mappingEpochs[w]? =
      if vaddr == w then none else root.mappingEpochs[w]? := fun w => by
    simp only [RHTable_getElem?_eq_get?]; exact RHTable_getElem?_erase_K _ _ hKE w
  have hNe : ∀ w, w ≠ vaddr → (vaddr == w) = false := fun w hw =>
    Bool.eq_false_iff.mpr fun hb => hw (eq_of_beq hb).symm
  refine ⟨rfl, rfl, rfl, fun w hw => ⟨by rw [hM, hNe w hw]; rfl, by rw [hE, hNe w hw]; rfl⟩,
    mappingDescriptorWord_of_none (by rw [hM]; simp), fun hA0 hE0 => ⟨hA0 vaddr e0 hHad,
      fun w e hw => ?_, fun w n hw => ?_, mappingEpochWord_of_none (by rw [hE]; simp)⟩⟩
  · rw [hM] at hw; split at hw
    · cases hw
    · exact hA0 w e hw
  · rw [hE] at hw; split at hw
    · cases hw
    · rename_i hb
      rw [hM, if_neg hb]; exact hE0 w n hw

-- ============================================================================
-- The frame map, unmap, remap and epoch tag
-- ============================================================================

/-- **The map keeps every slot recorded and the agreement**: it adds the
root's translation at the address, then writes the page's leaf entry with the
translation's descriptor. -/
theorem vspaceMapPage_tableFactsKept {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {paddr : SeLe4n.PAddr} {perms : PagePermissions} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (hMW : vspaceMappingsWellFormed st)
    (h : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    tableFactsKept st st' ∧ st'.objects.invExt := by
  unfold vspaceMapPage at h
  cases hRes : resolveAsidRoot st asid with
  | none => rw [hRes] at h; cases h
  | some p =>
  obtain ⟨rootId, root⟩ := p
  rw [hRes] at h
  simp only at h
  obtain ⟨-, hObj, -⟩ := resolveAsidRoot_some_implies_obj st asid rootId root hRes
  have hEx : root.mappings.invExt := (hMW rootId root hObj).1.1
  split at h
  · cases h
  · split at h
    · cases h
    · cases hM : root.mapPage vaddr paddr perms with
      | none => rw [hM] at h; cases h
      | some root' =>
        rw [hM] at h
        simp only at h
        obtain ⟨hFresh, hEq⟩ := VSpaceRoot.mapPage_some_eq hM
        have hEpE : root'.mappingEpochs = root.mappingEpochs := by rw [hEq]
        have hMs : ∀ w, root'.mappings[w]? =
            if vaddr == w then some (paddr, perms) else root.mappings[w]? := fun w => by
          rw [hEq]; simp only [RHTable_getElem?_eq_get?]
          exact RHTable_getElem?_insert _ _ _ hEx w
        have hNe : ∀ w, w ≠ vaddr → (vaddr == w) = false := fun w hw =>
          Bool.eq_false_iff.mpr fun hb => hw (eq_of_beq hb).symm
        have hOther : ∀ w, w ≠ vaddr → root'.mappings[w]? = root.mappings[w]? ∧
            root'.mappingEpochs[w]? = root.mappingEpochs[w]? := fun w hw =>
          ⟨by rw [hMs, hNe w hw]; rfl, by rw [hEpE]⟩
        have hD : mappingDescriptorWord root' vaddr = userPageDescriptorValue paddr perms := by
          unfold mappingDescriptorWord
          rw [VSpaceRoot.lookup_mapPage_eq root root' vaddr paddr perms hEx hM]
        have hVA := VSpaceRoot.mapPage_vaddrAligned hM
        have hInv0 : (recordPhysicalWrites st (mappingStore? st root' vaddr).toList).objects.invExt := by
          rw [recordPhysicalWrites_objects]; exact hObjInv
        obtain ⟨k, hI⟩ := tableFactsKept_storeRootThenLeaf hInv0
          (by rw [recordPhysicalWrites_objects]; exact hObj) (by rw [hEq]) (by rw [hEq])
          (by rw [hEq]) hOther hD
          (fun hA0 hE0 => ⟨hVA, fun w e hw => by
            by_cases hwv : w = vaddr
            · rw [hwv]; exact hVA
            · rw [(hOther w hwv).1] at hw; exact hA0 w e hw,
            fun w n hw => by
              rw [hEpE] at hw
              by_cases hwv : w = vaddr
              · subst hwv; exact ⟨(paddr, perms), by rw [hMs]; simp⟩
              · rw [(hOther w hwv).1]; exact hE0 w n hw,
            mappingEpochWord_of_none (by
              rw [hEpE]
              cases hn : root.mappingEpochs[vaddr]? with
              | none => rfl
              | some n =>
                obtain ⟨e, he⟩ := hE0 vaddr n hn
                rw [hFresh] at he; cases he)⟩) h
        exact ⟨(tableFactsKept_of_objects (recordPhysicalWrites_objects _ _)).trans k, hI⟩

/-- **The map keeps the table entries agreeing with the table links and the
translations.** -/
theorem vspaceMapPage_preserves_tableEntriesAgree {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {paddr : SeLe4n.PAddr} {perms : PagePermissions} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (hMW : vspaceMappingsWellFormed st)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) : tableEntriesAgree st' :=
  ((vspaceMapPage_tableFactsKept hObjInv hMW h).1 hRefs hA).2

/-- **The unmap keeps every slot recorded and the agreement**: it removes a
translation and its epoch, then writes the page's leaf entry invalid. -/
theorem vspaceUnmapPage_tableFactsKept {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hMW : vspaceMappingsWellFormed st)
    (h : vspaceUnmapPage asid vaddr st = .ok ((), st')) :
    tableFactsKept st st' ∧ st'.objects.invExt := by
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
    simp only at h
    obtain ⟨h1, h2, h3, hOther, hD, hAl⟩ := unmapPage_leafFacts (hMW rootId root hObj).1
      (hMW rootId root hObj).2 hU
    have hInv0 : (recordPhysicalWrites st (mappingStore? st root' vaddr).toList).objects.invExt := by
      rw [recordPhysicalWrites_objects]; exact hObjInv
    obtain ⟨k, hI⟩ := tableFactsKept_storeRootThenLeaf hInv0
      (by rw [recordPhysicalWrites_objects]; exact hObj) h1 h2 h3 hOther hD hAl h
    exact ⟨(tableFactsKept_of_objects (recordPhysicalWrites_objects _ _)).trans k, hI⟩

/-- **The unmap keeps the table entries agreeing with the table links and the
translations.** -/
theorem vspaceUnmapPage_preserves_tableEntriesAgree {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hMW : vspaceMappingsWellFormed st)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : vspaceUnmapPage asid vaddr st = .ok ((), st')) : tableEntriesAgree st' :=
  ((vspaceUnmapPage_tableFactsKept hObjInv hMW h).1 hRefs hA).2

/-- **The roots the ASID resolves to map the address**: what the epoch tag
reads, which the map before it leaves (`vspaceMapPage_resolveAsidRoot_mapped`),
with a well-formed epoch table. -/
def asidRootMaps (st : SystemState) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) : Prop :=
  ∀ rootId root, resolveAsidRoot st asid = some (rootId, root) →
    (∃ e, root.mappings[vaddr]? = some e) ∧ root.mappingEpochs.invExt

/-- WS-SX SX53.3 part 3.5.4: **the epoch tag keeps every slot recorded and the
agreement** where the root its ASID resolves to maps the address: it stores the
root with the epoch beside the translation, then writes the page's leaf entry
with the translation's descriptor and the epoch (the one entry the leaf clause
reads at that address), then the frame. -/
theorem tagFrameMapping_tableFactsKept {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {frameId : SeLe4n.ObjId} {perms : PagePermissions} {st st' : SystemState} {e : Nat}
    (hObjInv : st.objects.invExt) (hMapped : asidRootMaps st asid vaddr)
    (h : tagFrameMapping asid vaddr frameId perms st = .ok (e, st')) :
    tableFactsKept st st' ∧ st'.objects.invExt := by
  obtain ⟨f, rootId, root, st1, stW, hRes, hObj, -, -, -, h1, hW, h2, -, hIW, hFW⟩ :=
    tagFrameMapping_ok_objects asid vaddr frameId hObjInv h
  obtain ⟨⟨m, hm⟩, hEI⟩ := hMapped rootId root hRes
  have hEp : ∀ w, ({ root with mappingEpochs := root.mappingEpochs.insert vaddr f.mapEpoch } :
      VSpaceRoot).mappingEpochs[w]? = if vaddr == w then some f.mapEpoch else root.mappingEpochs[w]? :=
    fun w => by simp only [RHTable_getElem?_eq_get?]; exact RHTable_getElem?_insert _ _ _ hEI w
  have hNe : ∀ w, w ≠ vaddr → (vaddr == w) = false := fun w hw =>
    Bool.eq_false_iff.mpr fun hb => hw (eq_of_beq hb).symm
  have hSW : storeThenWriteEntry rootId
      (.vspaceRoot { root with mappingEpochs := root.mappingEpochs.insert vaddr f.mapEpoch })
      rootId 4 (leafEntryIndex vaddr) (mappingDescriptorWord root vaddr) f.mapEpoch.toUInt64 st =
      .ok ((), stW) := by
    unfold storeThenWriteEntry; rw [h1]; exact hW
  obtain ⟨k1, -⟩ := tableFactsKept_storeRootThenLeaf
    (r' := { root with mappingEpochs := root.mappingEpochs.insert vaddr f.mapEpoch })
    (d := mappingDescriptorWord root vaddr) hObjInv hObj rfl rfl rfl
    (fun w hw => ⟨rfl, by rw [hEp, hNe w hw]; rfl⟩)
    (mappingDescriptorWord_congr (r := root) rfl)
    (fun hA0 hE0 => ⟨hA0 vaddr m hm, hA0, fun w n hw => by
      rw [hEp] at hw
      by_cases hwv : w = vaddr
      · rw [hwv]; exact ⟨m, hm⟩
      · rw [hNe w hwv] at hw; exact hE0 w n hw,
      mappingEpochWord_of_some (by rw [hEp]; simp)⟩) hSW
  exact ⟨k1.trans (tableFactsKept.of_tableLinksKept (tableLinksKept_store hIW
      (fun pt e => by rw [hFW] at e; cases e) (fun _ e => by cases e) (fun _ e => by cases e) h2)),
    storeObject_preserves_objects_invExt _ _ _ _ hIW h2⟩

/-- **The epoch tag keeps the table entries agreeing with the table links and
the translations** where the root its ASID resolves to maps the address. -/
theorem tagFrameMapping_preserves_tableEntriesAgree {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {frameId : SeLe4n.ObjId} {perms : PagePermissions} {st st' : SystemState} {e : Nat}
    (hObjInv : st.objects.invExt) (hMapped : asidRootMaps st asid vaddr)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : tagFrameMapping asid vaddr frameId perms st = .ok (e, st')) : tableEntriesAgree st' :=
  ((tagFrameMapping_tableFactsKept hObjInv hMapped h).1 hRefs hA).2

/-- **The live frame map keeps every slot recorded and the agreement**: the
map, the epoch tag and the capability's record. -/
theorem vspaceMapFromFrameCap_tableFactsKept (tid : SeLe4n.ThreadId)
    (ec : Concurrency.CoreId) (args : Architecture.SyscallArgDecode.VSpaceMapArgs)
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hMW : vspaceMappingsWellFormed st)
    (h : vspaceMapFromFrameCap tid ec args st = .ok ((), st')) : tableFactsKept st st' := by
  obtain ⟨frameSlot, frameCap, frame, st1, -, -, -, -, -, hMap, epoch, st2, hT, hRec⟩ :=
    vspaceMapFromFrameCap_ok tid ec args st st' h
  obtain ⟨stB, hB, hO1⟩ :=
    vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_objects _ _ _ _ _ st st1 hMap
  obtain ⟨kB, hIB⟩ := vspaceMapPage_tableFactsKept hObjInv hMW hB
  have k1 := kB.trans (tableFactsKept_of_objects hO1)
  have hI1 : st1.objects.invExt := hO1 ▸ hIB
  obtain ⟨rid0, root0, root', hRes0, hMp, hResB⟩ :=
    vspaceMapPage_resolveAsidRoot_mapped st stB _ _ _ _ hObjInv hB
  obtain ⟨-, rfl⟩ := VSpaceRoot.mapPage_some_eq hMp
  obtain ⟨-, hObj0, -⟩ := resolveAsidRoot_some_implies_obj st _ rid0 root0 hRes0
  have hWF0 := hMW rid0 root0 hObj0
  have hP : st1.asidPools = stB.asidPools := by
    rw [vspaceMapPageCheckedWithShootdownFromStatePerCore_asidPools _ _ _ _ _ hMap,
      vspaceMapPage_asidPools _ _ _ _ hB]
  have hRes1 : resolveAsidRoot st1 args.asid = resolveAsidRoot stB args.asid := by
    unfold resolveAsidRoot
    have hG : ∀ oid, st1.getVSpaceRoot? oid = stB.getVSpaceRoot? oid := fun oid => by
      unfold SystemState.getVSpaceRoot?; rw [hO1]
    simp only [hG, SystemState.asidLookup_of_objects_eq hP hO1]
  have hMapped : asidRootMaps st1 args.asid args.vaddr := fun rid r hr => by
    rw [hRes1, hResB] at hr
    cases hr
    refine ⟨⟨(frame.base, args.perms), ?_⟩, hWF0.2.1⟩
    simp only [RHTable_getElem?_eq_get?]
    rw [RHTable_getElem?_insert _ _ _ hWF0.1.1]; simp
  obtain ⟨k2, hI2⟩ := tagFrameMapping_tableFactsKept hI1 hMapped hT
  obtain ⟨cn, cap, hCn, -, h3⟩ := cspaceRecordFrameMapping_ok_decompose _ _ st2 st' hRec
  have hCno := (SystemState.getCNode?_eq_some_iff _ _ cn).1 hCn
  exact (k1.trans k2).trans (tableFactsKept.of_tableLinksKept
    (tableLinksKept_store hI2 (fun pt e => by rw [hCno] at e; cases e)
      (fun _ e => by cases e) (fun _ e => by cases e) h3))

/-- **The live frame map keeps the table entries agreeing with the table links
and the translations.** -/
theorem vspaceMapFromFrameCap_preserves_tableEntriesAgree (tid : SeLe4n.ThreadId)
    (ec : Concurrency.CoreId) (args : Architecture.SyscallArgDecode.VSpaceMapArgs)
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hMW : vspaceMappingsWellFormed st)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : vspaceMapFromFrameCap tid ec args st = .ok ((), st')) : tableEntriesAgree st' :=
  (vspaceMapFromFrameCap_tableFactsKept tid ec args hObjInv hMW h hRefs hA).2

/-- **The live `.vspaceUnmap` arm keeps every slot recorded and the
agreement**: its objects are the unmap's. -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_tableFactsKept
    (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hMW : vspaceMappingsWellFormed st)
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) : tableFactsKept st st' := by
  obtain ⟨stU, hU, hO⟩ := vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_objects ec asid vaddr
    st st' h
  exact (vspaceUnmapPage_tableFactsKept hObjInv hMW hU).1.trans (tableFactsKept_of_objects hO)

/-- **The live `.vspaceUnmap` arm keeps the table entries agreeing with the
table links and the translations.** -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_tableEntriesAgree
    (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hMW : vspaceMappingsWellFormed st)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) : tableEntriesAgree st' :=
  (vspaceUnmapPageWithShootdownAndIcacheBroadcast_tableFactsKept ec asid vaddr hObjInv hMW h
    hRefs hA).2

/-- **The live `.vspaceMap` arm, map or remap, keeps the table entries agreeing
with the table links**: a remap is the unmap of the address the frame
capability records, then a fresh map. -/
theorem vspaceMapOrRemapFromFrameCap_preserves_tableEntriesAgree {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {args : Architecture.SyscallArgDecode.VSpaceMapArgs}
    {st st' : SystemState} (hW : teardownWellFormed st) (hRefs : tableRefsRecorded st)
    (hA : tableEntriesAgree st)
    (h : vspaceMapOrRemapFromFrameCap tid ec args st = .ok ((), st')) : tableEntriesAgree st' := by
  rcases vspaceMapOrRemapFromFrameCap_cases h with hM | ⟨st0, hU, hM⟩
  · exact (vspaceMapFromFrameCap_tableFactsKept tid ec args hW.1 hW.mappingsWellFormed hM hRefs hA).2
  · have hW0 := vspaceUnmap_preserves_teardownWellFormed hW hU
    exact ((vspaceUnmapPageWithShootdownAndIcacheBroadcast_tableFactsKept ec _ _ hW.1
      hW.mappingsWellFormed hU).trans
      (vspaceMapFromFrameCap_tableFactsKept tid ec args hW0.1 hW0.mappingsWellFormed hM) hRefs hA).2

/-- **One page's unmap, as the teardown runs it, keeps every slot recorded and
the agreement.** -/
theorem unmapPageState_tableFactsKept (ec : Concurrency.CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (st : SystemState) (hW : teardownWellFormed st) :
    tableFactsKept st (unmapPageState ec asid vaddr st) := by
  cases hR : Architecture.resolveAsidRoot st asid with
  | none => unfold unmapPageState; rw [hR]; exact tableFactsKept.refl st
  | some p =>
  obtain ⟨rid, r⟩ := p
  cases hU : r.unmapPage vaddr with
  | none => unfold unmapPageState; rw [hR]; simp only [hU]; exact tableFactsKept.refl st
  | some r' =>
  obtain ⟨hO, -⟩ := unmapPageState_tables (ec := ec) hR hU
  obtain ⟨-, hObj, -⟩ := Architecture.resolveAsidRoot_some_implies_obj st asid rid r hR
  obtain ⟨h1, h2, h3, hOther, hD, hAl⟩ := unmapPage_leafFacts (hW.mappingsWellFormed rid r hObj).1
    (hW.mappingsWellFormed rid r hObj).2 hU
  have hInv0 : (Architecture.recordPhysicalWrites st
      (Architecture.mappingStore? st r' vaddr).toList).objects.invExt := by
    rw [Architecture.recordPhysicalWrites_objects]; exact hW.1
  have hS := storeObject_eq_storeObjectState rid (.vspaceRoot r')
    (Architecture.recordPhysicalWrites st (Architecture.mappingStore? st r' vaddr).toList)
  obtain ⟨k, -⟩ := tableFactsKept_storeRootThenLeaf hInv0
    (by rw [Architecture.recordPhysicalWrites_objects]; exact hObj) h1 h2 h3 hOther hD hAl
    (storeThenWriteEntry_of_store (rootId := rid) (level := 4)
      (index := Architecture.leafEntryIndex vaddr) (d := 0) (e := 0) hS)
  exact ((tableFactsKept_of_objects (Architecture.recordPhysicalWrites_objects _ _)).trans k).trans
    (tableFactsKept_of_objects hO)

/-- **The live pages' unmap keeps every slot recorded and the agreement.** -/
theorem unmapLivePagesState_tableFactsKept (ec : Concurrency.CoreId) :
    ∀ (ps : List MappedPage) (st : SystemState), teardownWellFormed st →
      tableFactsKept st (unmapLivePagesState ec ps st)
  | [], st, _ => tableFactsKept.refl st
  | p :: rest, st, hW => by
    unfold unmapLivePagesState
    split
    · next hL =>
      obtain ⟨rid, r, r', hR, hU⟩ := mappedPageLive_unmapPage hL
      obtain ⟨hW1, -, -⟩ := unmapPageState_wellFormed (ec := ec) hW hR hU
      exact (unmapPageState_tableFactsKept ec p.asid p.vaddr st hW).trans
        (unmapLivePagesState_tableFactsKept ec rest _ hW1)
    · exact unmapLivePagesState_tableFactsKept ec rest st hW

-- ============================================================================
-- The retype
-- ============================================================================

/-- **A store at an id no object held, of a root with no slot, every top
entry invalid and no translation, of a table installed nowhere with every entry invalid, or of
anything else, keeps the agreement**: no slot names the id, since every slot
names a page table. -/
theorem tableEntriesAgree_storeFresh {st st' : SystemState} {oid : SeLe4n.ObjId}
    {obj : KernelObject} (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hA : tableEntriesAgree st) (hNone : st.objects[oid]? = none)
    (hRoot : ∀ r, obj = .vspaceRoot r → r.tables = [] ∧ (∀ j, r.topEntries.entryIs j 0 0) ∧
      (∀ v : SeLe4n.VAddr, r.mappings[v]? = none) ∧ ∀ v : SeLe4n.VAddr, r.mappingEpochs[v]? = none)
    (hTab : ∀ t, obj = .pageTable t → t.installedIn = none ∧ ∀ j, t.entries.entryIs j 0 0)
    (hStore : storeObject oid obj st = .ok ((), st')) : tableEntriesAgree st' := by
  have hEq := storeObject_objects_eq _ _ _ _ hObjInv hStore
  have hNe : ∀ k, k ≠ oid → st'.objects[k]? = st.objects[k]? := fun k hk =>
    storeObject_objects_ne _ _ _ _ _ hk hObjInv hStore
  have hSlotNe : ∀ (k : SeLe4n.ObjId) (r : VSpaceRoot), st.objects[k]? = some (.vspaceRoot r) →
      ∀ s ∈ r.tables, s.table ≠ oid := fun k r hr s hs e => by
    obtain ⟨pt, hpt, -⟩ := hRefs k r s hr hs
    rw [e, hNone] at hpt; cases hpt
  have hGet : ∀ x, x ≠ oid → st'.getPageTable? x = st.getPageTable? x := fun x hx => by
    unfold SystemState.getPageTable?; rw [hNe x hx]
  obtain ⟨⟨hR, hC⟩, hL⟩ := hA
  refine ⟨⟨fun rootId r hr hBase => ?_, fun id t ht hI j => ?_⟩, fun rootId r hr => ?_⟩
  · by_cases hk : rootId = oid
    · subst hk
      rw [hEq] at hr
      obtain ⟨hT, hE, -⟩ := hRoot r (Option.some.inj hr)
      have hW : ∀ l i, slotEntryWords st' r l i = (0, 0) := fun l i => by
        unfold slotEntryWords VSpaceRoot.slotAt?; rw [hT]; rfl
      refine ⟨by unfold VSpaceRoot.slotsTree; simp [hT], fun j _ => by rw [hW]; exact hE j,
        fun s hs => by rw [hT] at hs; cases hs⟩
    · rw [hNe rootId hk] at hr
      have hW : ∀ l i, slotEntryWords st' r l i = slotEntryWords st r l i := fun l i =>
        slotEntryWords_congr (fun s hs => by rw [hGet s.table (hSlotNe _ r hr s hs)]) l i
      obtain ⟨h0, h1, h2⟩ := hR rootId r hr hBase
      refine ⟨h0, fun j hj => by rw [hW]; exact h1 j hj, fun s hs hl t ht j hj => ?_⟩
      rw [hW]
      exact h2 s hs hl t (by rw [← hNe s.table (hSlotNe _ r hr s hs)]; exact ht) j hj
  · by_cases hk : id = oid
    · subst hk
      rw [hEq] at ht
      exact (hTab t (Option.some.inj ht)).2 j
    · rw [hNe id hk] at ht
      exact hC id t ht hI j
  · by_cases hk : rootId = oid
    · subst hk
      rw [hEq] at hr
      obtain ⟨hT, -, hM, hME⟩ := hRoot r (Option.some.inj hr)
      intro _
      refine ⟨fun v e hv => (by rw [hM v] at hv; cases hv),
        fun v n hv => (by rw [hME v] at hv; cases hv), fun s hs => ?_⟩
      rw [hT] at hs; cases hs
    · rw [hNe rootId hk] at hr
      exact leavesAgree_of_tablesKept (hL rootId r hr)
        (fun s hs _ t' ht' => by rw [← hNe s.table (hSlotNe _ r hr s hs)]; exact ht')

/-- **A store over no root and no page table, of neither, keeps the
agreement.** -/
theorem tableEntriesAgree_storeOther {st st' : SystemState} {oid : SeLe4n.ObjId}
    {obj : KernelObject} (hObjInv : st.objects.invExt) (hA : tableEntriesAgree st)
    (hOld : ∀ pt, st.objects[oid]? ≠ some (.pageTable pt))
    (hNewT : ∀ pt, obj ≠ .pageTable pt) (hNewR : ∀ r, obj ≠ .vspaceRoot r)
    (hStore : storeObject oid obj st = .ok ((), st')) : tableEntriesAgree st' :=
  tableEntriesAgree_of_tableLinksKept
    (tableLinksKept_store hObjInv hOld hNewT (fun r e => absurd e (hNewR r)) hStore) hA

/-- **The carve keeps the table entries agreeing with the table links**: its
untyped's watermark, its child at an id no object held (a root with no slot and
a fresh top level, or a clear table), the free index and the capability insert
in CNodes, the scrub of memory alone, and the derivation edge's link words. -/
theorem untypedRetypeObject_preserves_tableEntriesAgree {src dst : CSpaceAddr}
    {childId : SeLe4n.ObjId} {req : CarveRequest} {st st' : SystemState}
    (hInv : st.objects.invExt) (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (hIdFresh : carveIdFresh st src childId)
    (h : untypedRetypeObject src childId dst req st = .ok ((), st')) : tableEntriesAgree st' := by
  obtain ⟨utCap, untypedId, ut, st1, st2, _, _, _, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hInv hIdFresh h
  have hFresh := untypedStage_childId_fresh src untypedId childId _ _ st st1 hRt
  obtain ⟨ut₀, ut', cap, stUt, _, stCh, cn, hUt, _, _, _, _, _, _, _, _, _, hStUt, hStCh, hOCh,
    hStIdx⟩ := untypedStage_ok_stores st st1 src untypedId childId _ _ hInv hRt
  have hNe : childId ≠ untypedId := by
    intro h; rw [h, hUt] at hFresh; simp at hFresh
  have hChildNone : stUt.objects[childId]? = none := by
    rw [storeObject_objects_ne _ _ _ _ _ hNe hInv hStUt]
    cases h : st.objects[childId]? with
    | none => rfl
    | some _ => rw [h] at hFresh; simp at hFresh
  have hInvUt := storeObject_preserves_objects_invExt _ _ _ _ hInv hStUt
  have hInvCh := storeObject_preserves_objects_invExt _ _ _ _ hInvUt hStCh
  have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hInvCh hStIdx
  have hRefsUt := tableRefsRecorded_store hRefs hInv (fun pt e => by rw [hUt] at e; cases e)
    (fun r hr => by cases hr) hStUt
  have a1 := tableEntriesAgree_storeOther hInv hA (fun pt e => by rw [hUt] at e; cases e)
    (fun _ e => by cases e) (fun _ e => by cases e) hStUt
  have a2 := tableEntriesAgree_storeFresh hInvUt hRefsUt a1 hChildNone
    (fun r hr => by
      cases req <;> simp only [CarveRequest.object, KernelObject.vspaceRoot.injEq,
        reduceCtorEq] at hr
      subst hr
      refine ⟨rfl, fun j => TableEntries.fresh_entryIs () j, fun v => ?_, fun v => ?_⟩
      · simp only [untypedNextVSpaceRoot, RHTable_getElem?_eq_get?]
        exact RobinHood.RHTable.getElem?_empty _ _ v
      · simp only [untypedNextVSpaceRoot, RHTable_getElem?_eq_get?]
        exact RobinHood.RHTable.getElem?_empty _ _ v)
    (fun t ht => CarveRequest.object_pageTable_clear ht) hStCh
  have a3 := tableEntriesAgree_storeOther hInvCh a2 (fun pt e => by rw [hOCh] at e; cases e)
    (fun _ e => by cases e) (fun _ e => by cases e) hStIdx
  have hZ := CarveRequest.scrub_objects st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap)) req
  have hInvZ : (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).objects.invExt := by
    rw [hZ]; exact hInv1
  have aZ := tableEntriesAgree_of_tableLinksKept (tableLinksKept_of_objects hZ) a3
  obtain ⟨cnI, hCn, _, _, hS⟩ := cspaceInsertSlot_ok_decompose _ _ dst _ hIns
  have hCnO := (SystemState.getCNode?_eq_some_iff _ _ cnI).mp hCn
  have a4 := tableEntriesAgree_storeOther hInvZ aZ (fun pt e => by rw [hCnO] at e; cases e)
    (fun _ e => by cases e) (fun _ e => by cases e) hS
  have hInv2 := storeObject_preserves_objects_invExt _ _ _ _ hInvZ hS
  exact tableEntriesAgree_of_tableLinksKept
    (tableLinksKept_of_agree (SystemState.cdtAddChild_agreeObjects hInv2 src dst .retype).1) a4

/-- **The live `.untypedRetype` arm keeps the table entries agreeing with the
table links.** -/
theorem untypedRetypeFromCap_preserves_tableEntriesAgree {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {srcAddr : SeLe4n.CPtr} {root? : Option SeLe4n.CPtr}
    {args? : Except KernelError SeLe4n.Kernel.Architecture.SyscallArgDecode.UntypedRetypeArgs}
    {st st' : SystemState} (hReady : st.retypeReady) (hInv : st.objects.invExt)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : untypedRetypeFromCap tid ec srcAddr root? args? st = .ok ((), st')) :
    tableEntriesAgree st' :=
  ((untypedRetypeFromCap_chain hReady h).preserves
    (P := fun s => s.objects.invExt ∧ tableRefsRecorded s ∧ tableEntriesAgree s)
    (fun hP hF hS => ⟨untypedRetypeObject_preserves_objects_invExt hP.1 hF hS,
      (untypedRetypeObject_preserves_coverage hP.1 hF hS).2 hP.2.1,
      untypedRetypeObject_preserves_tableEntriesAgree hP.1 hP.2.1 hP.2.2 hF hS⟩)
    (fun _ hP => hP) ⟨hInv, hRefs, hA⟩).2.2

-- ============================================================================
-- The delete
-- ============================================================================

/-- **The slot delete keeps every table link**: it writes a CNode or a thread
where one stands, then derivation links. -/
theorem cspaceDeleteSlot_tableLinksKept {addr : CSpaceAddr} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (h : cspaceDeleteSlot addr st = .ok ((), st')) :
    tableLinksKept st st' := by
  obtain ⟨stC, hC, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st' h
  obtain ⟨o, hO, hH, hS⟩ := cspaceDeleteSlotCore_ok hC
  have hNR : ∀ r, o.removeSlotCap addr.slot ≠ .vspaceRoot r := by
    intro r h; cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.removeSlotCap]
  have hNP : ∀ pt, o.removeSlotCap addr.slot ≠ .pageTable pt := by
    intro pt h; cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.removeSlotCap]
  have k1 := tableLinksKept_store hObjInv
    (fun pt e => by rw [hO] at e; cases e; simp [KernelObject.holdsSlots] at hH)
    hNP (fun r hr => absurd hr (hNR r)) hS
  have hInvC := storeObject_preserves_objects_invExt st _ _ _ hObjInv hS
  exact k1.trans (tableLinksKept_of_agree ((spliceDeletedCdtNode_reach stC addr).agree hInvC))

/-- **The finalisation keeps the table entries agreeing with the table links**:
its detach (`detachPageTablesState_orphaned_preserves_tableEntriesAgree`), then
its unmap pass, which keeps every slot recorded and the agreement. -/
theorem finaliseDestroyedCapabilities_preserves_tableEntriesAgree (ec : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) {st st' : SystemState}
    (hW : teardownWellFormed st) (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    tableEntriesAgree st' := by
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  unfold finaliseDestroyedCapabilitiesState
  obtain ⟨hW1, -, -⟩ := detachPageTablesState_wellFormed (pageTablesOrphaned named st) st hW
  obtain ⟨hA1, hR1⟩ := detachPageTablesState_orphaned_preserves_tableEntriesAgree named hW hRefs hA
  exact (unmapLivePagesState_tableFactsKept ec _ _ hW1 hR1 hA1).2

/-- **The retire keeps the table entries agreeing with the table links when no
slot names what it retires**: an interrupt node's retire writes no object; the
release and the finalisation write no root and no page table; the object retire
leaves every root and table it does not erase as it was, and erases a page
table only at its target; a root it erases takes its slots with it. -/
theorem retireFinalisedObject_preserves_tableEntriesAgree (ec : Concurrency.CoreId)
    (target recorder : Nat) (st : SystemState) (hInv : st.objects.invExt)
    (hX : retireTargetsIrqNode target = false → target ≠ 0 →
      ∀ (r : SeLe4n.ObjId) (R : VSpaceRoot) (s : PageTableSlot),
        st.objects[r]? = some (.vspaceRoot R) → s ∈ R.tables →
        s.table ≠ SeLe4n.ObjId.ofNat (target - 1))
    (hA : tableEntriesAgree st) : tableEntriesAgree (retireFinalisedObject ec target recorder st) := by
  rcases retireFinalisedObject_cases ec target recorder st with ⟨-, hR⟩ | ⟨hIrq, hR⟩ <;> rw [hR]
  · exact tableEntriesAgree_of_tableLinksKept (tableLinksKept_of_objects (retireIrqNode_objects _ _)) hA
  have hFr := finaliseReleased_frame target st hInv
  generalize finaliseFinalObject target (releaseFinalRegistration target st) = sf at hFr ⊢
  have hAf := tableEntriesAgree_of_tableLinksKept (tableLinksKept_of_finaliseWriteAny hFr.write) hA
  have hBack : ∀ (oid : SeLe4n.ObjId) (o : KernelObject),
      (retireFinalObject ec target recorder sf).objects[oid]? = some o →
      (∀ U, o ≠ .untyped U) → (∀ p, o ≠ .asidPool p) → sf.objects[oid]? = some o :=
    fun _ _ h hU hP => retireFinalObject_back ec target recorder sf hFr.invExt h hU hP
  refine tableEntriesAgree_of_frame hAf
    (fun _ r' hr' => ⟨r', hBack _ _ hr' (fun _ e => by cases e) (fun _ e => by cases e), rfl, rfl, rfl,
      rfl, rfl⟩)
    (fun _ t' ht' => ⟨t', hBack _ _ ht' (fun _ e => by cases e) (fun _ e => by cases e), rfl,
      fun h => h⟩) ?_
  intro r R s hr hs
  have hr0 := hBack _ _ hr (fun _ e => by cases e) (fun _ e => by cases e)
  have hrst : st.objects[r]? = some (.vspaceRoot R) := (hFr.write.roots_iff r R).1 hr0
  rw [getPageTable?_eq_of_iff fun t => ⟨fun hp => hBack _ _ hp (fun _ e => by cases e)
    (fun _ e => by cases e), fun hpf => ?_⟩]
  by_cases h0 : target = 0
  · subst h0; rw [retireFinalObject_zero]; exact hpf
  rcases (retireFinalObject_frame ec target recorder sf hFr.invExt).2.2.2.2 s.table with
    e | ⟨hx, -, -⟩ | ⟨U, U', -, hU, -, -⟩ | ⟨_, p, -, -, -, -, hp, -, -⟩
  · rw [e]; exact hpf
  · exact absurd hx (hX hIrq h0 r R s hrst hs)
  · rw [hpf] at hU; cases hU
  · rw [hpf] at hp; cases hp

/-- **`.cspaceDelete` keeps the table entries agreeing with the table links**:
the slot delete writes a CNode or a thread, the finalisation detaches the
tables the destroyed capability named and unmaps the pages, and the retire
erases a page table only where no slot names it
(`finaliseDestroyedCapabilities_retireUnnamed`). -/
theorem cspaceDeleteSlotFinalising_preserves_tableEntriesAgree (ec : Concurrency.CoreId)
    (addr : CSpaceAddr) {st st' : SystemState} (hW : teardownWellFormed st)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) : tableEntriesAgree st' := by
  obtain ⟨st1, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' h
  obtain ⟨-, k1T, -⟩ := cspaceDeleteSlot_coverage hW.1 hD
  have hW1 := cspaceDeleteSlot_preserves_teardownWellFormed hW hD
  have hA1 := tableEntriesAgree_of_tableLinksKept (cspaceDeleteSlot_tableLinksKept hW.1 hD) hA
  have hA2 := finaliseDestroyedCapabilities_preserves_tableEntriesAgree ec _ _ hW1 (k1T hRefs) hA1 hF
  obtain ⟨hI2, -, -⟩ := finaliseDestroyedCapabilities_ok_frame ec _ _ st1 st2 hW1.1 hF
  exact retireFinalisedObject_preserves_tableEntriesAgree ec _ _ st2 hI2
    (finaliseDestroyedCapabilities_retireUnnamed ec addr hW hRefs hD hF) hA2

/-- What the delete loops carry: the teardown's well-formedness, every slot's
table recorded, and the agreement. -/
private def tableEntriesCarried (s : SystemState) : Prop :=
  teardownWellFormed s ∧ tableRefsRecorded s ∧ tableEntriesAgree s

private theorem tableEntriesCarried_delete (ec : Concurrency.CoreId) (c : CSpaceAddr)
    (s s' : SystemState) (hQ : tableEntriesCarried s)
    (hD : cspaceDeleteSlotFinalising ec c s = .ok ((), s')) : tableEntriesCarried s' :=
  ⟨cspaceDeleteSlotFinalising_preserves_teardownWellFormed ec hQ.1 hD,
    (cspaceDeleteSlotFinalising_preserves_coverage ec c hQ.1 hD).2 hQ.2.1,
    cspaceDeleteSlotFinalising_preserves_tableEntriesAgree ec c hQ.1 hQ.2.1 hQ.2.2 hD⟩

private theorem tableEntriesCarried_finalise (target : Nat) (s : SystemState)
    (hQ : tableEntriesCarried s) : tableEntriesCarried (finaliseFinalObject target s) :=
  ⟨(finaliseFinalObject_preserves_teardownWellFormed target s hQ.1).1,
    (finaliseFinalObject_preserves_coverage target s hQ.1.1).2 hQ.2.1,
    tableEntriesAgree_of_tableLinksKept
      (tableLinksKept_of_finaliseWriteAny (finaliseFinalObject_frame target s hQ.1.1).write) hQ.2.2⟩

/-- **The zombie delete keeps the table entries agreeing with the table
links**: each of its steps is a finalising delete or an object's
finalisation. -/
theorem cspaceDeleteSlotZombie_preserves_tableEntriesAgree (ec : Concurrency.CoreId)
    (addr : CSpaceAddr) {st st' : SystemState} (hW : teardownWellFormed st)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : cspaceDeleteSlotZombie ec addr st = .ok ((), st')) : tableEntriesAgree st' :=
  (cspaceDeleteSlotZombie_closed tableEntriesCarried (tableEntriesCarried_delete ec)
    tableEntriesCarried_finalise ⟨hW, hRefs, hA⟩ h).2.2

/-- **The finalising revocation keeps the table entries agreeing with the table
links**: each of its steps is a finalising delete or an object's
finalisation. -/
theorem cspaceRevokeCdtFinalising_preserves_tableEntriesAgree (ec : Concurrency.CoreId)
    (addr : CSpaceAddr) {st st' : SystemState} (hW : teardownWellFormed st)
    (hRefs : tableRefsRecorded st) (hA : tableEntriesAgree st)
    (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) : tableEntriesAgree st' :=
  (cspaceRevokeCdtFinalising_closed tableEntriesCarried (tableEntriesCarried_delete ec)
    tableEntriesCarried_finalise ⟨hW, hRefs, hA⟩ h).2.2

end SeLe4n.Kernel
