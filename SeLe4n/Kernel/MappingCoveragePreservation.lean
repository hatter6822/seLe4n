-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.MappingRecordPreservation
import SeLe4n.Kernel.Architecture.MappingCoverage

/-!
# The kernel's steps keep every mapping's tables

WS-SX SX53.3 part 3.2: the kernel-level steps that write an address space's
translations or tables keep `Architecture.mappingsCovered`.  The live frame map
(`vspaceMapFromFrameCap`) maps only where the walk is complete — its readiness
check, seL4's `lookupPTSlot` finding the leaf table — then tags the epoch, which
the fact does not read, and records the mapping on the capability.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture

/-- **The epoch tag keeps the fact**: it writes the root's epoch table, which
the fact does not read, and the frame. -/
theorem tagFrameMapping_preserves_mappingsCovered {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {frameId : SeLe4n.ObjId} {perms : PagePermissions} {st st' : SystemState} {e : Nat}
    (hObjInv : st.objects.invExt) (hInv : mappingsCovered st)
    (h : tagFrameMapping asid vaddr frameId perms st = .ok (e, st')) : mappingsCovered st' := by
  obtain ⟨f, rootId, root, st1, -, hRes, -, h1, h2⟩ := tagFrameMapping_ok asid vaddr frameId st st' e h
  obtain ⟨-, hObj, -⟩ := Architecture.resolveAsidRoot_some_implies_obj st asid rootId root hRes
  have hC1 := mappingsCovered_store hInv hObjInv
    (fun r hr => by cases hr; exact (hInv _ _ hObj : root.mappingsCovered)) h1
  exact mappingsCovered_store hC1 (storeObject_preserves_objects_invExt _ _ _ _ hObjInv h1)
    (fun r hr => by cases hr) h2

/-- **The live frame map keeps the fact.** -/
theorem vspaceMapFromFrameCap_preserves_mappingsCovered (tid : SeLe4n.ThreadId)
    (ec : Concurrency.CoreId) (args : Architecture.SyscallArgDecode.VSpaceMapArgs)
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hInv : mappingsCovered st)
    (hExt : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st.objects[oid]? = some (.vspaceRoot root) → root.mappings.invExt)
    (h : vspaceMapFromFrameCap tid ec args st = .ok ((), st')) : mappingsCovered st' := by
  obtain ⟨frameSlot, frameCap, frame, st1, -, -, -, hReady, -, hMap, epoch, st2, hT, hRec⟩ :=
    vspaceMapFromFrameCap_ok tid ec args st st' h
  obtain ⟨stB, hB, hO1⟩ :=
    vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_objects _ _ _ _ _ st st1 hMap
  have hCB := vspaceMapPage_preserves_mappingsCovered hObjInv hInv hExt hReady hB
  have hIB : stB.objects.invExt := by
    unfold vspaceMapPage at hB
    split at hB
    · cases hB
    · split at hB
      · cases hB
      · split at hB
        · cases hB
        · split at hB
          · cases hB
          · obtain ⟨s1, hS, hWE⟩ := Architecture.storeThenWriteEntry_ok hB
            exact Architecture.writeSlotEntry_preserves_objects_invExt
              (storeObject_preserves_objects_invExt _ _ _ _
                ((recordPhysicalWrites_objects _ _).symm ▸ hObjInv) hS) hWE
  have hC1 : mappingsCovered st1 := fun r rt hr => hCB r rt (hO1 ▸ hr)
  have hI1 : st1.objects.invExt := hO1 ▸ hIB
  have hC2 := tagFrameMapping_preserves_mappingsCovered hI1 hC1 hT
  obtain ⟨f, rootId, root, stT, -, -, -, h1, h2⟩ := tagFrameMapping_ok _ _ _ st1 st2 epoch hT
  have hI2 := storeObject_preserves_objects_invExt _ _ _ _
    (storeObject_preserves_objects_invExt _ _ _ _ hI1 h1) h2
  obtain ⟨cn, cap, -, -, h3⟩ := cspaceRecordFrameMapping_ok_decompose _ _ st2 st' hRec
  exact mappingsCovered_store hC2 hI2 (fun r hr => by cases hr) h3

/-- **Every root after a step was a root before it, on the same table page,
holding every slot it held but those of the installs `os` names in it**: the
table each orphan names, and every slot beneath one. -/
def rootsKeepSlotsExcept (os : List (SeLe4n.ObjId × PageTableInstall)) (st st' : SystemState) :
    Prop :=
  ∀ (id : SeLe4n.ObjId) (R' : VSpaceRoot), st'.objects[id]? = some (.vspaceRoot R') →
    ∃ R : VSpaceRoot, st.objects[id]? = some (.vspaceRoot R) ∧ R'.tableBase = R.tableBase ∧
      ∀ s ∈ R.tables, s ∉ R'.tables →
        ∃ o ∈ os, o.2.root = id ∧ (s = o.2.slotFor o.1 ∨ o.2.coversSlot s = true)

theorem rootsKeepSlotsExcept.trans {os₁ os₂ : List (SeLe4n.ObjId × PageTableInstall)}
    {s1 s2 s3 : SystemState} (h₁ : rootsKeepSlotsExcept os₁ s1 s2)
    (h₂ : rootsKeepSlotsExcept os₂ s2 s3) : rootsKeepSlotsExcept (os₁ ++ os₂) s1 s3 := by
  intro id R3 h3
  obtain ⟨R2, h2, hB2, hK2⟩ := h₂ id R3 h3
  obtain ⟨R1, h1, hB1, hK1⟩ := h₁ id R2 h2
  refine ⟨R1, h1, hB2.trans hB1, fun s hs hn => ?_⟩
  by_cases hs2 : s ∈ R2.tables
  · obtain ⟨o, ho, hr, hc⟩ := hK2 s hs2 hn
    exact ⟨o, List.mem_append_right _ ho, hr, hc⟩
  · obtain ⟨o, ho, hr, hc⟩ := hK1 s hs hs2
    exact ⟨o, List.mem_append_left _ ho, hr, hc⟩

/-- A store of a root on the same table page, keeping every slot but those of
`os`, or of anything else, relates the states. -/
theorem rootsKeepSlotsExcept_store {os : List (SeLe4n.ObjId × PageTableInstall)}
    {st st0 : SystemState} {id : SeLe4n.ObjId} {obj : KernelObject}
    (hInv : st0.objects.invExt) (h0 : st0.objects = st.objects)
    (hObj : ∀ R1, obj = .vspaceRoot R1 → ∃ R, st.objects[id]? = some (.vspaceRoot R) ∧
      R1.tableBase = R.tableBase ∧ ∀ s ∈ R.tables, s ∉ R1.tables →
        ∃ o ∈ os, o.2.root = id ∧ (s = o.2.slotFor o.1 ∨ o.2.coversSlot s = true)) :
    rootsKeepSlotsExcept os st (storeObjectState id obj st0) := by
  intro r R' hr
  have hS := storeObject_eq_storeObjectState id obj st0
  by_cases hEq : r = id
  · subst hEq
    rw [storeObject_objects_eq _ _ _ _ hInv hS] at hr
    exact hObj R' (Option.some.inj hr)
  · rw [storeObject_objects_ne _ _ _ _ _ hEq hInv hS, h0] at hr
    exact ⟨R', hr, rfl, fun s hs hn => absurd hs hn⟩

/-- **The parent-entry write keeps every root's slots and table page**: it
writes a root's top level alone. -/
theorem writeSlotEntryState_keepsSlots (rootId : SeLe4n.ObjId) (level index : Nat) (d e : UInt64)
    (st : SystemState) (hInv : st.objects.invExt) :
    rootsKeepSlotsExcept [] st (Architecture.writeSlotEntryState rootId level index d e st) := by
  intro id R' hR'
  obtain ⟨R, hR, hEq⟩ := Architecture.writeSlotEntry_root_back hInv
    (Architecture.writeSlotEntry_eq_state rootId level index d e st) hR'
  refine ⟨R, hR, by rw [← hEq], fun s hs hn => absurd (by rw [← hEq] at hs; exact hs) hn⟩

/-- **The detach keeps every slot but its orphans' and those beneath them.** -/
theorem detachPageTablesState_keepsSlots :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st : SystemState), st.objects.invExt →
      rootsKeepSlotsExcept os st (detachPageTablesState os st)
  | [], st, _ => fun _ R' h => ⟨R', h, rfl, fun s hs hn => absurd hs hn⟩
  | o :: rest, st, hInv => by
    unfold detachPageTablesState
    cases hG : st.getVSpaceRoot? o.2.root with
    | none =>
      have := detachPageTablesState_keepsSlots rest st hInv
      intro id R' h
      obtain ⟨R, hR, hB, hK⟩ := this id R' h
      exact ⟨R, hR, hB, fun s hs hn => by
        obtain ⟨o', ho', hr, hc⟩ := hK s hs hn
        exact ⟨o', List.mem_cons_of_mem _ ho', hr, hc⟩⟩
    | some root =>
      simp only
      have hObj := (SystemState.getVSpaceRoot?_eq_some_iff st o.2.root root).mp hG
      have hInv0 : (Architecture.recordPhysicalWrites st
          (Architecture.detachWrites st root o.2 o.1)).objects.invExt := by
        rw [Architecture.recordPhysicalWrites_objects]; exact hInv
      have hStep : rootsKeepSlotsExcept [o] st (storeObjectState o.2.root
          (.vspaceRoot (detachedRoot st o.2.root root o.2 o.1))
          (Architecture.recordPhysicalWrites st (Architecture.detachWrites st root o.2 o.1))) := by
        refine rootsKeepSlotsExcept_store hInv0 (Architecture.recordPhysicalWrites_objects _ _) ?_
        intro R1 hR1
        cases hR1
        refine ⟨root, hObj, by unfold detachedRoot; split <;> rfl, fun s hs hn => ?_⟩
        refine ⟨o, List.mem_singleton_self _, rfl, ?_⟩
        rw [detachedRoot_tables] at hn
        simp only [VSpaceRoot.withoutTablesBeneath, List.mem_filter, hs, true_and,
          Bool.and_eq_true, Bool.not_eq_true'] at hn
        cases h1 : (s == o.2.slotFor o.1)
        · cases h2 : o.2.coversSlot s
          · exact absurd ⟨h1, h2⟩ hn
          · exact Or.inr rfl
        · exact Or.inl (beq_iff_eq.mp h1)
      have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hInv0
        (storeObject_eq_storeObjectState o.2.root
          (.vspaceRoot (detachedRoot st o.2.root root o.2 o.1)) _)
      have hInvE := Architecture.writeSlotEntry_preserves_objects_invExt hInv1
        (Architecture.writeSlotEntry_eq_state o.2.root o.2.level o.2.index 0 0 _)
      have := (hStep.trans (writeSlotEntryState_keepsSlots o.2.root o.2.level o.2.index 0 0 _ hInv1)).trans
        (detachPageTablesState_keepsSlots rest _ hInvE)
      simpa only [List.append_nil] using this

/-- One page's unmap keeps every slot and every table page, and the object
table's invariant. -/
theorem unmapPageState_keepsSlots (ec : Concurrency.CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (st : SystemState) (hInv : st.objects.invExt) :
    rootsKeepSlotsExcept [] st (unmapPageState ec asid vaddr st) ∧
      (unmapPageState ec asid vaddr st).objects.invExt := by
  cases hR : Architecture.resolveAsidRoot st asid with
  | none =>
    unfold unmapPageState; rw [hR]
    exact ⟨fun _ R' h => ⟨R', h, rfl, fun s hs hn => absurd hs hn⟩, hInv⟩
  | some p =>
  obtain ⟨rid, r⟩ := p
  cases hU : r.unmapPage vaddr with
  | none =>
    unfold unmapPageState; rw [hR]; simp only [hU]
    exact ⟨fun _ R' h => ⟨R', h, rfl, fun s hs hn => absurd hs hn⟩, hInv⟩
  | some r' =>
  obtain ⟨hO, -⟩ := unmapPageState_tables (ec := ec) hR hU
  obtain ⟨-, hObj, -⟩ := Architecture.resolveAsidRoot_some_implies_obj st asid rid r hR
  have hShape : r'.tables = r.tables ∧ r'.tableBase = r.tableBase := by
    unfold VSpaceRoot.unmapPage at hU
    split at hU
    · cases hU
    · cases hU; exact ⟨rfl, rfl⟩
  have hInv0 : (Architecture.recordPhysicalWrites st
      (Architecture.mappingStore? st r' vaddr).toList).objects.invExt := by
    rw [Architecture.recordPhysicalWrites_objects]; exact hInv
  have hRel := rootsKeepSlotsExcept_store (os := []) (id := rid) (obj := .vspaceRoot r') hInv0
    (Architecture.recordPhysicalWrites_objects _ _)
    (fun R1 hR1 => by
      cases hR1
      exact ⟨r, hObj, hShape.2, fun s hs hn => absurd (hShape.1 ▸ hs) hn⟩)
  have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hInv0
    (storeObject_eq_storeObjectState rid (.vspaceRoot r') _)
  have hWE := Architecture.writeSlotEntry_eq_state rid 4 (Architecture.leafEntryIndex vaddr) 0 0
    (storeObjectState rid (.vspaceRoot r')
      (Architecture.recordPhysicalWrites st (Architecture.mappingStore? st r' vaddr).toList))
  refine ⟨fun id R' h => hRel id R'
    ((Architecture.writeSlotEntry_deep_root_iff (by decide) hInv1 hWE id R').1 (hO ▸ h)), ?_⟩
  rw [hO]
  exact Architecture.writeSlotEntry_preserves_objects_invExt hInv1 hWE

/-- **The live pages' unmap keeps every slot and every table page.** -/
theorem unmapLivePagesState_keepsSlots (ec : Concurrency.CoreId) :
    ∀ (ps : List MappedPage) (st : SystemState), st.objects.invExt →
      rootsKeepSlotsExcept [] st (unmapLivePagesState ec ps st)
  | [], st, _ => fun _ R' h => ⟨R', h, rfl, fun s hs hn => absurd hs hn⟩
  | p :: rest, st, hInv => by
    unfold unmapLivePagesState
    split
    · obtain ⟨h1, hI1⟩ := unmapPageState_keepsSlots ec p.asid p.vaddr st hInv
      exact h1.trans (unmapLivePagesState_keepsSlots ec rest _ hI1)
    · exact unmapLivePagesState_keepsSlots ec rest st hInv

/-- **The finalisation keeps every mapping's tables**: the detach removes only
the orphans' slots and those beneath them, and no translation beneath an orphan
survives the step (`teardown_mapping_not_beneath`); every other translation's
walk passes through none of the removed slots. -/
theorem finaliseDestroyedCapabilities_preserves_mappingsCovered (ec : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) {st st' : SystemState}
    (hW : teardownWellFormed st) (hInv : mappingsCovered st)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) : mappingsCovered st' := by
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  unfold finaliseDestroyedCapabilitiesState
  obtain ⟨hW1, hS1, -⟩ := detachPageTablesState_wellFormed (pageTablesOrphaned named st) st hW
  obtain ⟨-, hSF, -⟩ := unmapLivePagesState_clears ec
    (pages ++ orphanedTableMappings st (pageTablesOrphaned named st)) _ hW1
  have hK := (detachPageTablesState_keepsSlots _ st hW.1).trans
    (unmapLivePagesState_keepsSlots ec
      (pages ++ orphanedTableMappings st (pageTablesOrphaned named st)) _ hW1.1)
  intro id R' hR' hBase v e hv
  obtain ⟨R, hR, hB, hKeep⟩ := hK id R' hR'
  obtain ⟨R0, h0, -, hM0, -, -, -⟩ := (hS1.trans hSF) id R' hR'
  rw [hR] at h0; cases h0
  have hWalk := hInv id R hR (hB ▸ hBase) v e (hM0 v e hv)
  rw [walkComplete_iff] at hWalk ⊢
  intro l hl
  obtain ⟨s, hs, h1, h2⟩ := hWalk l hl
  refine ⟨s, Classical.byContradiction fun hn => ?_, h1, h2⟩
  obtain ⟨o, ho, hro, hc⟩ := hKeep s hs hn
  rw [List.append_nil] at ho
  subst hro
  have hNB := teardown_mapping_not_beneath ec st hW _ pages ho hR' (v := v) (e := e) hv
  have hl3 : l ≤ 3 := by
    simp only [VSpaceRoot.translationLevels, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> decide
  rcases hc with hc | hc
  · subst hc
    simp only [PageTableInstall.slotFor] at h1 h2
    rw [h1, ← h2] at hNB
    simp at hNB
  · unfold PageTableInstall.coversSlot at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨hLt, hIx⟩ := hc
    rw [h2, h1, indexOf_shift (h1 ▸ hLt) hl3] at hIx
    rw [hIx] at hNB
    simp at hNB

/-- **The finalisation keeps every slot's table recorded there**: it writes
roots, each keeping a subset of its slots, and the parent entries it clears
(seL4's `unmapPageTable` clears the parent entry; the deeper tables' records go
stale and no slot names them), and a table it writes keeps its record. -/
theorem finaliseDestroyedCapabilities_preserves_tableRefsRecorded (ec : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) {st st' : SystemState}
    (hW : teardownWellFormed st) (hInv : tableRefsRecorded st)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    tableRefsRecorded st' := by
  obtain ⟨-, hOnly, -⟩ := finaliseDestroyedCapabilities_ok_frame ec named pages st st' hW.1 h
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  unfold finaliseDestroyedCapabilitiesState at hOnly ⊢
  obtain ⟨hW1, hS1, -⟩ := detachPageTablesState_wellFormed (pageTablesOrphaned named st) st hW
  obtain ⟨-, hSF, -⟩ := unmapLivePagesState_clears ec
    (pages ++ orphanedTableMappings st (pageTablesOrphaned named st)) _ hW1
  intro r R' s hR' hs
  obtain ⟨R, hR, -, -, -, hT, -⟩ := (hS1.trans hSF) r R' hR'
  obtain ⟨pt, hpt, hi⟩ := hInv r R s hR (hT s hs)
  rcases hOnly s.table with e | ⟨⟨x, hx⟩, -⟩ | ⟨t, t', ht, ht', hq⟩
  · exact ⟨pt, by rw [e]; exact hpt, hi⟩
  · rw [hpt] at hx; cases hx
  · rw [hpt] at ht; cases ht
    exact ⟨t', ht', by rw [← hi, ← hq]; rfl⟩

end SeLe4n.Kernel
