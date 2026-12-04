-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.KernelRecords.Delete
import SeLe4n.Kernel.MappingRecordStage.Capability
import SeLe4n.Kernel.ReschedulePendingArms.Dispatch

/-!
# The VSpace and page-table arms keep the records

WS-ZA ZA6.37.  The VSpace map, the unmap, the page-table install and removal
write VSpace roots, page tables, frames and one CNode: no thread.  A root store
may rebuild the ASID table, so these arms are `RecordsStage`s rather than
frames: the thread records are carried by the write touching roots alone
(`RecordsStage.of_vspaceRootOnlyWrite`), the teardown's well-formedness by the
root store keeping the root's ASID and adding no translation
(`teardownWellFormed_storeRoot`), and the map's new translation by its own
bundle theorem, whose 52-bit address bound the map's guard gives through
`physicalAddressWidthWithinBound`.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- A root stored over a root leaves the ASID table's own invariant. -/
theorem storeObject_vspaceRoot_asidTable_invExtK {st st' : SystemState} {rid : SeLe4n.ObjId}
    {r r' : VSpaceRoot} (hK : st.asidTable.invExtK) (hObj : st.objects[rid]? = some (.vspaceRoot r))
    (hS : storeObject rid (.vspaceRoot r') st = .ok ((), st')) : st'.asidTable.invExtK := by
  have hA : st'.asidTable = st.asidTable ∨
      st'.asidTable = asidTableBind (asidTableUnbind st.asidTable r.asid) r'.asid rid := by
    unfold storeObject at hS; cases hS
    by_cases hk : storeKeepsAsid st rid (.vspaceRoot r') = true
    · exact Or.inl (if_pos hk)
    · simp only [hObj]; exact Or.inr (if_neg hk)
  rcases hA with e | e <;> rw [e]
  · exact hK
  · exact asidTableBind_invExtK _ _ (asidTableUnbind_invExtK _ hK)

/-- **A root stored over a root, its ASID kept and no translation added, keeps
the state well formed.** -/
theorem teardownWellFormed_storeRoot {st st' : SystemState} {rid : SeLe4n.ObjId}
    {r r' : VSpaceRoot} (hT : teardownWellFormed st) (hObj : st.objects[rid]? = some (.vspaceRoot r))
    (hAsid : r'.asid = r.asid)
    (hSub : ∀ (v : SeLe4n.VAddr) (e : SeLe4n.PAddr × PagePermissions),
      r'.mappings[v]? = some e → r.mappings[v]? = some e)
    (hWF : r'.mappings.invExtK ∧ r'.mappingEpochs.invExtK)
    (hGains : r.asid = SeLe4n.ASID.invalid →
      (∀ (v : SeLe4n.VAddr) (n : Nat),
        r'.mappingEpochs[v]? = some n → r.mappingEpochs[v]? = some n) ∧
      (∀ s ∈ r'.tables, s ∈ r.tables))
    (hS : storeObject rid (.vspaceRoot r') st = .ok ((), st')) : teardownWellFormed st' := by
  obtain ⟨hB, hA⟩ := Architecture.storeObject_shrunkRoot_preserves_vspaceInvariantBundle st st' rid
    r r' hT.2.2 hT.1 hT.2.1 hObj hAsid hSub hWF hGains hS
  exact ⟨storeObject_preserves_objects_invExt st st' _ _ hT.1 hS, hA, hB⟩

/-- **An unnamed address space given an ASID the table does not hold keeps the
state well formed**: the root keeps its translations and epochs, and the table
gains the one entry naming it. -/
theorem teardownWellFormed_assignRoot {st st' : SystemState} {k : SeLe4n.ObjId}
    {r : VSpaceRoot} {a : SeLe4n.ASID} (hT : teardownWellFormed st)
    (hObj : st.objects[k]? = some (.vspaceRoot r)) (hUnnamed : r.asid = SeLe4n.ASID.invalid)
    (hValid : a ≠ SeLe4n.ASID.invalid) (hFresh : st.asidTable[a]? = none)
    (hS : storeObject k (.vspaceRoot { r with asid := a }) st = .ok ((), st')) :
    teardownWellFormed st' := by
  obtain ⟨hI, hAK, hB⟩ := hT
  have hEq : st'.objects[k]? = some (.vspaceRoot { r with asid := a }) :=
    storeObject_objects_eq st st' _ _ hI hS
  have hNe : ∀ oid, oid ≠ k → st'.objects[oid]? = st.objects[oid]? :=
    fun oid h => storeObject_objects_ne st st' k oid _ h hI hS
  have hA : st'.asidTable = st.asidTable.insert a k :=
    Architecture.asidPoolAssign_store_asidTable hObj hUnnamed hValid hS
  have hLkSelf : st'.asidTable[a]? = some k := by
    rw [hA]; simp only [RHTable_getElem?_eq_get?]
    exact RobinHood.RHTable.get_after_insert_eq _ _ _ hAK.1
  have hLkNe : ∀ b : SeLe4n.ASID, b ≠ a → st'.asidTable[b]? = st.asidTable[b]? := fun b h => by
    rw [hA]; simp only [RHTable_getElem?_eq_get?]
    exact RobinHood.RHTable.get_after_insert_ne _ _ _ _ (fun hb => h (eq_of_beq hb).symm) hAK.1
  have hOld : ∀ (oid : SeLe4n.ObjId) (q : VSpaceRoot),
      st.objects[oid]? = some (.vspaceRoot q) → q.asid ≠ a := fun oid q hq he => by
    have := hB.2.2.1.2.1 oid q hq (by rw [he]; exact hValid)
    rw [he, hFresh] at this; cases this
  have hBack : ∀ (oid : SeLe4n.ObjId) (q : VSpaceRoot), st'.objects[oid]? = some (.vspaceRoot q) →
      (oid = k ∧ q = { r with asid := a }) ∨ (oid ≠ k ∧ st.objects[oid]? = some (.vspaceRoot q)) :=
    fun oid q h => by
      by_cases hk : oid = k
      · subst hk; rw [hEq] at h; cases h; exact .inl ⟨rfl, rfl⟩
      · rw [hNe oid hk] at h; exact .inr ⟨hk, h⟩
  have hMapBack : ∀ (oid : SeLe4n.ObjId) (q : VSpaceRoot), st'.objects[oid]? = some (.vspaceRoot q) →
      ∃ q0 : VSpaceRoot, st.objects[oid]? = some (.vspaceRoot q0) ∧ q0.mappings = q.mappings ∧
        q0.mappingEpochs = q.mappingEpochs := fun oid q h => by
    rcases hBack oid q h with ⟨rfl, rfl⟩ | ⟨-, h0⟩
    · exact ⟨r, hObj, rfl, rfl⟩
    · exact ⟨q, h0, rfl, rfl⟩
  refine ⟨storeObject_preserves_objects_invExt st st' _ _ hI hS,
    by rw [hA]; exact RobinHood.RHTable.insert_preserves_invExtK _ _ _ hAK, ?_⟩
  unfold Architecture.vspaceInvariantBundle Architecture.vspaceAsidRootsUnique
    Architecture.vspaceRootNonOverlap Architecture.asidTableConsistent
    Architecture.wxExclusiveInvariant Architecture.boundedAddressTranslation
    Architecture.vspaceCrossAsidIsolation Architecture.canonicalAddressInvariant
    Architecture.vspaceMappingsWellFormed at hB ⊢
  obtain ⟨c1, -, ⟨c3a, c3b, c3c, c3d⟩, c4, c5, c6, c7, c8⟩ := hB
  refine ⟨?_, fun o q _ => VSpaceRoot.noVirtualOverlap_trivial q, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro o1 o2 r1 r2 h1 h2 hv he
    rcases hBack o1 r1 h1 with ⟨rfl, rfl⟩ | ⟨-, h1'⟩ <;>
      rcases hBack o2 r2 h2 with ⟨rfl, rfl⟩ | ⟨-, h2'⟩
    · rfl
    · exact absurd he.symm (hOld _ _ h2')
    · exact absurd he (hOld _ _ h1')
    · exact c1 o1 o2 r1 r2 h1' h2' hv he
  · intro b o hL
    by_cases hb : b = a
    · subst hb; rw [hLkSelf] at hL; cases hL; exact ⟨_, hEq, rfl⟩
    · rw [hLkNe b hb] at hL
      obtain ⟨q, hq, hqa⟩ := c3a b o hL
      have hok : o ≠ k := fun e => by
        rw [e, hObj] at hq; cases hq
        rw [← hqa, hUnnamed, c3c] at hL; cases hL
      exact ⟨q, (hNe o hok).trans hq, hqa⟩
  · intro o q h hv
    rcases hBack o q h with ⟨rfl, rfl⟩ | ⟨-, h0⟩
    · exact hLkSelf
    · rw [hLkNe _ (hOld _ _ h0)]; exact c3b o q h0 hv
  · exact storeObject_asidTable_invalid st st' k _ hAK c3c hS
  · intro o q h hv
    rcases hBack o q h with ⟨rfl, rfl⟩ | ⟨-, h0⟩
    · exact absurd hv hValid
    · exact c3d o q h0 hv
  · intro o q v p pm h hm
    obtain ⟨q0, h0, hm0, -⟩ := hMapBack o q h
    exact c4 o q0 v p pm h0 (hm0 ▸ hm)
  · intro o q v p pm h hm
    obtain ⟨q0, h0, hm0, -⟩ := hMapBack o q h
    exact c5 o q0 v p pm h0 (hm0 ▸ hm)
  · intro o1 o2 r1 r2 h1 h2 hv hne
    rcases hBack o1 r1 h1 with ⟨rfl, rfl⟩ | ⟨-, h1'⟩ <;>
      rcases hBack o2 r2 h2 with ⟨rfl, rfl⟩ | ⟨-, h2'⟩
    · exact absurd rfl hne
    · exact fun he => hOld _ _ h2' he.symm
    · exact hOld _ _ h1'
    · exact c6 o1 o2 r1 r2 h1' h2' hv hne
  · intro o q v p pm h hm
    obtain ⟨q0, h0, hm0, -⟩ := hMapBack o q h
    exact c7 o q0 v p pm h0 (hm0 ▸ hm)
  · intro o q h
    obtain ⟨q0, h0, hm0, he0⟩ := hMapBack o q h
    rw [← hm0, ← he0]; exact c8 o q0 h0

/-- A write of VSpace roots alone keeps every thread's reply view. -/
theorem replyViews_of_vspaceRootOnlyWrite {st st' : SystemState} (h : vspaceRootOnlyWrite st st') :
    st'.replyViews = st.replyViews := by
  funext k
  unfold SystemState.replyViews SystemState.getObject?
  rcases h k with e | ⟨⟨r, hr⟩, ⟨r', hr'⟩⟩
  · rw [e]
  · rw [hr, hr']; rfl

/-- The map writes no ASID pool slot. -/
theorem vspaceMapPage_asidPools (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions) {st st' : SystemState}
    (h : Architecture.vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    st'.asidPools = st.asidPools := by
  unfold Architecture.vspaceMapPage at h
  repeat' split at h
  all_goals first
    | exact absurd h (by simp)
    | exact (storeObject_asidPools h).trans rfl

/-- **The checked per-core map writes no ASID pool slot**: the map, the flush,
the round, the drain and the fill. -/
theorem vspaceMapPageCheckedWithShootdownFromStatePerCore_asidPools
    (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions) {st st' : SystemState}
    (h : Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore ec
      asid vaddr paddr perms st = .ok ((), st')) : st'.asidPools = st.asidPools := by
  unfold Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore at h
  split at h
  · exact absurd h (by simp)
  · next stRound hRound =>
    rw [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, hs⟩ := h
    subst hs
    have hR : stRound.asidPools = st.asidPools := by
      unfold Architecture.vspaceMapPageCheckedWithShootdownFromState at hRound
      simp only [] at hRound
      split at hRound
      · exact absurd hRound (by simp)
      · next stFlush hFlush =>
        have hF : stFlush.asidPools = st.asidPools := by
          unfold Architecture.vspaceMapPageCheckedWithFlushFromState
            Architecture.vspaceMapPageWithFlush at hFlush
          split at hFlush
          · exact absurd hFlush (by simp)
          · split at hFlush
            · exact absurd hFlush (by simp)
            · split at hFlush
              · exact absurd hFlush (by simp)
              · split at hFlush
                · exact absurd hFlush (by simp)
                · next stMap hMap =>
                  rw [Except.ok.injEq, Prod.mk.injEq] at hFlush
                  obtain ⟨-, hs⟩ := hFlush
                  rw [← hs]
                  exact vspaceMapPage_asidPools asid vaddr paddr perms (st' := stMap) hMap
        split at hRound
        · unfold Architecture.withShootdownRound at hRound
          rw [Except.ok.injEq, Prod.mk.injEq] at hRound
          obtain ⟨-, hs⟩ := hRound
          subst hs
          exact hF
        · rw [Except.ok.injEq, Prod.mk.injEq] at hRound
          obtain ⟨-, hs⟩ := hRound
          subst hs
          exact hF
    unfold Architecture.tlbFillOnCore
    split
    · exact hR
    · rw [(Architecture.tlbInsertOnCore_eq_with _ _ _).choose_spec]; exact hR

/-- **Every root after a map was a root before it, with its ASID**: the map
stores the root it resolved, its ASID kept (`VSpaceRoot.mapPage_asid_eq`). -/
theorem vspaceMapPage_roots {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {paddr : SeLe4n.PAddr}
    {perms : PagePermissions} {st st' : SystemState} (hI : st.objects.invExt)
    (h : Architecture.vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    ∀ (oid : SeLe4n.ObjId) (r' : VSpaceRoot), st'.objects[oid]? = some (.vspaceRoot r') →
      ∃ r, st.objects[oid]? = some (.vspaceRoot r) ∧ r'.asid = r.asid := by
  unfold Architecture.vspaceMapPage at h
  cases hR : Architecture.resolveAsidRoot st asid with
  | none => simp [hR] at h
  | some p =>
    obtain ⟨rid, root⟩ := p
    simp only [hR] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases hM : root.mapPage vaddr paddr perms with
        | none => rw [hM] at h; cases h
        | some root' =>
          rw [hM] at h
          simp only at h
          have hObj := (Architecture.resolveAsidRoot_some_implies_obj st asid rid root hR).2.1
          have hI' : (Architecture.recordPhysicalWrites st
              (Architecture.mappingStore? st root' vaddr).toList).objects.invExt := by
            rw [Architecture.recordPhysicalWrites_objects]; exact hI
          intro oid q hq
          by_cases hk : oid = rid
          · subst hk
            rw [storeObject_objects_eq _ _ _ _ hI' h] at hq
            cases hq
            exact ⟨root, hObj, VSpaceRoot.mapPage_asid_eq root _ vaddr paddr perms hM⟩
          · rw [storeObject_objects_ne _ _ _ _ _ hk hI' h,
              Architecture.recordPhysicalWrites_objects] at hq
            exact ⟨q, hq, rfl⟩

/-- **Every root after a root stored over a root, its ASID kept, was a root
before it with its ASID.** -/
theorem storeRoot_roots {st st' : SystemState} {rid : SeLe4n.ObjId} {r r' : VSpaceRoot}
    (hI : st.objects.invExt) (hObj : st.objects[rid]? = some (.vspaceRoot r))
    (hAsid : r'.asid = r.asid) (hS : storeObject rid (.vspaceRoot r') st = .ok ((), st')) :
    ∀ (oid : SeLe4n.ObjId) (q : VSpaceRoot), st'.objects[oid]? = some (.vspaceRoot q) →
      ∃ p, st.objects[oid]? = some (.vspaceRoot p) ∧ q.asid = p.asid := by
  intro oid q hq
  by_cases hk : oid = rid
  · subst hk
    rw [storeObject_objects_eq st st' _ _ hI hS] at hq
    cases hq
    exact ⟨r, hObj, hAsid⟩
  · rw [storeObject_objects_ne st st' rid oid _ hk hI hS] at hq
    exact ⟨q, hq, rfl⟩

namespace RecordsStage

/-- **A write of VSpace roots alone carries the records** once it keeps the
teardown's well-formedness, the ASID pools' and the machine's width. -/
theorem of_vspaceRootOnlyWrite {st st' : SystemState} (hR : vspaceRootOnlyWrite st st')
    (hT : st.kernelRecordsSound → teardownWellFormed st')
    (hP : st.kernelRecordsSound → teardownWellFormed st' → Architecture.asidPoolsWellFormed st')
    (hW : st'.machine.physicalAddressWidth = st.machine.physicalAddressWidth) :
    RecordsStage st st' := fun h =>
  ⟨hT h, SystemState.replyWaitersConsistent.of_views (replyViews_of_vspaceRootOnlyWrite hR) h.2.1,
    (FaultsStayParked.of_vspaceRootOnlyWrite hR).preserves h.2.2.1, h.2.2.2.1.of_eq hW,
    hP h (hT h)⟩

/-- **A root stored over a root**, its ASID kept and no translation added. -/
theorem storeRoot {st st' : SystemState} {rid : SeLe4n.ObjId} {r r' : VSpaceRoot}
    (hObj : st.objects[rid]? = some (.vspaceRoot r)) (hAsid : r'.asid = r.asid)
    (hSub : ∀ (v : SeLe4n.VAddr) (e : SeLe4n.PAddr × PagePermissions),
      r'.mappings[v]? = some e → r.mappings[v]? = some e)
    (hWF : r.mappings.invExtK ∧ r.mappingEpochs.invExtK →
      r'.mappings.invExtK ∧ r'.mappingEpochs.invExtK)
    (hGains : r.asid = SeLe4n.ASID.invalid →
      (∀ (v : SeLe4n.VAddr) (n : Nat),
        r'.mappingEpochs[v]? = some n → r.mappingEpochs[v]? = some n) ∧
      (∀ s ∈ r'.tables, s ∈ r.tables))
    (hS : storeObject rid (.vspaceRoot r') st = .ok ((), st')) : RecordsStage st st' := fun h =>
  have hI := KernelRecords.objects_invExt h
  of_vspaceRootOnlyWrite
    (fun oid => by
      by_cases hK : oid = rid
      · subst hK; exact Or.inr ⟨⟨r, hObj⟩, ⟨r', storeObject_objects_eq st st' _ _ hI hS⟩⟩
      · exact Or.inl (storeObject_objects_ne st st' rid oid _ hK hI hS))
    (fun h => teardownWellFormed_storeRoot h.1 hObj hAsid hSub
      (hWF (h.1.2.2.2.2.2.2.2.2.2 rid r hObj)) hGains hS)
    (fun h hT' => h.2.2.2.2.of_roots h.1.2.2.2.2.1 hT'.2.2.2.2.1
      (storeRoot_roots hI hObj hAsid hS) (storeObject_asidPools hS))
    (by rw [storeObject_machine_eq st st' _ _ hS]) h

/-- The physical-write ledger is no record. -/
theorem recordPhysicalWrites (st : SystemState) (ws : List Architecture.PhysicalWrite) :
    RecordsStage st (Architecture.recordPhysicalWrites st ws) := fun h =>
  (RecordsFrame.of_objects_eq (KernelRecords.objects_invExt h) rfl rfl).preserves h

/-- An unmap's writes performed: the ledger and the TLB views, no record. -/
theorem performDetachWrites (st : SystemState) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    RecordsStage st (Architecture.performDetachWrites st root inst table) := fun h =>
  (RecordsFrame.of_objects_eq (KernelRecords.objects_invExt h)
    (by rw [Architecture.performDetachWrites, Architecture.tlbInvalidateAsidBroadcast_objects,
      Architecture.recordPhysicalWrites_objects])
    (by rw [Architecture.performDetachWrites, Architecture.tlbInvalidateAsidBroadcast_asidTable,
      Architecture.recordPhysicalWrites_asidTable])
    (by rw [Architecture.performDetachWrites, Architecture.tlbInvalidateAsidBroadcast_machine,
      Architecture.recordPhysicalWrites_machine])
    (by rw [Architecture.performDetachWrites, Architecture.tlbInvalidateAsidBroadcast_eq_with]
        rfl)).preserves h

end RecordsStage

/-! ### The arms -/

namespace RecordsStage

/-- **The page-table install**: the table, then the root gaining a table slot —
its ASID, translations and epochs kept. -/
theorem pageTableMap {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr} {st st' : SystemState}
    (h : Architecture.pageTableMap tableId rootId vaddr st = .ok ((), st')) : RecordsStage st st' := by
  obtain ⟨table, root, level, st1, hT, hR, -, -, -, -, hS1, hS2⟩ :=
    Architecture.pageTableMap_ok tableId rootId vaddr st st' h
  have hTo := (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT
  have hRo := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR
  have hNe : rootId ≠ tableId := fun e => by subst e; rw [hTo] at hRo; cases hRo
  intro hK
  have hI := KernelRecords.objects_invExt hK
  have F1 := RecordsFrame.storeObject hI hS1 (by rw [hTo]; rfl) (fun _ => by simp)
  have hR1 : st1.objects[rootId]? = some (.vspaceRoot root) := by
    rw [storeObject_objects_ne _ _ _ _ _ hNe hI hS1]; exact hRo
  exact storeRoot (hS := hS2) (r := root) (by exact hR1) (by rfl) (fun _ _ h => by exact h)
    (fun w => by exact w)
    (fun hV => absurd hV (Architecture.pageTableMap_root_named h hR))
    (recordPhysicalWrites st1 _ (F1.preserves hK))

/-- **The assign**: an unnamed root stored back under the pool's free ASID —
its translations and epochs kept. -/
theorem asidPoolAssign {slot : Nat} {rootId : SeLe4n.ObjId} {st st' : SystemState}
    (h : Architecture.asidPoolAssign slot rootId st = .ok ((), st')) : RecordsStage st st' := by
  obtain ⟨root, a, hC, hS⟩ := Architecture.asidPoolAssign_ok h
  obtain ⟨hObj, hUn, -, hFree⟩ := Architecture.asidPoolAssignChecks_ok hC
  obtain ⟨hValid, hFresh, -⟩ := Architecture.asidPoolFreeAsid?_spec hFree
  intro hK
  have hI := KernelRecords.objects_invExt hK
  exact of_vspaceRootOnlyWrite
    (fun oid => by
      by_cases hk : oid = rootId
      · subst hk; exact Or.inr ⟨⟨root, hObj⟩, ⟨_, storeObject_objects_eq st st' _ _ hI hS⟩⟩
      · exact Or.inl (storeObject_objects_ne st st' rootId oid _ hk hI hS))
    (fun h => teardownWellFormed_assignRoot h.1 hObj hUn hValid hFresh hS)
    (fun hK _ => Architecture.asidPoolAssign_preserves_asidPoolsWellFormed hK.2.2.2.2 hK.1.2.1 h)
    (by rw [storeObject_machine_eq st st' _ _ hS]) hK

/-- **The page-table removal**: the table's record cleared and, when its root
still holds it, the root losing the table slot. -/
theorem pageTableUnmap {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (h : Architecture.pageTableUnmap tableId st = .ok ((), st')) : RecordsStage st st' := by
  intro hK
  have hI := KernelRecords.objects_invExt hK
  unfold Architecture.pageTableUnmap at h
  cases hT : st.getPageTable? tableId with
  | none => rw [hT] at h; cases h
  | some table =>
    have hTo := (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT
    have Ft : ∀ {s : SystemState}, storeObject tableId (.pageTable table.uninstalled) st =
        .ok ((), s) → RecordsFrame st s :=
      fun hS => RecordsFrame.storeObject hI hS (by rw [hTo]; rfl) (fun _ => by simp)
    rw [hT] at h
    simp only at h
    split at h
    · cases h; exact hK
    · next inst _ =>
      split at h
      · exact (Ft h).preserves hK
      · next root hR =>
        have hRo := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR
        have hNe : inst.root ≠ tableId := fun e => by rw [e, hTo] at hRo; cases hRo
        split at h
        · cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
          | error e => rw [hS1] at h; cases h
          | ok p =>
            obtain ⟨⟨⟩, st1⟩ := p
            rw [hS1] at h
            simp only at h
            have hR1 : st1.objects[inst.root]? = some (.vspaceRoot root) := by
              rw [storeObject_objects_ne _ _ _ _ _ hNe hI hS1]; exact hRo
            have hWF := hK.1.2.2.2.2.2.2.2.2.2 inst.root root hRo
            have hR2 : (Architecture.performDetachWrites st1 root inst tableId).objects[inst.root]? =
                some (.vspaceRoot root) := by
              rw [Architecture.performDetachWrites, Architecture.tlbInvalidateAsidBroadcast_objects,
                Architecture.recordPhysicalWrites_objects]; exact hR1
            exact storeRoot (hS := h) (r := root) hR2 (by rfl)
              (fun _ _ h => Architecture.withoutSubtree_mappings_sub hWF.1 h)
              Architecture.withoutSubtree_invExtK
              (fun _ => ⟨fun _ _ he => Architecture.withoutSubtree_mappingEpochs_sub hWF.2 he,
                fun s hs => Architecture.withoutSubtree_tables_sub hs⟩)
              (performDetachWrites st1 root inst tableId ((Ft hS1).preserves hK))
        · exact (Ft h).preserves hK

/-- **The unmap**: the root without the page, then the flush, the shootdown
round, the drain and the instruction-cache broadcast — none a record. -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast {ec : Concurrency.CoreId}
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {st st' : SystemState}
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) : RecordsStage st st' := by
  intro hK
  obtain ⟨stU, hU, -⟩ := vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_objects ec asid vaddr
    st st' h
  obtain ⟨rid, r, r', hR, hU'⟩ : ∃ rid r r', Architecture.resolveAsidRoot st asid = some (rid, r) ∧
      r.unmapPage vaddr = some r' := by
    unfold Architecture.vspaceUnmapPage at hU
    cases hR : Architecture.resolveAsidRoot st asid with
    | none => rw [hR] at hU; cases hU
    | some p =>
      obtain ⟨rid, r⟩ := p
      rw [hR] at hU
      simp only at hU
      cases hU' : r.unmapPage vaddr with
      | none => rw [hU'] at hU; cases hU
      | some r' => exact ⟨rid, r, r', rfl, hU'⟩
  have hE := (vspaceUnmap_eq_unmapPageState ec asid vaddr st rid r r' hR hU').symm.trans h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hE
  have hF := vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_frame ec asid vaddr st st'
    (KernelRecords.objects_invExt hK) h
  exact of_vspaceRootOnlyWrite hF.2.1
    (fun hK => hE ▸ (unmapPageState_wellFormed (ec := ec) hK.1 hR hU').1)
    (fun hK hT' => hK.2.2.2.2.of_shrink hK.1 hT'
      (by rw [← hE]; exact (unmapPageState_wellFormed (ec := ec) hK.1 hR hU').2.1)
      (by rw [← hE]; exact unmapPageState_asidPools ec asid vaddr st))
    (by rw [vspaceUnmapPageWithShootdownAndIcacheBroadcast_machine_eq h]) hK

end RecordsStage

/-- The map's checked half, decomposed: the address guards passed against the
machine's width, the page-table write, then writes of the TLBs and the
shootdown state alone. -/
theorem vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_tables
    (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions) (st st' : SystemState)
    (hStep : Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore ec asid vaddr
      paddr perms st = .ok ((), st')) :
    vaddr.isCanonical = true ∧ paddr.toNat < 2 ^ st.machine.physicalAddressWidth ∧
      ∃ stB, Architecture.vspaceMapPage asid vaddr paddr perms st = .ok ((), stB) ∧
        st'.objects = stB.objects ∧ st'.asidTable = stB.asidTable := by
  unfold Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore at hStep
  cases hS : Architecture.vspaceMapPageCheckedWithShootdownFromState ec asid vaddr paddr
      perms st with
  | error e => rw [hS] at hStep; cases hStep
  | ok pr =>
    obtain ⟨u, stM⟩ := pr; cases u
    rw [hS] at hStep
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
    have hTail : st'.objects = stM.objects ∧ st'.asidTable = stM.asidTable := by
      subst hStep
      unfold Architecture.tlbFillOnCore Architecture.drainInitiatorPerCoreView
      split
      · exact ⟨rfl, rfl⟩
      · exact ⟨(Architecture.tlbInsertOnCore_frame _ _ _).1,
          (Architecture.tlbInsertOnCore_frame _ _ _).2.1⟩
    unfold Architecture.vspaceMapPageCheckedWithShootdownFromState at hS
    dsimp only at hS
    cases hF : Architecture.vspaceMapPageCheckedWithFlushFromState asid vaddr paddr perms st with
    | error e => rw [hF] at hS; cases hS
    | ok pr2 =>
      obtain ⟨u2, stF⟩ := pr2; cases u2
      rw [hF] at hS
      simp only at hS
      have hRound : stM.objects = stF.objects ∧ stM.asidTable = stF.asidTable := by
        split at hS
        · rw [Architecture.withShootdownRound_total] at hS
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
          subst hS
          exact ⟨rfl, rfl⟩
        · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
          subst hS; exact ⟨rfl, rfl⟩
      unfold Architecture.vspaceMapPageCheckedWithFlushFromState at hF
      split at hF
      · cases hF
      · next hC =>
        split at hF
        · cases hF
        · next hB =>
          split at hF
          · cases hF
          · unfold Architecture.vspaceMapPageWithFlush at hF
            cases hM : Architecture.vspaceMapPage asid vaddr paddr perms st with
            | error e => rw [hM] at hF; cases hF
            | ok pr3 =>
              obtain ⟨u3, stB⟩ := pr3; cases u3
              rw [hM] at hF
              simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hF
              subst hF
              refine ⟨by simpa using hC, by simpa using hB, stB, rfl, ?_, ?_⟩
              · exact hTail.1.trans hRound.1
              · exact hTail.2.trans hRound.2

/-- **The page-table write keeps the state well formed** within the 52-bit
bound: its own bundle theorem, and the root stored over the root the ASID
resolved to. -/
theorem teardownWellFormed_vspaceMapPage {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {paddr : SeLe4n.PAddr} {perms : PagePermissions} {st st' : SystemState}
    (hT : teardownWellFormed st) (hBound : paddr.toNat < 2 ^ 52) (hCan : vaddr.isCanonical)
    (h : Architecture.vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    teardownWellFormed st' := by
  have hB := Architecture.vspaceMapPage_success_preserves_vspaceInvariantBundle st st' asid vaddr
    paddr perms hT.2.2 hBound hCan hT.1
    (fun _ root _ => (RobinHood.RHTable.erase_preserves_invExtK _ root.asid hT.2.1).1) hT.2.1
    (fun oid root hO => (hT.2.2.2.2.2.2.2.2.2 oid root hO).1.1) h
  refine ⟨(vspaceMapPage_ok_frame asid vaddr paddr perms st st' hT.1 h).1, ?_, hB⟩
  unfold Architecture.vspaceMapPage at h
  cases hRes : Architecture.resolveAsidRoot st asid with
  | none => rw [hRes] at h; cases h
  | some pr =>
    obtain ⟨rootId, root⟩ := pr
    rw [hRes] at h
    simp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases hMp : root.mapPage vaddr paddr perms with
        | none => rw [hMp] at h; cases h
        | some root' =>
          rw [hMp] at h
          simp only at h
          obtain ⟨_, hObj, _⟩ := Architecture.resolveAsidRoot_some_implies_obj st asid rootId root hRes
          exact storeObject_vspaceRoot_asidTable_invExtK (st := Architecture.recordPhysicalWrites st _)
            hT.2.1 hObj h

namespace RecordsStage

/-- **The map's checked half**: a root-only write within the machine's address
width. -/
theorem vspaceMapPageCheckedWithShootdownFromStatePerCore {ec : Concurrency.CoreId}
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {paddr : SeLe4n.PAddr} {perms : PagePermissions}
    {st st' : SystemState}
    (h : Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore ec asid vaddr paddr perms st
      = .ok ((), st')) : RecordsStage st st' := fun hK =>
  have hF := vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_frame ec asid vaddr paddr perms
    st st' (KernelRecords.objects_invExt hK) h
  of_vspaceRootOnlyWrite hF.2.1
    (fun hK => by
      obtain ⟨hC, hB, stB, hM, hO, hA⟩ :=
        vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_tables ec asid vaddr paddr perms st st' h
      exact teardownWellFormed_of_tables_eq hO hA
        (teardownWellFormed_vspaceMapPage hK.1 (hK.2.2.2.1.lt_bound hB) hC hM))
    (fun hK hT' => by
      obtain ⟨-, -, stB, hM, hO, -⟩ :=
        vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_tables ec asid vaddr paddr perms st st' h
      exact hK.2.2.2.2.of_roots hK.1.2.2.2.2.1 hT'.2.2.2.2.1
        (fun oid r' hr => vspaceMapPage_roots (KernelRecords.objects_invExt hK) hM oid r'
          (by rw [← hO]; exact hr))
        (vspaceMapPageCheckedWithShootdownFromStatePerCore_asidPools ec asid vaddr paddr perms h))
    (by rw [(vspaceMapPageCheckedWithShootdownFromStatePerCore_framed ec asid vaddr paddr perms st st'
      h).2]) hK

/-- **The frame's mapping tag**: the epoch written into the root, then the
frame's counter advanced. -/
theorem tagFrameMapping {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {frameId : SeLe4n.ObjId}
    {perms : PagePermissions}
    {e : Nat} {st st' : SystemState} (h : _root_.SeLe4n.Kernel.tagFrameMapping asid vaddr frameId perms st
      = .ok (e, st')) : RecordsStage st st' := by
  obtain ⟨f, rootId, root, st1, hF, hR, -, h1, h2⟩ := tagFrameMapping_ok asid vaddr frameId st st' e h
  have hRootPre := (Architecture.resolveAsidRoot_some_implies_obj st asid rootId root hR).2.1
  have hFramePre := (SystemState.getFrame?_eq_some_iff st frameId f).mp hF
  have hNe : frameId ≠ rootId := by intro hEq; rw [hEq, hRootPre] at hFramePre; cases hFramePre
  intro hK
  have hI := KernelRecords.objects_invExt hK
  have hRA := (Architecture.resolveAsidRoot_some_implies_obj st asid rootId root hR).2.2
  have hK1 := storeRoot (hS := h1) (r := root) (by exact hRootPre) (by rfl)
    (fun _ _ h => by exact h)
    (fun w => by exact ⟨w.1, RobinHood.RHTable.insert_preserves_invExtK _ _ _ w.2⟩)
    (fun hV => absurd (by rw [← hRA]; exact hV) (Architecture.resolveAsidRoot_some_ne_invalid hR))
    hK
  have hF1 : st1.objects[frameId]? = some (.frame f) := by
    rw [storeObject_objects_ne _ _ _ _ _ hNe hI h1]; exact hFramePre
  exact (RecordsFrame.storeObject (KernelRecords.objects_invExt hK1) h2 (by rw [hF1]; rfl)
    (fun _ => by simp)).preserves hK1

/-- **The VSpace map**: the checked map, the tag, and the mapping recorded on
the capability that made it. -/
theorem vspaceMapFromFrameCap {tid : SeLe4n.ThreadId} {ec : Concurrency.CoreId}
    {args : Architecture.SyscallArgDecode.VSpaceMapArgs} {st st' : SystemState}
    (h : _root_.SeLe4n.Kernel.vspaceMapFromFrameCap tid ec args st = .ok ((), st')) :
    RecordsStage st st' := by
  obtain ⟨_, _, _, st1, _, _, _, _, _, hMap, epoch, st2, hT, hRec⟩ :=
    vspaceMapFromFrameCap_ok tid ec args st st' h
  obtain ⟨cn, _, hC, -, hS⟩ := cspaceRecordFrameMapping_ok_decompose _ _ st2 st' hRec
  refine (vspaceMapPageCheckedWithShootdownFromStatePerCore hMap).trans
    ((tagFrameMapping hT).trans fun hK => ?_)
  exact (RecordsFrame.storeObject (KernelRecords.objects_invExt hK) hS
    (by rw [(SystemState.getCNode?_eq_some_iff _ _ _).1 hC]; rfl) (fun _ => by simp)).preserves hK

/-- **`Page_Unmap`**: the teardown of the page the frame capability records,
roots alone, then the record clear, one CNode. -/
theorem vspaceUnmapFrameCap {ec : Concurrency.CoreId} {addr : CSpaceAddr} {st st' : SystemState}
    (h : _root_.SeLe4n.Kernel.vspaceUnmapFrameCap ec addr st = .ok ((), st')) :
    RecordsStage st st' := by
  obtain ⟨st1, hU, hC⟩ := vspaceUnmapFrameCap_cases h
  obtain ⟨cn, _, hCn, -, hS⟩ := cspaceClearFrameMapping_ok_decompose _ st1 st' hC
  have hEq : st1 = unmapLivePagesState ec (slotMappedPages st addr) st := by
    have hU' := hU
    rw [unmapLivePages_eq_ok_state] at hU'
    cases hU'; rfl
  refine RecordsStage.trans (b := st1) (fun hK => ?_) (fun hK => ?_)
  · obtain ⟨-, hV, -⟩ := unmapLivePages_ok_frame ec _ st st1 (KernelRecords.objects_invExt hK) hU
    exact of_vspaceRootOnlyWrite hV
      (fun hK => by rw [hEq]; exact (unmapLivePagesState_clears ec _ st hK.1).1)
      (fun hK hT' => hK.2.2.2.2.of_shrink hK.1 hT'
        (by rw [hEq]; exact (unmapLivePagesState_clears ec _ st hK.1).2.1)
        (by rw [hEq]; exact unmapLivePagesState_asidPools ec _ st))
      (by rw [(unmapLivePages_framed ec _ st st1 hU).2]) hK
  · exact (RecordsFrame.storeObject (KernelRecords.objects_invExt hK) hS
      (by rw [(SystemState.getCNode?_eq_some_iff _ _ _).1 hCn]; rfl) (fun _ => by simp)).preserves hK

/-- **The VSpace map or remap**: a fresh map, or the unmap of the address the
frame capability records followed by a fresh map from the state it leaves. -/
theorem vspaceMapOrRemapFromFrameCap {tid : SeLe4n.ThreadId} {ec : Concurrency.CoreId}
    {args : Architecture.SyscallArgDecode.VSpaceMapArgs} {st st' : SystemState}
    (h : _root_.SeLe4n.Kernel.vspaceMapOrRemapFromFrameCap tid ec args st = .ok ((), st')) :
    RecordsStage st st' :=
  vspaceMapOrRemapFromFrameCap_closed RecordsStage (fun _ _ h => vspaceMapFromFrameCap h)
    (fun _ _ h => vspaceUnmapPageWithShootdownAndIcacheBroadcast h)
    (fun _ _ _ h₁ h₂ => h₁.trans h₂) h

end RecordsStage

/-- **The instruction-page unify**: a cache operation, writing no object. -/
theorem RecordsFrame.vspaceUnifyInstructionPage {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : Architecture.vspaceUnifyInstructionPage asid vaddr st = .ok ((), st')) :
    RecordsFrame st st' :=
  have F := Architecture.vspaceUnifyInstructionPage_frame h
  RecordsFrame.of_objects_eq hInv F.1 F.2.1 (by rw [F.2.2.2.1]) (by
    unfold Architecture.vspaceUnifyInstructionPage at h
    split at h
    · cases h
    · split at h
      · cases h
      · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
        subst h; rfl)

end SeLe4n.Kernel
