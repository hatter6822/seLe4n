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
import SeLe4n.Kernel.Architecture.AsidControlMakePool

/-!
# The VSpace and page-table arms keep the records

WS-ZA ZA6.37.  The VSpace map, the unmap, the page-table install and removal
write VSpace roots, page tables, frames and one CNode: no thread.  These arms
are `RecordsStage`s rather than frames: the thread records are carried by the write touching roots and page-table entries alone
(`RecordsStage.of_vspaceObjectOnlyWrite`), the teardown's well-formedness by the
root store keeping the root's ASID and adding no translation
(`teardownWellFormed_storeRoot`), and the map's new translation by its own
bundle theorem, whose 52-bit address bound the map's guard gives through
`physicalAddressWidthWithinBound`.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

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
  have hB := Architecture.storeObject_shrunkRoot_preserves_vspaceInvariantBundle st st' rid
    r r' hT.2 hT.1 hObj hAsid hSub hWF hGains hS
  exact ⟨storeObject_preserves_objects_invExt st st' _ _ hT.1 hS, hB⟩

/-- **An unnamed address space given an ASID keeps the state well formed**: the
root keeps its translations and epochs, and the table gains the one entry naming
it.  A stale root may already carry the ASID (its pool deleted, seL4's
`deleteASIDPool`); the table names only the new root, so the bound-root
invariants are untouched. -/
theorem teardownWellFormed_assignRoot {st st₁ st' : SystemState} {k : SeLe4n.ObjId}
    {r : VSpaceRoot} {a : SeLe4n.ASID} (hT : teardownWellFormed st)
    (hObj : st.objects[k]? = some (.vspaceRoot r)) (hUnnamed : r.asid = SeLe4n.ASID.invalid)
    (hValid : a ≠ SeLe4n.ASID.invalid) (hI1 : st₁.objects.invExt)
    (hO1 : ∀ oid : SeLe4n.ObjId, st₁.objects[oid]? = st.objects[oid]? ∨
      ((∃ p : AsidPool, st.objects[oid]? = some (KernelObject.asidPool p)) ∧
        (∃ p' : AsidPool, st₁.objects[oid]? = some (KernelObject.asidPool p'))))
    (hS : storeObject k (.vspaceRoot { r with asid := a }) st₁ = .ok ((), st'))
    (hLkSelf : st'.asidLookup a = some k)
    (hLkNe : ∀ b : SeLe4n.ASID, b ≠ a → st'.asidLookup b = st.asidLookup b) :
    teardownWellFormed st' := by
  obtain ⟨-, hB⟩ := hT
  have hEq : st'.objects[k]? = some (.vspaceRoot { r with asid := a }) :=
    storeObject_objects_eq st₁ st' _ _ hI1 hS
  have hRootNe : ∀ oid q, oid ≠ k → st.objects[oid]? = some (.vspaceRoot q) →
      st'.objects[oid]? = some (.vspaceRoot q) := fun oid q h hq => by
    rw [storeObject_objects_ne st₁ st' k oid _ h hI1 hS]
    rcases hO1 oid with e | ⟨⟨p, hp⟩, -⟩
    · rw [e]; exact hq
    · rw [hq] at hp; cases hp
  have hBack : ∀ (oid : SeLe4n.ObjId) (q : VSpaceRoot), st'.objects[oid]? = some (.vspaceRoot q) →
      (oid = k ∧ q = { r with asid := a }) ∨ (oid ≠ k ∧ st.objects[oid]? = some (.vspaceRoot q)) :=
    fun oid q h => by
      by_cases hk : oid = k
      · subst hk; rw [hEq] at h; cases h; exact .inl ⟨rfl, rfl⟩
      · rw [storeObject_objects_ne st₁ st' k oid _ hk hI1 hS] at h
        rcases hO1 oid with e | ⟨-, ⟨p', hp'⟩⟩
        · rw [e] at h; exact .inr ⟨hk, h⟩
        · rw [hp'] at h; cases h
  have hMapBack : ∀ (oid : SeLe4n.ObjId) (q : VSpaceRoot), st'.objects[oid]? = some (.vspaceRoot q) →
      ∃ q0 : VSpaceRoot, st.objects[oid]? = some (.vspaceRoot q0) ∧ q0.mappings = q.mappings ∧
        q0.mappingEpochs = q.mappingEpochs := fun oid q h => by
    rcases hBack oid q h with ⟨rfl, rfl⟩ | ⟨-, h0⟩
    · exact ⟨r, hObj, rfl, rfl⟩
    · exact ⟨q, h0, rfl, rfl⟩
  refine ⟨storeObject_preserves_objects_invExt st₁ st' _ _ hI1 hS, ?_⟩
  unfold Architecture.vspaceInvariantBundle Architecture.vspaceAsidRootsUnique
    Architecture.vspaceRootNonOverlap Architecture.asidBindingsConsistent
    Architecture.wxExclusiveInvariant Architecture.boundedAddressTranslation
    Architecture.vspaceCrossAsidIsolation Architecture.canonicalAddressInvariant
    Architecture.vspaceMappingsWellFormed at hB ⊢
  obtain ⟨-, -, ⟨c3a, -, c3c⟩, c4, c5, -, c7, c8⟩ := hB
  refine ⟨Architecture.vspaceAsidRootsUnique_holds _,
    fun o q _ => VSpaceRoot.noVirtualOverlap_trivial q, ⟨?_, SystemState.asidLookup_invalid _, ?_⟩,
    ?_, ?_, Architecture.vspaceCrossAsidIsolation_holds _, ?_, ?_⟩
  · intro b o hL
    by_cases hb : b = a
    · subst hb; rw [hLkSelf] at hL; cases hL; exact ⟨_, hEq, rfl⟩
    · rw [hLkNe b hb] at hL
      obtain ⟨q, hq, hqa⟩ := c3a b o hL
      have hok : o ≠ k := fun e => by
        rw [e, hObj] at hq; cases hq
        rw [← hqa, hUnnamed, SystemState.asidLookup_invalid] at hL; cases hL
      exact ⟨q, hRootNe o q hok hq, hqa⟩
  · intro o q h hv
    rcases hBack o q h with ⟨rfl, rfl⟩ | ⟨-, h0⟩
    · exact absurd hv hValid
    · exact c3c o q h0 hv
  · intro o q v p pm h hm
    obtain ⟨q0, h0, hm0, -⟩ := hMapBack o q h
    exact c4 o q0 v p pm h0 (hm0 ▸ hm)
  · intro o q v p pm h hm
    obtain ⟨q0, h0, hm0, -⟩ := hMapBack o q h
    exact c5 o q0 v p pm h0 (hm0 ▸ hm)
  · intro o q v p pm h hm
    obtain ⟨q0, h0, hm0, -⟩ := hMapBack o q h
    exact c7 o q0 v p pm h0 (hm0 ▸ hm)
  · intro o q h
    obtain ⟨q0, h0, hm0, he0⟩ := hMapBack o q h
    rw [← hm0, ← he0]; exact c8 o q0 h0

/-- A write of VSpace roots and (WS-SX SX53.2 part 8) ASID pools alone keeps
every thread's reply view. -/
theorem replyViews_of_addressSpaceOnlyWrite {st st' : SystemState}
    (h : addressSpaceOnlyWrite st st') : st'.replyViews = st.replyViews := by
  funext k
  unfold SystemState.replyViews SystemState.getObject?
  rcases h k with e | ⟨⟨r, hr⟩, ⟨r', hr'⟩⟩ | ⟨⟨p, hp⟩, ⟨p', hp'⟩⟩
  · rw [e]
  · rw [hr, hr']; rfl
  · rw [hp, hp']; rfl

/-- A write of VSpace roots and page-table entries alone keeps every thread's
reply view. -/
theorem replyViews_of_vspaceObjectOnlyWrite {st st' : SystemState}
    (h : vspaceObjectOnlyWrite st st') : st'.replyViews = st.replyViews := by
  funext k
  unfold SystemState.replyViews SystemState.getObject?
  rcases h k with e | ⟨⟨r, hr⟩, ⟨r', hr'⟩⟩ | ⟨t, t', ht, ht', -⟩
  · rw [e]
  · rw [hr, hr']; rfl
  · rw [ht, ht']; rfl

namespace RecordsStage

/-- **A write of VSpace roots and ASID pools alone carries the records** once it
keeps the teardown's well-formedness and the machine's width. -/
theorem of_addressSpaceOnlyWrite {st st' : SystemState} (hR : addressSpaceOnlyWrite st st')
    (hT : st.kernelRecordsSound → teardownWellFormed st')
    (hW : st'.machine.physicalAddressWidth = st.machine.physicalAddressWidth) :
    RecordsStage st st' := fun h =>
  ⟨hT h, SystemState.replyWaitersConsistent.of_views (replyViews_of_addressSpaceOnlyWrite hR)
      h.2.1,
    (FaultsStayParked.of_addressSpaceOnlyWrite hR).preserves h.2.2.1, h.2.2.2.of_eq hW⟩

/-- **A write of VSpace roots and page-table entries alone carries the records**
on the same terms. -/
theorem of_vspaceObjectOnlyWrite {st st' : SystemState} (hR : vspaceObjectOnlyWrite st st')
    (hT : st.kernelRecordsSound → teardownWellFormed st')
    (hW : st'.machine.physicalAddressWidth = st.machine.physicalAddressWidth) :
    RecordsStage st st' := fun h =>
  ⟨hT h, SystemState.replyWaitersConsistent.of_views (replyViews_of_vspaceObjectOnlyWrite hR)
      h.2.1,
    (FaultsStayParked.of_vspaceObjectOnlyWrite hR).preserves h.2.2.1, h.2.2.2.of_eq hW⟩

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
  of_vspaceObjectOnlyWrite
    (fun oid => by
      by_cases hK : oid = rid
      · subst hK; exact Or.inr (Or.inl ⟨⟨r, hObj⟩, ⟨r', storeObject_objects_eq st st' _ _ hI hS⟩⟩)
      · exact Or.inl (storeObject_objects_ne st st' rid oid _ hK hI hS))
    (fun h => teardownWellFormed_storeRoot h.1 hObj hAsid hSub
      (hWF (h.1.2.2.2.2.2.2.2.2 rid r hObj)) hGains hS)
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
    (by rw [Architecture.performDetachWrites_objects])
    (by rw [Architecture.performDetachWrites_asidPools])
    (by rw [Architecture.performDetachWrites_machine])).preserves h

end RecordsStage

/-! ### The arms -/

/-- WS-SX SX53.3 part 3.3: **the parent-entry write is no record**: it stores a
root over a root with its top-level entries alone rewritten, or a table over a
table. -/
theorem writeSlotEntry_recordsFrame {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hInv : st.objects.invExt)
    (h : Architecture.writeSlotEntry rootId level index d e st = .ok ((), st')) :
    RecordsFrame st st' := by
  rcases Architecture.writeSlotEntry_cases h with hE | ⟨r, -, hr, hs⟩ | ⟨t, -, -, ht, hs⟩
  · rw [hE]; exact RecordsFrame.refl hInv
  · exact RecordsFrame.storeObject hInv hs (by
      rw [hr, recordViewOf_vspaceRoot, recordViewOf_vspaceRoot]; cases r; rfl)
  · exact RecordsFrame.storeObject hInv hs (by rw [ht]; simp only [recordViewOf])

namespace RecordsStage

/-- **The page-table install**: the table, then the root gaining a table slot —
its ASID, translations and epochs kept. -/
theorem pageTableMap {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr} {st st' : SystemState}
    (h : Architecture.pageTableMap tableId rootId vaddr st = .ok ((), st')) : RecordsStage st st' := by
  obtain ⟨table, root, level, st1, st2, hT, hR, -, -, -, -, hS1, hS2, hW⟩ :=
    Architecture.pageTableMap_ok tableId rootId vaddr st st' h
  have hTo := (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT
  have hRo := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR
  have hNe : rootId ≠ tableId := fun e => by subst e; rw [hTo] at hRo; cases hRo
  intro hK
  have hI := KernelRecords.objects_invExt hK
  have F1 := RecordsFrame.storeObject hI hS1 (by rw [hTo]; rfl)
  have hR1 : st1.objects[rootId]? = some (.vspaceRoot root) := by
    rw [storeObject_objects_ne _ _ _ _ _ hNe hI hS1]; exact hRo
  refine (fun hK2 => (writeSlotEntry_recordsFrame (KernelRecords.objects_invExt hK2) hW).preserves
    hK2) ?_
  exact storeRoot (hS := hS2) (r := root) (by exact hR1) (by rfl) (fun _ _ h => by exact h)
    (fun w => by exact w)
    (fun hV => absurd hV (Architecture.pageTableMap_root_named h hR))
    (recordPhysicalWrites st1 _ (F1.preserves hK))

/-- **The assign**: an unnamed root stored back under the pool's free ASID —
its translations and epochs kept — over (WS-SX SX53.2 part 8) the pool's entry
written, a pool over a pool. -/
theorem asidPoolAssign {pool : SeLe4n.ObjId} {rootId : SeLe4n.ObjId} {st st' : SystemState}
    (h : Architecture.asidPoolAssign pool rootId st = .ok ((), st')) : RecordsStage st st' := by
  obtain ⟨root, a, hC, hS⟩ := Architecture.asidPoolAssign_ok h
  obtain ⟨hObj, hUn, -, hFree, -⟩ := Architecture.asidPoolAssignChecks_ok hC
  obtain ⟨hValid, -, -⟩ := Architecture.asidPoolFreeAsid?_spec hFree
  intro hK
  have hI := KernelRecords.objects_invExt hK
  have hL := Architecture.asidPoolAssign_asidLookup hI hC hS
  have hI1 : (Architecture.withAsidBound st a rootId).objects.invExt :=
    SystemState.withAsidEntry_objects_invExt _ _ hI
  exact of_addressSpaceOnlyWrite (Architecture.asidPoolAssign_addressSpaceOnlyWrite hI h).1
    (fun h => teardownWellFormed_assignRoot (st₁ := Architecture.withAsidBound st a rootId)
      h.1 hObj hUn hValid hI1 (SystemState.withAsidEntry_objects st a _) hS hL.1 hL.2)
    (by rw [storeObject_machine_eq _ st' _ _ hS]; unfold Architecture.withAsidBound
        rw [SystemState.withAsidEntry_eq_objects]) hK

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
      fun hS => RecordsFrame.storeObject hI hS (by rw [hTo]; rfl)
    -- WS-SX SX53.3 part 1: a stale record's unmap records the table's zeroing
    -- first, which is no record.
    have Fz : ∀ {s : SystemState}, storeObject tableId (.pageTable table.uninstalled)
        (Architecture.recordPhysicalWrites st [.zeroPage table.base]) = .ok ((), s) →
        s.kernelRecordsSound := fun hS =>
      have hK0 := recordPhysicalWrites st _ hK
      (RecordsFrame.storeObject (KernelRecords.objects_invExt hK0) hS
        (by rw [Architecture.recordPhysicalWrites_objects, hTo]; rfl)).preserves hK0
    rw [hT] at h
    simp only at h
    split at h
    · cases h; exact hK
    · next inst _ =>
      split at h
      · exact Fz h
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
            have hWF := hK.1.2.2.2.2.2.2.2.2 inst.root root hRo
            have hR2 : (Architecture.performDetachWrites st1 root inst tableId).objects[inst.root]? =
                some (.vspaceRoot root) := by
              rw [Architecture.performDetachWrites_objects]; exact hR1
            split at h
            · cases h
            next st2 hS2 =>
            refine (fun hK2 => (writeSlotEntry_recordsFrame (KernelRecords.objects_invExt hK2) h).preserves
              hK2) ?_
            exact storeRoot (hS := hS2) (r := root) hR2 (by rfl)
              (fun _ _ h => Architecture.withoutSubtree_mappings_sub hWF.1 h)
              Architecture.withoutSubtree_invExtK
              (fun _ => ⟨fun _ _ he => Architecture.withoutSubtree_mappingEpochs_sub hWF.2 he,
                fun s hs => Architecture.withoutSubtree_tables_sub hs⟩)
              (performDetachWrites st1 root inst tableId ((Ft hS1).preserves hK))
        · exact Fz h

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
  exact of_vspaceObjectOnlyWrite (.of_vspaceRootOnlyWrite hF.2.1)
    (fun hK => hE ▸ (unmapPageState_wellFormed (ec := ec) hK.1 hR hU').1)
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
        st'.objects = stB.objects ∧ st'.asidPools = stB.asidPools := by
  unfold Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore at hStep
  cases hS : Architecture.vspaceMapPageCheckedWithShootdownFromState ec asid vaddr paddr
      perms st with
  | error e => rw [hS] at hStep; cases hStep
  | ok pr =>
    obtain ⟨u, stM⟩ := pr; cases u
    rw [hS] at hStep
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
    have hTail : st'.objects = stM.objects ∧ st'.asidPools = stM.asidPools := by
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
      have hRound : stM.objects = stF.objects ∧ stM.asidPools = stF.asidPools := by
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
    paddr perms hT.2 hBound hCan hT.1
    (fun oid root hO => (hT.2.2.2.2.2.2.2.2 oid root hO).1.1) h
  exact ⟨(vspaceMapPage_ok_frame asid vaddr paddr perms st st' hT.1 h).1, hB⟩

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
  of_vspaceObjectOnlyWrite (.of_vspaceRootOnlyWrite hF.2.1)
    (fun hK => by
      obtain ⟨hC, hB, stB, hM, hO, hA⟩ :=
        vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_tables ec asid vaddr paddr perms st st' h
      exact teardownWellFormed_of_tables_eq hO hA
        (teardownWellFormed_vspaceMapPage hK.1 (hK.2.2.2.lt_bound hB) hC hM))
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
  exact (RecordsFrame.storeObject (KernelRecords.objects_invExt hK1) h2 (by rw [hF1]; rfl)).preserves hK1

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
    (by rw [(SystemState.getCNode?_eq_some_iff _ _ _).1 hC]; rfl)).preserves hK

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
    exact of_vspaceObjectOnlyWrite (.of_vspaceRootOnlyWrite hV)
      (fun hK => by rw [hEq]; exact (unmapLivePagesState_clears ec _ st hK.1).1)
      (by rw [(unmapLivePages_framed ec _ st st1 hU).2]) hK
  · exact (RecordsFrame.storeObject (KernelRecords.objects_invExt hK) hS
      (by rw [(SystemState.getCNode?_eq_some_iff _ _ _).1 hCn]; rfl)).preserves hK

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
  RecordsFrame.of_objects_eq hInv F.1 F.2.1 (by rw [F.2.2.2.1])

end SeLe4n.Kernel
