-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.OperationLiftNonInterference
import SeLe4n.Kernel.InformationFlow.ReplyNonInterference
import SeLe4n.Kernel.VSpaceRemapPerform

/-!
# Set-of-cores arms, stated over their operations

Projection theorems over the operations of arms that had only the set-of-cores
statement (WS-SX SX52): `.declassify` (`declassifyObjectFromCore`, an audit
write no view reads), `.auditDrain` (`auditDrainVisiblePrefix` and the
returned count), `.schedContextConsumed` (`schedContextConsumedOnCore`, the
context's consumed reading and the caller's message word) and
`.schedContextUnbindObject` (the notification branch's unbind, and the thread
branch's per-core unbind, its bound thread hidden under equal binding labels)
and `.vspaceMap` (`vspaceMapOrRemapFromFrameCap`: the root rewritten by the map
and by a remap's unmap, the frame's epoch tag, and the record on the frame
capability's CNode).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency

section ArmOperationProjection

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **The `.declassify` arm's operation (`declassifyObjectFromCore`) is
invisible**: an authorised declassification writes only the audit trail, which
no view reads. -/
theorem declassifyObjectFromCore_preserves_projection {gctx : GenericLabelingContext}
    {declPolicy : DeclassificationPolicy} {c : CoreId} {targetId : SeLe4n.ObjId}
    {st st' : SystemState}
    (h : declassifyObjectFromCore gctx declPolicy c targetId st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold declassifyObjectFromCore at h
  split at h
  · cases h
  · split at h
    · cases h
    · rw [(authorizeDeclassificationOnCore_frame _ _ _ _ _ _ _ _ _ h).1]
      exact declassificationAudit_write_preserves_projection ctx observer st _

/-- **The `.auditDrain` arm's operation is invisible**: the drain writes only
the audit trail, which no view reads, and the count it returns is written in
the caller's return word, which the projection strips. -/
theorem auditDrainVisiblePrefix_preserves_projection {gctx : GenericLabelingContext}
    {monitorClearance : Option SecurityDomain} {c : CoreId} {count n : Nat}
    {tid : SeLe4n.ThreadId} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (h : auditDrainVisiblePrefix gctx monitorClearance c count st = .ok (n, st')) :
    projectState ctx observer (Architecture.writeCallReturnWord st' tid n.toUInt64) =
      projectState ctx observer st := by
  obtain ⟨hSt, -, -⟩ := auditDrain_frame gctx monitorClearance c count st n st' h
  subst hSt
  refine (writeCallReturnWord_preserves_projection ctx observer _ tid _ ?_).trans
    (declassificationAudit_write_preserves_projection ctx observer st _)
  exact hObjInv

/-- **The `.schedContextConsumed` arm's operation (`schedContextConsumedOnCore`)
is invisible** at a hidden context and a hidden caller (the executing core's
current thread): the context's consumed reading is reset in its slot and the
caller's message word written in its own. -/
theorem schedContextConsumedOnCore_preserves_projection {s : SeLe4n.SchedContextId}
    {c : CoreId} {st st' : SystemState}
    (hScHigh : objectObservable ctx observer s.toObjId = false)
    (hCallerHigh : ∀ t, st.scheduler.currentOnCore c = some t →
      objectObservable ctx observer t.toObjId = false)
    (hObjInv : st.objects.invExt)
    (h : schedContextConsumedOnCore s c st = .ok st') :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨caller, hC, rfl⟩ := schedContextConsumedOnCore_ok h
  unfold setConsumed
  split
  · unfold SystemState.updateSchedContext
    split
    · rw [updateTcb_high_preserves_projection ctx observer _ _ _ (hCallerHigh caller hC)
        (SystemState.rewriteObject_preserves_objects_invExt _ _ _ _ hObjInv)]
      exact rewriteObject_lowEquivalent (ctx := ctx) (observer := observer) _ _ _ _ hObjInv
        hScHigh bootCoreId
    · exact updateTcb_high_preserves_projection ctx observer _ _ _ (hCallerHigh caller hC)
        hObjInv
  · rfl

/-- **The `.schedContextUnbindObject` arm's notification branch
(`schedContextUnbindNotificationObject`) is invisible** at a hidden context:
the context's notification word and the notification's context word, shown
only where the context is. -/
theorem schedContextUnbindNotificationObject_preserves_projection {vScId : SeLe4n.ValidObjId}
    {ntfnId : SeLe4n.ObjId} {st st' : SystemState}
    (hScHigh : objectObservable ctx observer vScId.val = false)
    (hObjInv : st.objects.invExt)
    (h : SchedContextOps.schedContextUnbindNotificationObject vScId ntfnId st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨-, rfl⟩ := SchedContextOps.schedContextUnbindNotificationObject_ok h
  exact (projectedObjectsWrite.unbindSchedContextNotification _ _ hObjInv
    (Or.inl hScHigh)).projection

/-- **The `.schedContextUnbindObject` arm's thread branch
(`schedContextUnbindThreadObjectOnCore`) is invisible** at a hidden context:
the per-core unbind is the single-core unbind
(`schedContextUnbind_preserves_projection`), whose bound thread carries the
context's label under equal binding labels, so it is hidden with it. -/
theorem schedContextUnbindThreadObjectOnCore_preserves_projection
    {vScId : SeLe4n.ValidObjId} {tid : SeLe4n.ThreadId} {ec : CoreId} {st st' : SystemState}
    {sgi : Option (CoreId × SgiKind)} (hValid : LabelingContextValid ctx)
    (hScHigh : objectObservable ctx observer vScId.val = false)
    (hBind : bindingLabelsEqual ctx st) (hObjInv : st.objects.invExt)
    (h : SchedContextOps.schedContextUnbindThreadObjectOnCore vScId tid ec st = .ok (st', sgi)) :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨-, hU, -⟩ := SchedContextOps.schedContextUnbindOnCore_ok
    (SchedContextOps.schedContextUnbindThreadObjectOnCore_ok h)
  refine schedContextUnbind_preserves_projection hScHigh ?_ hObjInv hU
  intro sc t hS hB
  have hk : sc.boundThreadCode = t.val + 1 := by
    have e := SeLe4n.ThreadId.optCode_ofOptCode sc.boundThreadCode
    rw [show SeLe4n.ThreadId.ofOptCode sc.boundThreadCode = some t from hB] at e
    exact e.symm
  have hT : threadObservable ctx observer t = false := by
    unfold threadObservable
    rw [hBind.2.1 _ sc t ((SystemState.getSchedContext?_eq_some_iff _ _ _).mp hS) hk]
    unfold objectObservable at hScHigh
    exact hScHigh
  exact ⟨hT, hValid.coherenceImpliesObjectHigh observer t hT⟩

/-! ## The `.vspaceMap` arm -/

/-- **A page-table map rewrites one root**, the one its ASID resolves to (WS-SX
SX53.3 part 3.5.2: beside it, the leaf table's entry); every other root is as it
was. -/
theorem vspaceMapPage_roots_offRoot {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {paddr : SeLe4n.PAddr} {perms : PagePermissions} {st st' : SystemState}
    (hObjInv : st.objects.invExt)
    (h : Architecture.vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    ∃ rootId root, Architecture.resolveAsidRoot st asid = some (rootId, root) ∧
      ∀ oid r, oid ≠ rootId → st'.objects[oid]? = some (.vspaceRoot r) →
        st.objects[oid]? = some (.vspaceRoot r) := by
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
          obtain ⟨stS, hS, hW⟩ := Architecture.storeThenWriteEntry_ok h
          have hInvS := storeObject_preserves_objects_invExt (Architecture.recordPhysicalWrites st _)
            _ _ _ hObjInv hS
          refine ⟨rootId, root, rfl, fun oid r hK hO => ?_⟩
          rw [Architecture.writeSlotEntry_deep_root_iff (by decide) hInvS hW,
            storeObject_objects_ne (Architecture.recordPhysicalWrites st _) _ _ _ _ hK hObjInv hS] at hO
          exact hO

/-- **A page-table unmap rewrites one root**, the one its ASID resolves to (WS-SX
SX53.3 part 3.5.2: beside it, the leaf table's entry). -/
theorem vspaceUnmapPage_roots_offRoot {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (hObjInv : st.objects.invExt)
    (h : Architecture.vspaceUnmapPage asid vaddr st = .ok ((), st')) :
    ∃ rootId root, Architecture.resolveAsidRoot st asid = some (rootId, root) ∧
      ∀ oid r, oid ≠ rootId → st'.objects[oid]? = some (.vspaceRoot r) →
        st.objects[oid]? = some (.vspaceRoot r) := by
  unfold Architecture.vspaceUnmapPage at h
  cases hRes : Architecture.resolveAsidRoot st asid with
  | none => rw [hRes] at h; cases h
  | some pr =>
    obtain ⟨rootId, root⟩ := pr
    rw [hRes] at h
    simp only at h
    cases hUn : root.unmapPage vaddr with
    | none => rw [hUn] at h; cases h
    | some root' =>
      rw [hUn] at h
      simp only at h
      obtain ⟨stS, hS, hW⟩ := Architecture.storeThenWriteEntry_ok h
      have hInvS := storeObject_preserves_objects_invExt (Architecture.recordPhysicalWrites st _)
        _ _ _ hObjInv hS
      refine ⟨rootId, root, rfl, fun oid r hK hO => ?_⟩
      rw [Architecture.writeSlotEntry_deep_root_iff (by decide) hInvS hW,
        storeObject_objects_ne (Architecture.recordPhysicalWrites st _) _ _ _ _ hK hObjInv hS] at hO
      exact hO

/-- A root the ASID resolves to is hidden when every root of that ASID is. -/
theorem resolveAsidRoot_hidden_of_rootsHidden {st : SystemState} {asid : SeLe4n.ASID}
    (hRoots : ∀ oid r, st.objects[oid]? = some (.vspaceRoot r) → r.asid = asid →
      objectObservable ctx observer oid = false) :
    ∀ rootId root, Architecture.resolveAsidRoot st asid = some (rootId, root) →
      objectObservable ctx observer rootId = false := by
  intro rootId root h
  obtain ⟨-, hO, hA⟩ := Architecture.resolveAsidRoot_some_implies_obj st asid rootId root h
  exact hRoots rootId root hO hA

/-- **The map the `.vspaceMap` arm runs is its page-table write**: the bounds
guards write nothing, and the flush, the shootdown round, the initiator's drain
and its fill write TLB and shootdown state alone, which no view reads. -/
theorem vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_map {ec : CoreId}
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {paddr : SeLe4n.PAddr}
    {perms : PagePermissions} {st st' : SystemState}
    (h : Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore ec asid vaddr paddr
      perms st = .ok ((), st')) :
    ∃ stV, Architecture.vspaceMapPage asid vaddr paddr perms st = .ok ((), stV) ∧
      st'.objects = stV.objects ∧
      projectState ctx observer st' = projectState ctx observer stV := by
  unfold Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore at h
  cases hS : Architecture.vspaceMapPageCheckedWithShootdownFromState ec asid vaddr paddr
      perms st with
  | error e => rw [hS] at h; cases h
  | ok pr =>
    obtain ⟨u, stM⟩ := pr; cases u
    rw [hS] at h
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
    subst h
    unfold Architecture.vspaceMapPageCheckedWithShootdownFromState at hS
    dsimp only at hS
    cases hF : Architecture.vspaceMapPageCheckedWithFlushFromState asid vaddr paddr perms st with
    | error e => rw [hF] at hS; cases hS
    | ok pr2 =>
      obtain ⟨u2, stF⟩ := pr2; cases u2
      rw [hF] at hS
      simp only at hS
      unfold Architecture.vspaceMapPageCheckedWithFlushFromState at hF
      split at hF
      · cases hF
      split at hF
      · cases hF
      split at hF
      · cases hF
      unfold Architecture.vspaceMapPageWithFlush at hF
      cases hV : Architecture.vspaceMapPage asid vaddr paddr perms st with
      | error e => rw [hV] at hF; cases hF
      | ok pr3 =>
        obtain ⟨u3, stV⟩ := pr3; cases u3
        rw [hV] at hF
        simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hF
        subst hF
        refine ⟨stV, rfl, ?_⟩
        have hIns : ∀ s c e, (Architecture.tlbInsertOnCore s c e).objects = s.objects ∧
            projectState ctx observer (Architecture.tlbInsertOnCore s c e) =
              projectState ctx observer s := by
          intro s c e
          obtain ⟨t, ht⟩ := Architecture.tlbInsertOnCore_eq_with s c e
          rw [ht]; exact ⟨rfl, rfl⟩
        split at hS
        · rw [Architecture.withShootdownRound_total] at hS
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
          subst hS
          unfold Architecture.tlbFillOnCore
          split
          · exact ⟨rfl, rfl⟩
          · exact hIns _ _ _
        · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
          subst hS
          unfold Architecture.tlbFillOnCore
          split
          · exact ⟨rfl, rfl⟩
          · exact hIns _ _ _

/-- **The unmap the remap runs is its page-table erase**: the flush, the
shootdown round, the initiator's drain and the instruction-cache broadcast write
TLB, shootdown and cache state alone, which no view reads. -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_unmap {ec : CoreId}
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {st st' : SystemState}
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) :
    ∃ stU, Architecture.vspaceUnmapPage asid vaddr st = .ok ((), stU) ∧
      st'.objects = stU.objects ∧
      projectState ctx observer st' = projectState ctx observer stU := by
  unfold Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast at h
  cases hK : Architecture.vspaceUnmapPageWithShootdownPerCore ec asid vaddr st with
  | error e =>
    rw [(Architecture.withIcacheBroadcast_error_iff _ _ st e).mpr hK] at h
    cases h
  | ok pr =>
    obtain ⟨u, stK⟩ := pr; cases u
    have hObjsK := (Architecture.withIcacheBroadcast_frame hK h).1
    have hProjK : projectState ctx observer st' = projectState ctx observer stK := by
      unfold Architecture.withIcacheBroadcast at h
      rw [hK] at h
      dsimp only at h
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
        subst h; rfl
      · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
        subst h; rfl
    unfold Architecture.vspaceUnmapPageWithShootdownPerCore at hK
    cases hS : Architecture.vspaceUnmapPageWithShootdown ec asid vaddr st with
    | error e => rw [hS] at hK; cases hK
    | ok pr2 =>
      obtain ⟨u2, stS⟩ := pr2; cases u2
      rw [hS] at hK
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hK
      subst hK
      unfold Architecture.vspaceUnmapPageWithShootdown at hS
      cases hF : Architecture.vspaceUnmapPageWithFlush asid vaddr st with
      | error e => rw [hF] at hS; cases hS
      | ok pr3 =>
        obtain ⟨u3, stF⟩ := pr3; cases u3
        rw [hF] at hS
        simp only [Architecture.withShootdownRound_total, Except.ok.injEq, Prod.mk.injEq,
          true_and] at hS
        subst hS
        unfold Architecture.vspaceUnmapPageWithFlush at hF
        cases hU : Architecture.vspaceUnmapPage asid vaddr st with
        | error e => rw [hU] at hF; cases hF
        | ok pr4 =>
          obtain ⟨u4, stU⟩ := pr4; cases u4
          rw [hU] at hF
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hF
          subst hF
          exact ⟨stU, rfl, hObjsK, hProjK⟩

/-- **The `.vspaceMap` arm's map is invisible** at a hidden root. -/
theorem vspaceMapPageCheckedWithShootdownFromStatePerCore_preserves_projection {ec : CoreId}
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {paddr : SeLe4n.PAddr}
    {perms : PagePermissions} {st st' : SystemState}
    (hRootHigh : ∀ rootId root, Architecture.resolveAsidRoot st asid = some (rootId, root) →
      objectObservable ctx observer rootId = false)
    (hLabels : tableLabelsFollowRoots ctx st)
    (hObjInv : st.objects.invExt)
    (h : Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore ec asid vaddr paddr
      perms st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨stV, hV, -, hP⟩ :=
    vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_map (ctx := ctx) (observer := observer) h
  exact hP.trans (vspaceMapPage_preserves_projection ctx observer asid vaddr paddr st stV
    hRootHigh hLabels hObjInv hV)

/-- **The remap's unmap is invisible** at a hidden root. -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_projection {ec : CoreId}
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {st st' : SystemState}
    (hRootHigh : ∀ rootId root, Architecture.resolveAsidRoot st asid = some (rootId, root) →
      objectObservable ctx observer rootId = false)
    (hLabels : tableLabelsFollowRoots ctx st)
    (hObjInv : st.objects.invExt)
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨stU, hU, -, hP⟩ :=
    vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_unmap (ctx := ctx) (observer := observer) h
  exact hP.trans (vspaceUnmapPage_preserves_projection ctx observer asid vaddr st stU
    hRootHigh hLabels hObjInv hU)

/-- WS-SX SX53.3 part 3.5.2: **the remap's unmap keeps every table labelled as
its root**: it is the page-table erase beside writes no object. -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_tableLabelsFollowRoots {ec : CoreId}
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (hL : tableLabelsFollowRoots ctx st)
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) :
    tableLabelsFollowRoots ctx st' := by
  obtain ⟨stU, hU, hObj⟩ :=
    vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_objects ec asid vaddr st st' h
  have hLU := vspaceUnmapPage_preserves_tableLabelsFollowRoots hObjInv hL hU
  intro x r s hx hs
  rw [hObj] at hx
  exact hLU x r s hx hs

/-- **The map keeps every root of its ASID hidden**: the one root it rewrites is
the one the ASID resolves to, hidden before it; every other object is as it was. -/
theorem vspaceMapPageCheckedWithShootdownFromStatePerCore_keepsRootsHidden {ec : CoreId}
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {paddr : SeLe4n.PAddr}
    {perms : PagePermissions} {st st' : SystemState}
    (hRoots : ∀ oid r, st.objects[oid]? = some (.vspaceRoot r) → r.asid = asid →
      objectObservable ctx observer oid = false)
    (hObjInv : st.objects.invExt)
    (h : Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore ec asid vaddr paddr
      perms st = .ok ((), st')) :
    ∀ oid r, st'.objects[oid]? = some (.vspaceRoot r) → r.asid = asid →
      objectObservable ctx observer oid = false := by
  obtain ⟨stV, hV, hObj, -⟩ :=
    vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_map (ctx := ctx) (observer := observer) h
  obtain ⟨rootId, root, hRes, hOff⟩ := vspaceMapPage_roots_offRoot hObjInv hV
  intro oid r hO hA
  by_cases hk : oid = rootId
  · subst hk; exact resolveAsidRoot_hidden_of_rootsHidden hRoots oid root hRes
  · rw [hObj] at hO
    exact hRoots oid r (hOff oid r hk hO) hA

/-- **The remap's unmap keeps every root of its ASID hidden.** -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_keepsRootsHidden {ec : CoreId}
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {st st' : SystemState}
    (hRoots : ∀ oid r, st.objects[oid]? = some (.vspaceRoot r) → r.asid = asid →
      objectObservable ctx observer oid = false)
    (hObjInv : st.objects.invExt)
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) :
    ∀ oid r, st'.objects[oid]? = some (.vspaceRoot r) → r.asid = asid →
      objectObservable ctx observer oid = false := by
  obtain ⟨stU, hU, hObj, -⟩ :=
    vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_unmap (ctx := ctx) (observer := observer) h
  obtain ⟨rootId, root, hRes, hOff⟩ := vspaceUnmapPage_roots_offRoot hObjInv hU
  intro oid r hO hA
  by_cases hk : oid = rootId
  · subst hk; exact resolveAsidRoot_hidden_of_rootsHidden hRoots oid root hRes
  · rw [hObj] at hO
    exact hRoots oid r (hOff oid r hk hO) hA

/-- **The mapping's epoch tag is invisible** at a hidden root and a hidden
frame: the root's epoch table, the page's leaf entry, written with the epoch in
its second word in a leaf table that carries the root's label
(`tableLabelsFollowRoots`), and the frame's counter. -/
theorem tagFrameMapping_preserves_projection {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {frameId : SeLe4n.ObjId} {perms : PagePermissions} {st st' : SystemState} {e : Nat}
    (hRootHigh : ∀ rootId root, Architecture.resolveAsidRoot st asid = some (rootId, root) →
      objectObservable ctx observer rootId = false)
    (hFrameHigh : objectObservable ctx observer frameId = false)
    (hLabels : tableLabelsFollowRoots ctx st)
    (hObjInv : st.objects.invExt)
    (h : tagFrameMapping asid vaddr frameId perms st = .ok (e, st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨f, rootId, root, st1, stW, hR, hRo, -, -, -, h1, hW, h2, -, hIW, -⟩ :=
    tagFrameMapping_ok_objects asid vaddr frameId hObjInv h
  have hSW : Architecture.storeThenWriteEntry rootId
      (.vspaceRoot { root with mappingEpochs := root.mappingEpochs.insert vaddr f.mapEpoch })
      rootId 4 (Architecture.leafEntryIndex vaddr) (Architecture.mappingDescriptorWord root vaddr)
      f.mapEpoch.toUInt64 st = .ok ((), stW) := by
    unfold Architecture.storeThenWriteEntry; rw [h1]; exact hW
  exact (storeObject_preserves_projection ctx observer stW st' frameId _ hFrameHigh hIW h2).trans
    (storeThenWriteEntry_root_preserves_projection
      (root' := { root with mappingEpochs := root.mappingEpochs.insert vaddr f.mapEpoch })
      hObjInv hRo rfl (hRootHigh rootId root hR) hLabels hSW)

/-- WS-SX SX53.3 part 3.5.4: **the `.vspaceMap` arm's map keeps every table
labelled as its root**: it is the map beside writes no object. -/
theorem vspaceMapPageCheckedWithShootdownFromStatePerCore_preserves_tableLabelsFollowRoots
    {ec : CoreId} {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {paddr : SeLe4n.PAddr}
    {perms : PagePermissions} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (hL : tableLabelsFollowRoots ctx st)
    (h : Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore ec asid vaddr paddr
      perms st = .ok ((), st')) :
    tableLabelsFollowRoots ctx st' := by
  obtain ⟨stV, hV, hObj⟩ :=
    vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_objects ec asid vaddr paddr perms st st' h
  have hLV := vspaceMapPage_preserves_tableLabelsFollowRoots hObjInv hL hV
  intro x r s hx hs
  rw [hObj] at hx
  exact hLV x r s hx hs

/-- **The mapping's record on its capability is invisible** at a hidden CNode. -/
theorem cspaceRecordFrameMapping_preserves_projection {addr : CSpaceAddr} {m : FrameMapping}
    {st st' : SystemState}
    (hCNodeHigh : objectObservable ctx observer addr.cnode = false)
    (hObjInv : st.objects.invExt)
    (h : cspaceRecordFrameMapping addr m st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold cspaceRecordFrameMapping at h
  cases hC : st.getCNode? addr.cnode with
  | none => rw [hC] at h; cases h
  | some cn =>
    rw [hC] at h
    simp only at h
    cases hL : cn.lookup addr.slot with
    | none => rw [hL] at h; cases h
    | some _ =>
      rw [hL] at h
      exact storeObject_preserves_projection ctx observer st st' addr.cnode _ hCNodeHigh hObjInv h

/-- **An address-translation-only write keeps every thread, CNode and frame**,
so a frame capability resolves after it as before. -/
theorem vspaceObjectOnlyWrite_keepsSlotsAndFrames {st st' : SystemState}
    (hW : vspaceObjectOnlyWrite st st') :
    (∀ id, st'.getTcb? id = st.getTcb? id) ∧ (∀ id, st'.getCNode? id = st.getCNode? id) ∧
      (∀ id, st'.getFrame? id = st.getFrame? id) := by
  refine ⟨fun id => ?_, fun id => ?_, fun id => ?_⟩
  · unfold SystemState.getTcb?
    rcases hW id.toObjId with e | ⟨⟨r, p⟩, ⟨r', q⟩⟩ | ⟨_, _, p, q, -⟩
    · rw [e]
    · rw [p, q]
    · rw [p, q]
  · unfold SystemState.getCNode?
    rcases hW id with e | ⟨⟨r, p⟩, ⟨r', q⟩⟩ | ⟨_, _, p, q, -⟩
    · rw [e]
    · rw [p, q]
    · rw [p, q]
  · unfold SystemState.getFrame?
    rcases hW id with e | ⟨⟨r, p⟩, ⟨r', q⟩⟩ | ⟨_, _, p, q, -⟩
    · rw [e]
    · rw [p, q]
    · rw [p, q]

/-- **A fresh frame mapping (`vspaceMapFromFrameCap`) is invisible** when every
root of the call's ASID is hidden, and the CNode holding the frame capability and
the frame it names are: the map writes the root, the tag the root and the frame,
the record the CNode. -/
theorem vspaceMapFromFrameCap_preserves_projection {tid : SeLe4n.ThreadId} {ec : CoreId}
    {args : Architecture.SyscallArgDecode.VSpaceMapArgs} {st st' : SystemState}
    (hRoots : ∀ oid r, st.objects[oid]? = some (.vspaceRoot r) → r.asid = args.asid →
      objectObservable ctx observer oid = false)
    (hFrameHigh : ∀ slot cap frame, resolveVSpaceMapFrame tid args st = .ok (slot, cap, frame) →
      objectObservable ctx observer slot.cnode = false ∧
        objectObservable ctx observer (frameCapObjId cap) = false)
    (hLabels : tableLabelsFollowRoots ctx st)
    (hObjInv : st.objects.invExt)
    (h : vspaceMapFromFrameCap tid ec args st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold vspaceMapFromFrameCap at h
  cases hRes : resolveVSpaceMapFrame tid args st with
  | error e => rw [hRes] at h; cases h
  | ok trip =>
    obtain ⟨frameSlot, frameCap, frame⟩ := trip
    obtain ⟨hCN, hFr⟩ := hFrameHigh frameSlot frameCap frame hRes
    rw [hRes] at h
    simp only at h
    cases hAd : frameMappingAdmissible frameCap frame args.perms with
    | error e => rw [hAd] at h; cases h
    | ok u =>
      cases u
      rw [hAd] at h
      simp only at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · simp at h
      cases hV : Architecture.SyscallArgDecode.validateVSpaceMapPermsForMemoryKind frame.base
          args.perms st.machine.memoryMap with
      | error e => rw [hV] at h; cases h
      | ok perms =>
        rw [hV] at h
        simp only at h
        cases hM : Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore ec args.asid
            args.vaddr frame.base perms st with
        | error e => rw [hM] at h; cases h
        | ok p1 =>
          obtain ⟨u1, st1⟩ := p1; cases u1
          rw [hM] at h
          simp only at h
          cases hT : tagFrameMapping args.asid args.vaddr (frameCapObjId frameCap) args.perms
              st1 with
          | error e => rw [hT] at h; cases h
          | ok p2 =>
            obtain ⟨epoch, st2⟩ := p2
            rw [hT] at h
            simp only at h
            have hP1 := vspaceMapPageCheckedWithShootdownFromStatePerCore_preserves_projection
              (resolveAsidRoot_hidden_of_rootsHidden hRoots) hLabels hObjInv hM
            have hInv1 := (vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_frame ec _ _ _ _
              st st1 hObjInv hM).1
            have hRoots1 :=
              vspaceMapPageCheckedWithShootdownFromStatePerCore_keepsRootsHidden hRoots hObjInv hM
            have hP2 := tagFrameMapping_preserves_projection
              (resolveAsidRoot_hidden_of_rootsHidden hRoots1) hFr
              (vspaceMapPageCheckedWithShootdownFromStatePerCore_preserves_tableLabelsFollowRoots
                hObjInv hLabels hM) hInv1 hT
            have hInv2 := (tagFrameMapping_ok_frame _ _ _ st1 st2 epoch hInv1 hT).1
            exact (cspaceRecordFrameMapping_preserves_projection hCN hInv2 h).trans
              (hP2.trans hP1)

/-- **The `.vspaceMap` arm's operation (`vspaceMapOrRemapFromFrameCap`) is
invisible** when every root of the call's ASID is hidden, and the CNode holding
the frame capability and the frame it names are: a fresh mapping is
`vspaceMapFromFrameCap_preserves_projection`; a remap is the unmap of the
recorded address, which rewrites a root of that ASID and keeps the capability's
resolution, then a fresh mapping on the state it leaves. -/
theorem vspaceMapOrRemapFromFrameCap_preserves_projection {tid : SeLe4n.ThreadId}
    {ec : CoreId} {args : Architecture.SyscallArgDecode.VSpaceMapArgs} {st st' : SystemState}
    (hRoots : ∀ oid r, st.objects[oid]? = some (.vspaceRoot r) → r.asid = args.asid →
      objectObservable ctx observer oid = false)
    (hFrameHigh : ∀ slot cap frame, resolveVSpaceMapFrame tid args st = .ok (slot, cap, frame) →
      objectObservable ctx observer slot.cnode = false ∧
        objectObservable ctx observer (frameCapObjId cap) = false)
    (hLabels : tableLabelsFollowRoots ctx st)
    (hObjInv : st.objects.invExt)
    (h : vspaceMapOrRemapFromFrameCap tid ec args st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  rcases vspaceMapOrRemapFromFrameCap_cases h with hM | ⟨st0, hU, hM⟩
  · exact vspaceMapFromFrameCap_preserves_projection hRoots hFrameHigh hLabels hObjInv hM
  · obtain ⟨hInv0, hW0, -⟩ :=
      vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_frame ec _ _ st st0 hObjInv hU
    have hP0 := vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_projection
      (resolveAsidRoot_hidden_of_rootsHidden hRoots) hLabels hObjInv hU
    have hRoots0 :=
      vspaceUnmapPageWithShootdownAndIcacheBroadcast_keepsRootsHidden hRoots hObjInv hU
    obtain ⟨hT, hC, hF⟩ := vspaceObjectOnlyWrite_keepsSlotsAndFrames hW0
    have hRes : resolveVSpaceMapFrame tid args st0 = resolveVSpaceMapFrame tid args st :=
      resolveVSpaceMapFrame_congr tid args hT hC hF
    exact (vspaceMapFromFrameCap_preserves_projection hRoots0
      (fun slot cap frame hr => hFrameHigh slot cap frame (hRes ▸ hr))
      (vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_tableLabelsFollowRoots hObjInv hLabels hU)
      hInv0 hM).trans hP0

end ArmOperationProjection

end SeLe4n.Kernel
