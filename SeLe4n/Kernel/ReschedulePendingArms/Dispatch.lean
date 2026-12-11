-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.ReschedulePendingArms.Ipc
import SeLe4n.Kernel.API
import SeLe4n.Kernel.Lifecycle.Invariant.CleanupReservation
import SeLe4n.Kernel.SlotConfinement.MemoryArms
import SeLe4n.Kernel.IPC.Invariant.ReplyBindingPairFrame

/-!
# The checked dispatcher's own arms cover

The KSC-1 / HAL-3 row of `docs/REGISTERED_DEBT.md`, PR B2.  Each arm
`dispatchWithCapChecked` routes itself (the IPC, notification, CSpace, service,
declassification and audit arms) is one of the transitions the sibling modules
prove covering, wrapped in steps that move no key input: extra-capability
resolution (CDT nodes only), the woken receiver's stash clear, the return-frame
staging, the service registry and the audit trail.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId SgiKind)
open Architecture.RegisterDecode
open Architecture.SyscallArgDecode

/-! ### The wrapping steps -/

theorem clearWokenReceiverStash_keyFrame (receiver? : Option SeLe4n.ThreadId) {st : SystemState}
    {pair : Unit × SystemState} (hInv : st.objects.invExt)
    (h : clearWokenReceiverStash receiver? st = .ok pair) : capabilityKeyFrame st pair.2 := by
  unfold clearWokenReceiverStash at h
  split at h
  · cases h; exact capabilityKeyFrame_refl hInv
  · split at h
    · rename_i rTcb hT
      split at h
      · exact keyFrame_storeObject_tcbKeeping_after
          ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) (by rfl) (capabilityKeyFrame_refl hInv) h
      · cases h; exact capabilityKeyFrame_refl hInv
    · cases h; exact capabilityKeyFrame_refl hInv

/-- The registry's one object write — an endpoint's `serviceRegistered` — feeds no
key: an endpoint holds no key input. -/
theorem serviceRecordRewrite_keyFrame {st st' : SystemState} (hInv : st.objects.invExt)
    (hW : ServiceRecordRewrite st.objects st'.objects) (hS : st'.scheduler = st.scheduler) :
    capabilityKeyFrame st st' :=
  ⟨fun oid => by
    rcases hW.lookup hInv oid with h | ⟨_, _, h0, h1⟩
    · rw [h]
    · rw [h0, h1]; rfl, hS, hW.invExt hInv⟩

theorem registerService_keyFrame {reg : ServiceRegistration} {st st' : SystemState}
    (hInv : st.objects.invExt) (h : registerService reg st = .ok ((), st')) :
    capabilityKeyFrame st st' :=
  serviceRecordRewrite_keyFrame hInv (registerService_serviceRecordRewrite h)
    (registerService_preserves_scheduler _ _ _ h)

theorem revokeService_keyFrame {sid : ServiceId} {st st' : SystemState}
    (hInv : st.objects.invExt) (h : revokeService sid st = .ok ((), st')) :
    capabilityKeyFrame st st' :=
  serviceRecordRewrite_keyFrame hInv (revokeService_serviceRecordRewrite h)
    (revokeService_preserves_scheduler _ _ _ h)

/-- WS-ZA ZA5.5: the release of a final endpoint's registration feeds no key: it
is a revocation or nothing. -/
theorem releaseFinalRegistration_keyFrame (target : Nat) (st : SystemState)
    (hInv : st.objects.invExt) : capabilityKeyFrame st (releaseFinalRegistration target st) := by
  rcases releaseFinalRegistration_cases target st with hE | ⟨_, _, _, _, hR⟩
  · rw [hE]; exact capabilityKeyFrame_refl hInv
  · exact revokeService_keyFrame hInv hR

/-- ...and so is the revoke the kernel runs, through the invoked endpoint. -/
theorem revokeServiceByRecordedRegistration_keyFrame {epId : SeLe4n.ObjId} {st st' : SystemState}
    (hInv : st.objects.invExt) (h : revokeServiceByRecordedRegistration epId st = .ok ((), st')) :
    capabilityKeyFrame st st' := by
  obtain ⟨_, h⟩ := revokeServiceByRecordedRegistration_revokeService h
  exact revokeService_keyFrame hInv h

/-! ### The dispatch's writes keep the machine

What `resident_frame` reads through the dispatch arms' writes
(`machine_chain`): each keeps the machine, so no core's residency record moves. -/

theorem storeTcbWith_machine (st : SystemState) (id : SeLe4n.ObjId) (f : TCB → TCB) :
    (st.storeTcbWith id f).machine = st.machine := by
  unfold SystemState.storeTcbWith
  split
  · split
    · rfl
    · split
      · rename_i h; exact storeObject_machine_eq _ _ _ _ h
      · rfl
  · rfl

theorem threadSlotCopied_machine (st : SystemState) (tid : SeLe4n.ThreadId) (slot : SeLe4n.Slot)
    (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (rights : AccessRightSet) (data : UInt64) :
    (threadSlotCopied st tid slot srcCNode srcSlot rights data).machine = st.machine := by
  rcases threadSlotCopied_cases st tid slot srcCNode srcSlot rights data with ⟨-, e⟩ | ⟨cap, -, e⟩ <;>
    rw [e] <;>
    simp [threadSlotCleared, storeTcbWith_machine, SystemState.updateTcb_machine]

/-- WS-SX SX6.6: a buffer change writes no machine state: the slot set's copy
and retire write none, nor does the address write. -/
theorem setIPCBufferOp_machine_eq {ec : CoreId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {callerTid : SeLe4n.ThreadId} {bufferCap? : Option SeLe4n.CPtr}
    {addr : SeLe4n.VAddr}
    (h : Architecture.IpcBufferValidation.setIPCBufferOp ec st vtid callerTid bufferCap? addr
      = .ok st') : st'.machine = st.machine := by
  obtain ⟨c, s, t, -, -, rfl⟩ := Architecture.IpcBufferValidation.setIPCBufferOp_ok_perform h
  unfold Architecture.IpcBufferValidation.setIPCBufferPerform threadSlotSet
  rw [SystemState.updateTcb_machine, (retireFinalObject_fields ec _ _ _).2.2,
    threadSlotCopied_machine]

theorem setConsumed_machine {callOnly : Bool} (st : SystemState) (s : SeLe4n.SchedContextId) (t : SeLe4n.ThreadId) :
    (setConsumed st s t callOnly).machine = st.machine := by
  unfold setConsumed
  split <;> simp [SystemState.updateTcb_machine, SystemState.updateSchedContext_machine]

theorem cancelYieldFrom_machine (st : SystemState) (s : SeLe4n.SchedContextId) :
    (cancelYieldFrom st s).machine = st.machine := by
  unfold cancelYieldFrom
  repeat' split
  all_goals simp [SystemState.updateTcb_machine, SystemState.updateSchedContext_machine]

theorem completeYieldFrom_machine (st : SystemState) (s : SeLe4n.SchedContextId) :
    (completeYieldFrom st s).machine = st.machine := by
  unfold completeYieldFrom
  repeat' split
  all_goals first | rfl | rw [cancelYieldFrom_machine, setConsumed_machine]

theorem storeUnbindNotification_machine (st : SystemState) (t : SeLe4n.ThreadId)
    (n : SeLe4n.ObjId) : (storeUnbindNotification st t n).machine = st.machine := by
  simp [storeUnbindNotification, SystemState.modifyObject, SystemState.updateTcb_machine]

theorem bindNotification_machine_eq {st st' : SystemState} {nid : SeLe4n.ObjId}
    {tcbId : SeLe4n.ThreadId} (hStep : bindNotification nid tcbId st = .ok ((), st')) :
    st'.machine = st.machine := by
  unfold bindNotification at hStep
  split at hStep
  · split at hStep
    · contradiction
    · split at hStep
      · contradiction
      · split at hStep
        · contradiction
        · rename_i hStore1
          split at hStep
          · contradiction
          · rename_i hStore2
            cases hStep
            rw [storeObject_machine_eq _ _ _ _ hStore2, storeObject_machine_eq _ _ _ _ hStore1]
  · split at hStep <;> contradiction

theorem unbindNotification_machine_eq {st st' : SystemState} {tcbId : SeLe4n.ThreadId}
    (hStep : unbindNotification tcbId st = .ok ((), st')) : st'.machine = st.machine := by
  unfold unbindNotification at hStep
  split at hStep
  · contradiction
  · split at hStep
    · contradiction
    · split at hStep
      · contradiction
      · rename_i hStore1
        split at hStep
        · split at hStep
          · contradiction
          · rename_i hStore2
            cases hStep
            rw [storeObject_machine_eq _ _ _ _ hStore2, storeObject_machine_eq _ _ _ _ hStore1]
        · cases hStep
          exact storeObject_machine_eq _ _ _ _ hStore1

theorem pageTableMap_machine_eq {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (hStep : Architecture.pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    st'.machine = st.machine := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, hS1, hS2, hW⟩ :=
    Architecture.pageTableMap_ok tableId rootId vaddr st st' hStep
  rw [Architecture.writeSlotEntry_machine hW, storeObject_machine_eq _ _ _ _ hS2, Architecture.recordPhysicalWrites_machine,
    storeObject_machine_eq _ _ _ _ hS1]

theorem pageTableUnmap_machine_eq {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (hStep : Architecture.pageTableUnmap tableId st = .ok ((), st')) :
    st'.machine = st.machine := by
  unfold Architecture.pageTableUnmap at hStep
  cases hT : st.getPageTable? tableId with
  | none => rw [hT] at hStep; cases hStep
  | some table =>
    rw [hT] at hStep
    simp only at hStep
    cases hI : table.installedIn with
    | none => rw [hI] at hStep; cases hStep; rfl
    | some inst =>
      rw [hI] at hStep
      simp only at hStep
      cases hR : st.getVSpaceRoot? inst.root with
      | none =>
        rw [hR] at hStep
        rw [storeObject_machine_eq _ _ _ _ hStep, Architecture.recordPhysicalWrites_machine]
      | some root =>
        rw [hR] at hStep
        simp only at hStep
        split at hStep
        · cases hS1 : storeObject tableId _ st with
          | error e => rw [hS1] at hStep; cases hStep
          | ok p =>
            obtain ⟨⟨⟩, st1⟩ := p
            rw [hS1] at hStep
            dsimp only at hStep
            split at hStep
            · cases hStep
            next st2 hS2 =>
            rw [Architecture.writeSlotEntry_machine hStep, storeObject_machine_eq _ _ _ _ hS2,
              Architecture.performDetachWrites_machine, storeObject_machine_eq _ _ _ _ hS1]
        · rw [storeObject_machine_eq _ _ _ _ hStep, Architecture.recordPhysicalWrites_machine]

theorem revokeServiceByRecordedRegistration_machine_eq {epId : SeLe4n.ObjId} {st st' : SystemState}
    (h : revokeServiceByRecordedRegistration epId st = .ok ((), st')) :
    st'.machine = st.machine := by
  obtain ⟨_, h⟩ := revokeServiceByRecordedRegistration_revokeService h
  exact revokeService_preserves_machine _ _ _ h

theorem mintReplyCapWithCdt_machine_eq {st st' : SystemState} {src dst : CSpaceAddr}
    (hStep : mintReplyCapWithCdt src dst st = .ok ((), st')) : st'.machine = st.machine := by
  unfold mintReplyCapWithCdt at hStep
  split at hStep
  · contradiction
  · rename_i stM hMint
    cases hStep
    rw [SystemState.cdtAddChild_machine]
    unfold mintReplyCap at hMint
    split at hMint
    · contradiction
    · rename_i parent stMid hLk
      have hMid : stMid = st := cspaceLookupSlot_state_eq st stMid src parent hLk
      subst hMid
      split at hMint
      · dsimp only [] at hMint
        split at hMint
        · exact cspaceInsertSlot_preserves_machine _ _ _ _ hMint
        · contradiction
      · contradiction

theorem releaseFinalRegistration_machine (target : Nat) (st : SystemState) :
    (releaseFinalRegistration target st).machine = st.machine := by
  unfold releaseFinalRegistration
  repeat' split
  all_goals first | rfl | (rename_i h; exact revokeService_preserves_machine _ _ _ h)

theorem cspaceMint_machine_eq {st st' : SystemState} {src dst : CSpaceAddr}
    {rights : AccessRightSet} {badge : Option SeLe4n.Badge}
    (hStep : cspaceMint src dst rights badge st = .ok ((), st')) : st'.machine = st.machine := by
  unfold cspaceMint at hStep
  split at hStep
  · contradiction
  · rename_i parent stMid hLk
    have hMid : stMid = st := cspaceLookupSlot_state_eq st stMid src parent hLk
    subst hMid
    split at hStep
    · contradiction
    · split at hStep
      · contradiction
      · exact cspaceInsertSlot_preserves_machine _ _ _ _ hStep

theorem cspaceMintWithCdt_machine_eq {st st' : SystemState} {src dst : CSpaceAddr}
    {rights : AccessRightSet} {badge : Option SeLe4n.Badge}
    (hStep : cspaceMintWithCdt src dst rights badge st = .ok ((), st')) :
    st'.machine = st.machine := by
  obtain ⟨_, stM, hMint, -, -, rfl⟩ := cspaceMintWithCdt_ok_decompose hStep
  rw [untypedSourceSetFull_machine, SystemState.cdtAddChild_machine, cspaceMint_machine_eq hMint]

theorem cspaceCopy_machine_eq {st st' : SystemState} {src dst : CSpaceAddr} {mask : AccessRightSet}
    (hStep : cspaceCopy src dst mask st = .ok ((), st')) : st'.machine = st.machine := by
  obtain ⟨_, st2, -, -, hIns, -, rfl⟩ := cspaceCopy_ok_decompose hStep
  rw [untypedSourceSetFull_machine, SystemState.cdtAddChild_machine,
    cspaceInsertSlot_preserves_machine _ _ _ _ hIns]

theorem cspaceMove_machine_eq {st st' : SystemState} {src dst : CSpaceAddr}
    (hStep : cspaceMove src dst st = .ok ((), st')) : st'.machine = st.machine := by
  unfold cspaceMove at hStep
  split at hStep
  · contradiction
  · split at hStep
    · contradiction
    · rename_i cap stMid hLk
      have hMid : stMid = st := cspaceLookupSlot_state_eq st stMid src cap hLk
      subst hMid
      split at hStep
      · contradiction
      · split at hStep
        · contradiction
        · rename_i st2 hIns
          split at hStep
          · contradiction
          · rename_i st3 hDel
            cases hStep
            rw [SystemState.cdtMove_machine,
              (cspaceDeleteSlotCore_scheduler_machine src st2 st3 hDel).2,
              cspaceInsertSlot_preserves_machine _ _ _ _ hIns]

theorem retirePendingFaultForResume_machine (st : SystemState) (tid : SeLe4n.ThreadId) :
    (retirePendingFaultForResume st tid).machine = st.machine := by
  unfold retirePendingFaultForResume
  repeat' split
  all_goals simp [applyFaultRestart_machine_eq, discardPendingFault_machine_eq]

theorem vspaceMapFromFrameCap_machine_eq {tid : SeLe4n.ThreadId} {ec : CoreId}
    {args : Architecture.SyscallArgDecode.VSpaceMapArgs} {st st' : SystemState}
    (h : vspaceMapFromFrameCap tid ec args st = .ok ((), st')) : st'.machine = st.machine := by
  obtain ⟨_, _, _, st1, _, _, _, _, _, hMap, epoch, st2, hT, hRec⟩ :=
    vspaceMapFromFrameCap_ok tid ec args st st' h
  obtain ⟨_, _, _, _, hStore⟩ := cspaceRecordFrameMapping_ok_decompose _ _ st2 st' hRec
  exact (storeObject_machine_eq _ _ _ _ hStore).trans
    ((tagFrameMapping_scheduler_machine _ _ _ st1 st2 epoch hT).2.trans
      (vspaceMapPageCheckedWithShootdownFromStatePerCore_framed _ _ _ _ _ st st1 hMap).2)

theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_machine_eq {ec : CoreId}
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {st st' : SystemState}
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) : st'.machine = st.machine :=
  (vspaceUnmapPageWithShootdownAndIcacheBroadcast_framed ec asid vaddr st st' h).2

theorem vspaceMapOrRemapFromFrameCap_machine_eq {tid : SeLe4n.ThreadId} {ec : CoreId}
    {args : Architecture.SyscallArgDecode.VSpaceMapArgs} {st st' : SystemState}
    (h : vspaceMapOrRemapFromFrameCap tid ec args st = .ok ((), st')) : st'.machine = st.machine :=
  vspaceMapOrRemapFromFrameCap_closed (fun s s' => s'.machine = s.machine)
    (fun _ _ hM => vspaceMapFromFrameCap_machine_eq hM)
    (fun _ _ hU => vspaceUnmapPageWithShootdownAndIcacheBroadcast_machine_eq hU)
    (fun _ _ _ h₁ h₂ => h₂.trans h₁) h

theorem vspaceUnmapFrameCap_machine_eq {ec : CoreId} {addr : CSpaceAddr} {st st' : SystemState}
    (h : vspaceUnmapFrameCap ec addr st = .ok ((), st')) : st'.machine = st.machine := by
  obtain ⟨st1, hU, hC⟩ := vspaceUnmapFrameCap_cases h
  obtain ⟨_, _, -, -, hS⟩ := cspaceClearFrameMapping_ok_decompose addr st1 st' hC
  exact (storeObject_machine_eq _ _ _ _ hS).trans (unmapLivePages_framed ec _ st st1 hU).2

macro_rules | `(tactic| machine_chain) => `(tactic|
  (with_reducible refine (completeYieldFrom_machine _ _).trans ?_; machine_chain))
macro_rules | `(tactic| machine_chain) => `(tactic|
  (with_reducible refine (storeUnbindNotification_machine _ _ _).trans ?_; machine_chain))
macro_rules | `(tactic| machine_chain) => `(tactic|
  (with_reducible refine (Architecture.writeReturnFrameToTcb_machine_eq _ _ _).trans ?_;
   machine_chain))
macro_rules | `(tactic| machine_chain) => `(tactic|
  (with_reducible refine (bindNotification_machine_eq (by assumption)).trans ?_; machine_chain))
macro_rules | `(tactic| machine_chain) => `(tactic|
  (with_reducible refine (unbindNotification_machine_eq (by assumption)).trans ?_; machine_chain))
macro_rules | `(tactic| machine_chain) => `(tactic|
  (with_reducible refine (pageTableMap_machine_eq (by assumption)).trans ?_; machine_chain))
macro_rules | `(tactic| machine_chain) => `(tactic|
  (with_reducible refine (pageTableUnmap_machine_eq (by assumption)).trans ?_; machine_chain))
macro_rules | `(tactic| machine_chain) => `(tactic|
  (with_reducible refine (revokeServiceByRecordedRegistration_machine_eq (by assumption)).trans ?_;
   machine_chain))
macro_rules | `(tactic| machine_chain) => `(tactic|
  (with_reducible refine (vspaceMapOrRemapFromFrameCap_machine_eq (by assumption)).trans ?_;
   machine_chain))
macro_rules | `(tactic| machine_chain) => `(tactic|
  (with_reducible refine (vspaceUnmapFrameCap_machine_eq (by assumption)).trans ?_;
   machine_chain))

macro_rules | `(tactic| machine_chain) => `(tactic|
  (with_reducible refine (threadSlotCopied_machine _ _ _ _ _ _ _).trans ?_; machine_chain))
macro_rules | `(tactic| machine_chain) => `(tactic|
  (with_reducible refine (setIPCBufferOp_machine_eq (by assumption)).trans ?_;
   machine_chain))
macro_rules | `(tactic| machine_chain) => `(tactic|
  (with_reducible refine (setConsumed_machine _ _ _).trans ?_; machine_chain))
macro_rules | `(tactic| machine_chain) => `(tactic|
  (with_reducible refine (SystemState.cancelYieldTo_machine _ _).trans ?_; machine_chain))
macro_rules | `(tactic| machine_chain) => `(tactic|
  (with_reducible refine (clearWokenReceiverStash_machine_eq _ _ _ (by assumption)).trans ?_;
   machine_chain))
macro_rules | `(tactic| machine_chain) => `(tactic|
  (with_reducible refine (storeTcbWith_machine _ _ _).trans ?_; machine_chain))

/-- The declassified signal covers: the bound signal, then the audit records,
which touch the trail alone. -/
theorem notificationSignalDeclassifiedOnCore_stepCovers (e : CoreId)
    {ctx : GenericLabelingContext} {declPolicy : DeclassificationPolicy}
    {notificationId : SeLe4n.ObjId} {badge : SeLe4n.Badge} {c : CoreId} {st : SystemState}
    (hInv : st.objects.invExt) :
    stepCovers e st (notificationSignalDeclassifiedOnCore ctx declPolicy notificationId badge
      c st).1 ∧
    (notificationSignalDeclassifiedOnCore ctx declPolicy notificationId badge
      c st).1.objects.invExt := by
  have hRefl : stepCovers e st st ∧ st.objects.invExt := ⟨stepCovers_refl e st, hInv⟩
  unfold notificationSignalDeclassifiedOnCore
  split
  · exact hRefl
  split
  · split <;> exact hRefl
  dsimp only
  split
  · exact hRefl
  have hB := notificationSignalBoundOnCore_stepCovers e (notificationId := notificationId)
    (badge := badge) (executingCore := c) hInv
  generalize notificationSignalBoundOnCore notificationId badge c st = r at hB
  obtain ⟨st1, res⟩ := r
  obtain ⟨hB, hBInv⟩ := hB
  cases res with
  | error _ => exact hRefl
  | ok sgi =>
    dsimp only at hB ⊢
    split
    · exact hRefl
    · rename_i st2 hRec
      rw [recordDeclassifiedHops_frame _ _ _ _ _ hRec]
      exact ⟨stepCovers_trans hB (stepCovers_of_scheduler_eq (keyInputsEq_of_objects_eq rfl) rfl),
        hBInv⟩

/-- A key frame covers and keeps the store invariant. -/
theorem capabilityKeyFrame.stepCoversInv {e : CoreId} {st st' : SystemState}
    (h : capabilityKeyFrame st st')
    (hRes : st'.machine.residentCode = st.machine.residentCode := by resident_frame)
    (hBank : banksKeptOffCore e st st' := by bank_kept) :
    SeLe4n.Kernel.stepCovers e st st' ∧ st'.objects.invExt :=
  ⟨h.stepCovers hRes hBank, h.2.2⟩

/-- **`SchedContext_Unbind`**: the single-core thread unbind (the per-core
form's seam writes nothing once the current thread's context is refused), then
the notification unbind and the reply-stack unlink, which keep every scheduling
key. -/
theorem schedContextUnbindAllOnCore_stepCovers (st st' : SystemState) (vScId : SeLe4n.ValidObjId)
    (e : CoreId) (sgi? : Option (CoreId × SgiKind)) {ec : CoreId} (hObjInv : st.objects.invExt)
    (hStep : SchedContextOps.schedContextUnbindAllOnCore vScId ec st = .ok (st', sgi?)) :
    stepCovers e st st' ∧ st'.objects.invExt := by
  obtain ⟨stU, hU | ⟨-, -, hU⟩, rfl⟩ := SchedContextOps.schedContextUnbindAllOnCore_ok hStep
  · obtain ⟨rfl, -⟩ := hU
    have K := unbindSchedContextNotification_keyFrame _
      (SeLe4n.SchedContextId.ofObjId vScId.val) hObjInv
    exact (K.trans (schedContextUnbindReply_keyFrame _ vScId.val K.2.2)).stepCoversInv
      (hRes := by rw [schedContextUnbindReply_machine, unbindSchedContextNotification_machine])
      (hBank := banksKeptOffCore_of_eq
        (by rw [schedContextUnbindReply_machine, unbindSchedContextNotification_machine]))
  · obtain ⟨C, hI⟩ := schedContextUnbind_stepCovers st stU vScId e hObjInv hU
    have K := unbindSchedContextNotification_keyFrame _
      (SeLe4n.SchedContextId.ofObjId vScId.val) hI
    obtain ⟨C2, hI2⟩ := (K.trans (schedContextUnbindReply_keyFrame _ vScId.val K.2.2)).stepCoversInv
      (e := e)
      (hRes := by rw [schedContextUnbindReply_machine, unbindSchedContextNotification_machine])
      (hBank := banksKeptOffCore_of_eq
        (by rw [schedContextUnbindReply_machine, unbindSchedContextNotification_machine]))
    exact ⟨stepCovers_trans C C2, hI2⟩

/-- **`SchedContext_UnbindObject` on a thread**: the single-core thread unbind
(the per-core form's seam writes nothing once the current thread's context is
refused). -/
theorem schedContextUnbindThreadObjectOnCore_stepCovers (st st' : SystemState)
    (vScId : SeLe4n.ValidObjId) (e : CoreId) (sgi? : Option (CoreId × SgiKind))
    {tid : SeLe4n.ThreadId} {ec : CoreId} (hObjInv : st.objects.invExt)
    (hStep : SchedContextOps.schedContextUnbindThreadObjectOnCore vScId tid ec st = .ok (st', sgi?)) :
    stepCovers e st st' ∧ st'.objects.invExt :=
  schedContextUnbind_stepCovers st st' vScId e hObjInv
    (SchedContextOps.schedContextUnbindOnCore_ok
      (SchedContextOps.schedContextUnbindThreadObjectOnCore_ok hStep)).2.1

/-- **`SchedContext_UnbindObject` on a notification**: the notification unbind,
which keeps every scheduling key. -/
theorem schedContextUnbindNotificationObject_stepCovers {e : CoreId} {st st' : SystemState}
    {vScId : SeLe4n.ValidObjId} {n : SeLe4n.ObjId} (hObjInv : st.objects.invExt)
    (hStep : SchedContextOps.schedContextUnbindNotificationObject vScId n st = .ok ((), st')) :
    stepCovers e st st' ∧ st'.objects.invExt := by
  obtain ⟨-, rfl⟩ := SchedContextOps.schedContextUnbindNotificationObject_ok hStep
  exact (unbindSchedContextNotification_keyFrame _ _ hObjInv).stepCoversInv
    (hRes := by rw [unbindSchedContextNotification_machine])
    (hBank := banksKeptOffCore_of_eq (by rw [unbindSchedContextNotification_machine]))

/-- **WS-SX SX53.2 part 3: the ASID assign** stores an address space over itself
with an ASID, which keeps every scheduling key. -/
theorem asidPoolAssignFromCap_stepCovers {e : CoreId} {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {pool : SeLe4n.ObjId} {root? : Option SeLe4n.CPtr}
    (hObjInv : st.objects.invExt)
    (h : asidPoolAssignFromCap tid pool root? st = .ok ((), st')) :
    stepCovers e st st' ∧ st'.objects.invExt := by
  obtain ⟨_, _, _, _, _, hA⟩ := asidPoolAssignFromCap_ok h
  have hM : st'.machine = st.machine := by
    obtain ⟨_, a, -, hS⟩ := Architecture.asidPoolAssign_ok hA
    rw [storeObject_machine_eq _ _ _ _ hS]
    show (st.withAsidEntry a _).machine = st.machine
    rw [SystemState.withAsidEntry_eq_objects]
  exact (asidPoolAssign_keyFrame _ _ _ _ hObjInv hA).stepCoversInv
    (hRes := by rw [hM]) (hBank := banksKeptOffCore_of_eq (by rw [hM]))

/-- The `Call`-gated reply write keeps the capability key frame: it is a
return-frame write or the identity (`Architecture.writeCallReturnWord_of_frame`). -/
theorem writeCallReturnWord_keyFrame (st : SystemState) (tid : SeLe4n.ThreadId) (w : UInt64)
    (hInv : st.objects.invExt) :
    capabilityKeyFrame st (Architecture.writeCallReturnWord st tid w) :=
  Architecture.writeCallReturnWord_of_frame (capabilityKeyFrame st) (capabilityKeyFrame_refl hInv)
    (fun _ => writeReturnFrameToTcb_keyFrame _ _ _ hInv)

/-- Coverage composes, the invariant read off the second leg. -/
theorem stepCoversInv_trans {e : CoreId} {a b d : SystemState} (h₁ : stepCovers e a b)
    (h₂ : stepCovers e b d ∧ d.objects.invExt) : stepCovers e a d ∧ d.objects.invExt :=
  ⟨stepCovers_trans h₁ h₂.1, h₂.2⟩

/-! ### The final-delete retire -/

/-- A binding that names a scheduling context carries its code. -/
theorem SchedContextBinding.scCode_of_scId? {b : SchedContextBinding} {sc : SeLe4n.SchedContextId}
    (h : b.scId? = some sc) : b.scCode = sc.val + 1 := by
  cases b with
  | unbound => cases h
  | bound s => cases h; rfl
  | donated s o => cases h; rfl

/-- **The retire keeps the key of every thread it keeps**: the thread's own
fields are untouched, and the scheduling context its binding names is named by
it, so — the binding pair, the loan record and the budgets holding — the retire
guard refuses that context (`schedContextRetirable_false_of_tcbNamed`) and it
stays. -/
theorem retireFinalObject_getSchedContext?_named (ec : CoreId) (target recorder : Nat)
    (st : SystemState)
    (hObjInv : st.objects.invExt) (hI : ipcInvariantFull st) (hL : schedContextLinkInvariant st)
    {t : SeLe4n.ThreadId} {x : TCB}
    (hx : (retireFinalObject ec target recorder st).getTcb? t = some x)
    (sc : SeLe4n.SchedContextId) (hsc : x.schedContextBinding.scId? = some sc) :
    (retireFinalObject ec target recorder st).getSchedContext? sc = st.getSchedContext? sc := by
  have hp := (SystemState.getTcb?_eq_some_iff _ t x).mp hx
  have hk := retireFinalObject_tcb_back ec target recorder st hObjInv hp
  unfold SystemState.getSchedContext?
  cases hS : st.objects[sc.toObjId]? with
  | some o =>
    cases o with
    | schedContext s =>
      have hN : objectNamesSchedContext (.tcb x) (sc.toObjId.val + 1) = true := by
        have hc := SchedContextBinding.scCode_of_scId? hsc
        rw [SeLe4n.Kernel.SchedContextBinding.scCode_ofCodes] at hc
        simp only [objectNamesSchedContext, Bool.or_eq_true, beq_iff_eq]
        exact .inl hc
      rw [retireFinalObject_schedContext ec target recorder st hObjInv hS
        (schedContextRetirable_false_of_tcbNamed hL.binding hI.donationOwnerValid hL.budgets
          hk hN)]
    | _ =>
      cases hP : (retireFinalObject ec target recorder st).objects[sc.toObjId]? with
      | none => rfl
      | some o' =>
        cases o' with
        | schedContext s' =>
          rw [retireFinalObject_back ec target recorder st hObjInv hP (fun _ e => by cases e)] at hS
          cases hS
        | _ => rfl
  | none =>
    cases hP : (retireFinalObject ec target recorder st).objects[sc.toObjId]? with
    | none => rfl
    | some o' =>
      cases o' with
      | schedContext s' =>
        rw [retireFinalObject_back ec target recorder st hObjInv hP (fun _ e => by cases e)] at hS
        cases hS
      | _ => rfl

/-- **The retire keeps the key of every thread it keeps**: the thread's own
fields are untouched and the context its binding names stays
(`retireFinalObject_getSchedContext?_named`). -/
theorem retireFinalObject_schedKeyView (ec : CoreId) (target recorder : Nat) (st : SystemState)
    (hObjInv : st.objects.invExt)
    {t : SeLe4n.ThreadId} {x : TCB}
    (hx : (retireFinalObject ec target recorder st).getTcb? t = some x) :
    schedKeyView (retireFinalObject ec target recorder st) t = schedKeyView st t := by
  have hp := (SystemState.getTcb?_eq_some_iff _ t x).mp hx
  have hk := retireFinalObject_tcb_back ec target recorder st hObjInv hp
  have hpre : st.getTcb? t = some x := (SystemState.getTcb?_eq_some_iff st t x).mpr hk
  unfold schedKeyView
  rw [hx, hpre]
  simp only [Option.map_some, Option.some.injEq]
  rw [effectiveSchedParams_congr_keyFields (st := st)
    (st' := retireFinalObject ec target recorder st) (a := x) (b := x) rfl]

/-- **The retire keeps the budget eligibility of every thread it keeps**, by the
same context-stays argument. -/
theorem retireFinalObject_budgetEligibleView (ec : CoreId) (target recorder : Nat)
    (st : SystemState)
    (hObjInv : st.objects.invExt) (hI : ipcInvariantFull st) (hL : schedContextLinkInvariant st)
    {t : SeLe4n.ThreadId} {x : TCB}
    (hx : (retireFinalObject ec target recorder st).getTcb? t = some x) :
    budgetEligibleView (retireFinalObject ec target recorder st) t = budgetEligibleView st t := by
  have hp := (SystemState.getTcb?_eq_some_iff _ t x).mp hx
  have hk := retireFinalObject_tcb_back ec target recorder st hObjInv hp
  have hpre : st.getTcb? t = some x := (SystemState.getTcb?_eq_some_iff st t x).mpr hk
  unfold budgetEligibleView
  rw [hx, hpre]
  simp only [Option.map_some, Option.some.injEq]
  rw [hasSufficientBudget_congr_binding (st := st) (st' := retireFinalObject ec target recorder st)
    (a := x) (b := x) rfl (fun sc hsc => by
    rw [retireFinalObject_getSchedContext?_named ec target recorder st hObjInv hI hL hx sc hsc])]

/-- **The retire keeps every resident's TCB**: a thread it erases is held on
no core (`threadRetirable`), so no core's resident is a thread it erases. -/
theorem retireFinalObject_residentTcbKept (e ec : CoreId) (target recorder : Nat)
    (st : SystemState) (hObjInv : st.objects.invExt) :
    residentTcbKeptOffCore e st (retireFinalObject ec target recorder st) := by
  intro c _ r hR hT
  rw [(retireFinalObject_fields ec target recorder st).2.2] at hR
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hT
  have hk := (SystemState.getTcb?_eq_some_iff st r x).mp hx
  rcases retireFinalObject_tcb_kept_or_quiescent ec target recorder st hObjInv hk with
    hE | ⟨-, hId, -, -, hH⟩
  · rw [(SystemState.getTcb?_eq_some_iff _ r x).mpr (hE.trans hk)]; rfl
  · have hEq : x.tid = r :=
      SeLe4n.ThreadId.toObjId_injective _ _ (congrArg SeLe4n.ObjId.ofNat hId)
    have hNo : st.machine.residentOnSomeCore x.tid = false := by
      unfold threadHeldOnSomeCore at hH
      simp only [Bool.or_eq_false_iff] at hH
      exact hH.2
    rw [hEq] at hNo
    exact absurd hR ((MachineState.residentOnSomeCore_eq_false_iff _ _).mp hNo c)

/-- **The final-delete retire covers**: it frames the scheduler and every
thread's run-queue links, so no core's queue gains a thread and no current slot
moves, and every thread it keeps keeps its key
(`retireFinalObject_schedKeyView`); the thread it erases is queued nowhere and
claims nothing afterwards. -/
theorem retireFinalObject_stepCovers (e ec : CoreId) (target recorder : Nat) (st : SystemState)
    (hObjInv : st.objects.invExt) (hI : ipcInvariantFull st) (hL : schedContextLinkInvariant st) :
    stepCovers e st (retireFinalObject ec target recorder st) ∧
      (retireFinalObject ec target recorder st).objects.invExt := by
  have hS := (retireFinalObject_fields ec target recorder st).2.1
  have hQ : ∀ c t, (retireFinalObject ec target recorder st).queuedOn c t = st.queuedOn c t :=
    fun c t => by
      rw [SystemState.queuedOn_eq_runLinkOn, SystemState.queuedOn_eq_runLinkOn,
        retireFinalObject_runLinkOn ec target recorder hObjInv]
  have hView : ∀ t kq, schedKeyView (retireFinalObject ec target recorder st) t = some kq →
      schedKeyView (retireFinalObject ec target recorder st) t = schedKeyView st t := by
    intro t kq hq
    unfold schedKeyView at hq
    cases hx : (retireFinalObject ec target recorder st).getTcb? t with
    | none => rw [hx] at hq; cases hq
    | some x => exact retireFinalObject_schedKeyView ec target recorder st hObjInv hx
  refine ⟨⟨fun c _ => .inr ⟨fun t ht => ⟨(hQ c t) ▸ ht, ?_⟩, by rw [hS],
      fun t _ kq hq => ⟨kq, ((hView t kq hq).symm.trans hq), Nat.le_refl _, Nat.le_refl _, rfl⟩⟩,
    reschedulePendingMonotone_of_scheduler_eq hS,
    currentKeptOffCore_of_eq fun c _ => by rw [hS],
    residentKeptOffCore_of_eq (by rw [(retireFinalObject_fields ec target recorder st).2.2]), banksKeptOffCore_of_eq (by rw [(retireFinalObject_fields ec target recorder st).2.2]),
    retireFinalObject_residentTcbKept e ec target recorder st hObjInv⟩,
    (retireFinalObject_frame ec target recorder st hObjInv).1⟩
  unfold SystemState.queuedOn at ht
  cases hx : (retireFinalObject ec target recorder st).getTcb? t with
  | none => rw [hx] at ht; cases ht
  | some x =>
    exact ⟨(retireFinalObject_schedKeyView ec target recorder st hObjInv hx).symm,
      candidacyNotGained_of_eq
        (retireFinalObject_budgetEligibleView ec target recorder st hObjInv hI hL hx).symm⟩

/-- A thread space slot's set covers: the copy moves no key input, and the
retire of what the old capability took with it covers
(`retireFinalObject_stepCovers`). -/
theorem threadSlotSet_stepCovers (e ec : CoreId) {st : SystemState} {tid : SeLe4n.ThreadId}
    {t : TCB} (hObjInv : st.objects.invExt) (hI : ipcInvariantFull st)
    (hL : schedContextLinkInvariant st) (hT : st.getTcb? tid = some t) (slot : SeLe4n.Slot)
    (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (rights : AccessRightSet) (data : UInt64) :
    stepCovers e st (threadSlotSet ec st tid slot srcCNode srcSlot rights data) ∧
      (threadSlotSet ec st tid slot srcCNode srcSlot rights data).objects.invExt := by
  unfold threadSlotSet
  exact stepCoversInv_trans
    (threadSlotCopied_keyFrame hObjInv hT slot srcCNode srcSlot rights data).stepCovers
    (retireFinalObject_stepCovers e ec _ _ _
      (threadSlotCopied_tcb hObjInv hT slot srcCNode srcSlot rights data).2
      (threadSlotCopied_preserves_ipcInvariantFull hObjInv hI hT slot srcCNode srcSlot rights data)
      ((SchedLinkFrame.threadSlotCopied hObjInv hT slot srcCNode srcSlot rights data).preserves hL))

theorem copyThreadSpaces_stepCovers (e ec : CoreId) (st st' : SystemState)
    (vtid : SeLe4n.ValidThreadId) (cnSrc vrSrc : CSpaceAddr) (cnData : UInt64) (fhSrc : CSpaceAddr) (hObjInv : st.objects.invExt)
    (hI : ipcInvariantFull st) (hL : schedContextLinkInvariant st)
    (hStep : copyThreadSpaces ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    stepCovers e st st' ∧ st'.objects.invExt := by
  obtain ⟨tcb, t1, t2, hT, -, -, -, hT1, hI1, hT2, hI2, rfl⟩ := copyThreadSpaces_ok_steps hObjInv hStep
  have I1 := (threadSlotSet_preserves_ipcInvariantFull ec hObjInv hI hL.budgets hT
    TCB.cspaceRootSlot cnSrc.cnode cnSrc.slot TCB.cspaceRootRights cnData).1
  have L1 := threadSlotSet_preserves_schedContextLinkInvariant ec hObjInv hL hT
    TCB.cspaceRootSlot cnSrc.cnode cnSrc.slot TCB.cspaceRootRights cnData
  have I2 := (threadSlotSet_preserves_ipcInvariantFull ec hI1 I1 L1.budgets hT1
    TCB.vspaceRootSlot vrSrc.cnode vrSrc.slot TCB.vspaceRootRights 0).1
  have L2 := threadSlotSet_preserves_schedContextLinkInvariant ec hI1 L1 hT1
    TCB.vspaceRootSlot vrSrc.cnode vrSrc.slot TCB.vspaceRootRights 0
  exact stepCoversInv_trans (threadSlotSet_stepCovers e ec hObjInv hI hL hT _ _ _ _ _).1
    (stepCoversInv_trans (threadSlotSet_stepCovers e ec hI1 I1 L1 hT1 _ _ _ _ _).1
      (threadSlotSet_stepCovers e ec hI2 I2 L2 hT2 _ _ _ _ _))

/-- WS-SX SX6.6: **a buffer change covers**: the buffer slot's set covers
(`threadSlotSet_stepCovers`), and the address write moves no key input. -/
theorem setIPCBufferOp_stepCovers (e ec : CoreId) {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {callerTid : SeLe4n.ThreadId} {bufferCap? : Option SeLe4n.CPtr}
    {addr : SeLe4n.VAddr} (hObjInv : st.objects.invExt) (hI : ipcInvariantFull st)
    (hL : schedContextLinkInvariant st)
    (hStep : Architecture.IpcBufferValidation.setIPCBufferOp ec st vtid callerTid bufferCap? addr
      = .ok st') :
    stepCovers e st st' ∧ st'.objects.invExt := by
  obtain ⟨c, s, t, hT, -, rfl⟩ := Architecture.IpcBufferValidation.setIPCBufferOp_ok_perform hStep
  have h1 := threadSlotSet_stepCovers e ec hObjInv hI hL hT TCB.ipcBufferSlot
    (Architecture.IpcBufferValidation.ipcBufferSourceCNode vtid.val c addr)
    (Architecture.IpcBufferValidation.ipcBufferSourceSlot s addr)
    Architecture.IpcBufferValidation.ipcBufferSlotRights 0
  unfold Architecture.IpcBufferValidation.setIPCBufferPerform
  exact stepCoversInv_trans h1.1 ((updateTcb_ipcBuffer_keyFrame _ vtid.val addr h1.2).stepCoversInv
    (hRes := by rw [SystemState.updateTcb_machine])
    (hBank := banksKeptOffCore_of_eq (by rw [SystemState.updateTcb_machine])))

/-! ### Retype -/

/-- Every thread queued or current on a core has a TCB. -/
def placedThreadsHaveTcbs (st : SystemState) : Prop :=
  ∀ c t, (t ∈ st.scheduler.runQueueOnCore c ∨ st.scheduler.currentOnCore c = some t) →
    (st.getTcb? t).isSome

/-- A write that moves only slot `X` keeps the key of every thread that neither
lives at `X` nor names `X` as its scheduling context. -/
theorem schedKeyView_eq_of_slotUnread {pre post : SystemState} {X : SeLe4n.ObjId}
    (hFrame : ∀ oid, oid ≠ X → keyInputsOf post.objects[oid]? = keyInputsOf pre.objects[oid]?)
    {t : SeLe4n.ThreadId} (ht : t.toObjId ≠ X) :
    schedKeyView post t = schedKeyView pre t := by
  have hT := getTcb?_keyFields_of_keyInputsOf (hFrame _ ht)
  unfold schedKeyView
  cases hq : post.getTcb? t <;> cases hp : pre.getTcb? t <;> simp only [hq, hp] at hT ⊢
  · rfl
  · simp at hT
  · simp at hT
  · rename_i b a
    simp only [Option.map_some, Option.some.injEq] at hT ⊢
    rw [effectiveSchedParams_congr_keyFields hT]

/-- The budget-eligibility twin of `schedKeyView_eq_of_slotUnread`: a step that
moves no key input off slot `X` keeps the eligibility of every thread neither
living at `X` nor bound to a context stored there. -/
theorem budgetEligibleView_eq_of_slotUnread {pre post : SystemState} {X : SeLe4n.ObjId}
    (hFrame : ∀ oid, oid ≠ X → keyInputsOf post.objects[oid]? = keyInputsOf pre.objects[oid]?)
    {t : SeLe4n.ThreadId} (ht : t.toObjId ≠ X)
    (hNo : ∀ tcb, pre.getTcb? t = some tcb → ∀ sc, tcb.schedContextBinding.scId? = some sc →
      sc.toObjId ≠ X) :
    budgetEligibleView post t = budgetEligibleView pre t := by
  have hT := getTcb?_keyFields_of_keyInputsOf (hFrame _ ht)
  unfold budgetEligibleView
  cases hq : post.getTcb? t <;> cases hp : pre.getTcb? t <;> simp only [hq, hp] at hT ⊢
  · rfl
  · simp at hT
  · simp at hT
  · rename_i b a
    simp only [Option.map_some, Option.some.injEq, tcbKeyFields, Prod.mk.injEq] at hT ⊢
    rw [hasSufficientBudget_congr_binding hT.2.2.1 (fun sc hsc =>
      getSchedContext?_budget_of_keyInputsOf (hFrame _ (hNo a hp sc hsc)))]

/-- One slot's key inputs fix whether the thread living there is queued on a core. -/
theorem queuedOn_of_keyInputsOf {pre post : SystemState} {t : SeLe4n.ThreadId}
    (hk : keyInputsOf post.objects[t.toObjId]? = keyInputsOf pre.objects[t.toObjId]?)
    (c : CoreId) : post.queuedOn c t = pre.queuedOn c t := by
  unfold SystemState.queuedOn SystemState.getTcb?
  revert hk
  generalize post.objects[t.toObjId]? = a
  generalize pre.objects[t.toObjId]? = b
  intro hk
  cases a with
  | none => cases b with
    | none => rfl
    | some o => cases o <;> simp_all [keyInputsOf]
  | some o => cases b with
    | none => cases o <;> simp_all [keyInputsOf]
    | some o' => cases o <;> cases o' <;> simp_all [keyInputsOf]

/-- **Every thread's bound scheduling context is one the store holds** — the
half of `schedContextBindingBidirectional` the coverage of a fresh slot reads:
a slot the store did not hold is no thread's scheduling context.  Unlike the
whole bidirectional binding it rides each carve's key frame
(`untypedRetypeObject_preserves_boundSchedContextsPresent`), so it holds at
every carve of a window. -/
def boundSchedContextsPresent (st : SystemState) : Prop :=
  ∀ (t : SeLe4n.ThreadId) (tcb : TCB) (scId : SeLe4n.SchedContextId),
    st.objects[t.toObjId]? = some (.tcb tcb) → tcb.schedContextBinding.scId? = some scId →
    ∃ sc : SeLe4n.Kernel.SchedContext, st.objects[scId.toObjId]? = some (.schedContext sc)

theorem schedContextBindingBidirectional.boundSchedContextsPresent {st : SystemState}
    (h : schedContextBindingBidirectional st) : boundSchedContextsPresent st :=
  fun t tcb scId hT hB => let ⟨sc, hS, _⟩ := h t tcb scId hT hB; ⟨sc, hS⟩

/-- **A step that fills one empty slot with an object queued nowhere covers**:
no thread placed before it lives at the slot (each has a TCB) or reads its
deadline there (the binding reciprocity names a scheduling context stored
elsewhere), so every key a remote decision read is unchanged, and the new
object joins no run queue. -/
theorem stepCovers_of_freshSlot (e : CoreId) {pre post : SystemState} {X : SeLe4n.ObjId}
    (hFrame : ∀ oid, oid ≠ X → keyInputsOf post.objects[oid]? = keyInputsOf pre.objects[oid]?)
    (hAbs : pre.objects[X]? = none)
    (hUnq : ∀ c (t : SeLe4n.ThreadId), t.toObjId = X → post.queuedOn c t = false)
    (hSched : post.scheduler = pre.scheduler)
    (hBi : boundSchedContextsPresent pre) (hPlaced : placedThreadsHaveTcbs pre)
    (hRes : post.machine.residentCode = pre.machine.residentCode)
    (hBk : post.machine.coreRegs = pre.machine.coreRegs) :
    stepCovers e pre post := by
  have hKeyNe : ∀ t, t.toObjId ≠ X → schedKeyView post t = schedKeyView pre t := by
    intro t ht
    exact schedKeyView_eq_of_slotUnread hFrame ht
  refine ⟨fun c _ => Or.inr ⟨fun t ht => ?_, by rw [hSched], fun t ht => ?_⟩,
    fun c _ hc => by rw [hSched]; exact hc, currentKeptOffCore_of_eq fun c _ => by rw [hSched],
    residentKeptOffCore_of_eq hRes, banksKeptOffCore_of_eq hBk,
    tcbsKept.residentTcbKept fun t hT => tcbsKept.of_view (hKeyNe t fun hEq => by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hT
      have := (SystemState.getTcb?_eq_some_iff _ _ _).mp hx
      rw [hEq, hAbs] at this; cases this) hT⟩
  · have hne : t.toObjId ≠ X := fun hEq => by rw [hUnq c t hEq] at ht; cases ht
    refine ⟨(queuedOn_of_keyInputsOf (hFrame _ hne) c) ▸ ht, (hKeyNe t hne).symm,
      candidacyNotGained_of_eq (budgetEligibleView_eq_of_slotUnread hFrame hne ?_).symm⟩
    intro tcb hT sc hsc hEq
    obtain ⟨sco, hSo⟩ := hBi t tcb sc ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hsc
    rw [hEq, hAbs] at hSo; cases hSo
  · rw [hSched] at ht
    refine schedKeyNotWeakened_of_eq (hKeyNe t (fun hEq => ?_)).symm
    obtain ⟨tcb, hT⟩ := Option.isSome_iff_exists.mp (hPlaced c t (Or.inr ht))
    have hTo := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
    rw [hEq, hAbs] at hTo; cases hTo

/-- The carve writes objects, the CDT and frame memory, no residency record. -/
theorem untypedRetypeObject_residentCode {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st st' : SystemState} (hInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st src childId)
    (h : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    st'.machine.residentCode = st.machine.residentCode := by
  obtain ⟨utCap, untypedId, ut, st1, st2, _, _, _, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hInv hIdFresh h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hStUt, hStCh, _, hStIdx⟩ :=
    untypedStage_ok_stores st st1 src untypedId childId _ _ hInv hRt
  rw [SystemState.cdtAddChild_machine, cspaceInsertSlot_preserves_machine _ _ _ _ hIns,
    CarveRequest.scrub_residentCode, storeObject_machine_eq _ _ _ _ hStIdx,
    storeObject_machine_eq _ _ _ _ hStCh, storeObject_machine_eq _ _ _ _ hStUt]

/-- The scrub writes memory alone, no core's bank. -/
theorem CarveRequest.scrub_coreRegs (st : SystemState) (ut : UntypedObject) (idx : Nat)
    (req : CarveRequest) :
    (req.scrub st ut idx).machine.coreRegs = st.machine.coreRegs := by
  cases req <;> simp only [CarveRequest.scrub, carveZeroFrame] <;> (try split) <;> rfl

/-- ...and the carve writes no core's bank. -/
theorem untypedRetypeObject_coreRegs {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st st' : SystemState} (hInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st src childId)
    (h : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    st'.machine.coreRegs = st.machine.coreRegs := by
  obtain ⟨utCap, untypedId, ut, st1, st2, _, _, _, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hInv hIdFresh h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hStUt, hStCh, _, hStIdx⟩ :=
    untypedStage_ok_stores st st1 src untypedId childId _ _ hInv hRt
  rw [SystemState.cdtAddChild_machine, cspaceInsertSlot_preserves_machine _ _ _ _ hIns,
    CarveRequest.scrub_coreRegs, storeObject_machine_eq _ _ _ _ hStIdx,
    storeObject_machine_eq _ _ _ _ hStCh, storeObject_machine_eq _ _ _ _ hStUt]

/-- A thread's final-delete core release writes the FP/SIMD owners and the
residency records, no core's bank. -/
theorem finaliseThreadReleaseCores_coreRegs (st : SystemState) (tid : SeLe4n.ThreadId) :
    (finaliseThreadReleaseCores st tid).machine.coreRegs = st.machine.coreRegs := by
  rw [finaliseThreadReleaseCores_machine, MachineState.releaseThread,
    MachineState.releaseThreadOnCores_fields]

/-- **The carve covers** (WS-ZA ZA5.4 part 14), for every kind it makes: the
child's slot was empty and the object stored there is queued nowhere — a carved
TCB is inactive with empty links — and no other key input moved. -/
theorem untypedRetypeObject_stepCovers (e : CoreId) {src dst : CSpaceAddr}
    {childId : SeLe4n.ObjId} {req : CarveRequest} {st st' : SystemState}
    (hInv : st.objects.invExt) (hBi : boundSchedContextsPresent st)
    (hPlaced : placedThreadsHaveTcbs st)
    (hIdFresh : carveIdFresh st src childId)
    (h : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    stepCovers e st st' ∧ st'.objects.invExt := by
  obtain ⟨hFrame, hAbs, hUnq, hSched, hInv'⟩ :=
    untypedRetypeObject_keyFrameOffChild src dst childId req st st' hInv hIdFresh h
  exact ⟨stepCovers_of_freshSlot e hFrame hAbs hUnq hSched hBi hPlaced
    (untypedRetypeObject_residentCode hInv hIdFresh h) (untypedRetypeObject_coreRegs hInv hIdFresh h), hInv'⟩

/-- A carve keeps every placed thread's TCB: it moves no scheduler state, and
every slot but the fresh child's keeps its key inputs. -/
theorem untypedRetypeObject_preserves_placedThreadsHaveTcbs {src dst : CSpaceAddr}
    {childId : SeLe4n.ObjId} {req : CarveRequest} {st st' : SystemState}
    (hInv : st.objects.invExt) (hP : placedThreadsHaveTcbs st)
    (hIdFresh : carveIdFresh st src childId)
    (h : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    placedThreadsHaveTcbs st' := by
  obtain ⟨hFrame, hAbs, -, hSched, -⟩ :=
    untypedRetypeObject_keyFrameOffChild src dst childId req st st' hInv hIdFresh h
  intro c t ht
  rw [hSched] at ht
  have hT := hP c t ht
  have hne : t.toObjId ≠ childId := by
    intro hEq
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hT
    have := (SystemState.getTcb?_eq_some_iff _ _ _).mp hx
    rw [hEq, hAbs] at this; cases this
  have hk := congrArg Option.isSome (getTcb?_keyFields_of_keyInputsOf (hFrame _ hne))
  simp only [Option.isSome_map] at hk
  rw [hk]; exact hT

/-- A carve keeps every thread's bound scheduling context in the store: a
carved thread is unbound, and every other slot keeps its key inputs — a
thread's binding, and whether a slot holds a scheduling context. -/
theorem untypedRetypeObject_preserves_boundSchedContextsPresent {src dst : CSpaceAddr}
    {childId : SeLe4n.ObjId} {req : CarveRequest} {st st' : SystemState}
    (hInv : st.objects.invExt) (hP : boundSchedContextsPresent st)
    (hIdFresh : carveIdFresh st src childId)
    (h : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    boundSchedContextsPresent st' := by
  obtain ⟨hFrame, hAbs, -, -, -⟩ :=
    untypedRetypeObject_keyFrameOffChild src dst childId req st st' hInv hIdFresh h
  intro t tcb scId hT hB
  by_cases hC : t.toObjId = childId
  · exfalso
    obtain ⟨_, _, _, _, _, _, _, _, hWL, _⟩ :=
      untypedRetypeObject_ok_carved src dst childId req st st' hInv hIdFresh h
    rw [← hC, hT] at hWL
    cases req with
    | tcb dom core =>
      obtain ⟨tcb', hT', -, -, -, -, -, -, -, -, hUnb, -⟩ :=
        untypedRetypeObject_ok_tcb src dst childId dom core st st' hInv hIdFresh h
      rw [← hC, hT] at hT'
      cases hT'
      rw [hUnb] at hB; cases hB
    | _ => simp [CarveRequest.object, KernelObject.withoutLinks] at hWL
  · have hk := hFrame _ hC
    rw [hT] at hk
    cases hpre : st.objects[t.toObjId]? with
    | none => rw [hpre] at hk; simp [keyInputsOf] at hk
    | some o =>
      rw [hpre] at hk
      cases o with
      | tcb tcb0 =>
        simp only [keyInputsOf, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at hk
        obtain ⟨sc, hS⟩ := hP t tcb0 scId hpre (hk.2.2.1 ▸ hB)
        have hne : scId.toObjId ≠ childId := by
          intro hEq; rw [hEq, hAbs] at hS; cases hS
        have hk2 := hFrame _ hne
        rw [hS] at hk2
        cases hpost : st'.objects[scId.toObjId]? with
        | none => rw [hpost] at hk2; simp [keyInputsOf] at hk2
        | some o' =>
          rw [hpost] at hk2
          cases o' with
          | schedContext sc' => exact ⟨sc', rfl⟩
          | _ => simp [keyInputsOf] at hk2
      | _ => simp [keyInputsOf] at hk

/-- **WS-SX SX6.3 (D9): the `.untypedRetype` arm covers**: each carve of its
window covers (`untypedRetypeObject_stepCovers`), and each keeps what the next
carve's coverage reads — the object table, every bound scheduling context and
every placed thread's TCB. -/
theorem untypedRetypeFromCap_stepCovers (e : CoreId) {tid : SeLe4n.ThreadId}
    {ec : CoreId} {srcAddr : SeLe4n.CPtr} {root? : Option SeLe4n.CPtr}
    {args? : Except KernelError SeLe4n.Kernel.Architecture.SyscallArgDecode.UntypedRetypeArgs}
    {st st' : SystemState}
    (hInv : st.objects.invExt) (hBi : schedContextBindingBidirectional st)
    (hPlaced : placedThreadsHaveTcbs st)
    (hReady : st.retypeReady)
    (h : untypedRetypeFromCap tid ec srcAddr root? args? st = .ok ((), st')) :
    stepCovers e st st' ∧ st'.objects.invExt := by
  have hChain := untypedRetypeFromCap_chain hReady h
  have hKeep : ∀ {src dst : CSpaceAddr} {childId : SeLe4n.ObjId} {req : CarveRequest}
      {s s1 : SystemState},
      (s.objects.invExt ∧ boundSchedContextsPresent s ∧ placedThreadsHaveTcbs s) →
      carveIdFresh s src childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) →
      (s1.objects.invExt ∧ boundSchedContextsPresent s1 ∧ placedThreadsHaveTcbs s1) :=
    fun hP hF hC => ⟨untypedRetypeObject_preserves_objects_invExt hP.1 hF hC,
      untypedRetypeObject_preserves_boundSchedContextsPresent hP.1 hP.2.1 hF hC,
      untypedRetypeObject_preserves_placedThreadsHaveTcbs hP.1 hP.2.2 hF hC⟩
  have hP0 : st.objects.invExt ∧ boundSchedContextsPresent st ∧ placedThreadsHaveTcbs st :=
    ⟨hInv, hBi.boundSchedContextsPresent, hPlaced⟩
  exact ⟨hChain.rel (stepCovers_refl e) stepCovers_trans hKeep
      (fun hP hF hC => (untypedRetypeObject_stepCovers e hP.1 hP.2.1 hP.2.2 hF hC).1)
      (fun {s} _ _ => { stepCovers_refl e s with }) hP0,
    (hChain.preserves hKeep (fun _ hP => hP) hP0).1⟩

/-- **WS-SX SX53.2 part 6, part 8: the MakePool covers**: its carve of the pool
object is a retype window's, each carve of which covers, as the `.untypedRetype`
arm's do (`untypedRetypeFromCap_stepCovers`), and its table write keeps every
scheduling key (`capabilityKeyFrame_of_objects_scheduler_eq`). -/
theorem asidControlMakePoolFromCap_stepCovers (e : CoreId) {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {untyped? root? : Option SeLe4n.CPtr}
    {args? : Except KernelError AsidControlMakePoolArgs}
    (hInv : st.objects.invExt) (hBi : schedContextBindingBidirectional st)
    (hPlaced : placedThreadsHaveTcbs st) (hReady : st.retypeReady)
    (h : asidControlMakePoolFromCap tid untyped? root? args? st = .ok ((), st')) :
    stepCovers e st st' ∧ st'.objects.invExt := by
  obtain ⟨_, _, _, _, _, -, -, -, -, hA⟩ := asidControlMakePoolFromCap_ok h
  obtain ⟨s, k, oid, hChain, rfl⟩ := Architecture.asidControlMakePool_chain hReady hA
  have hKeep : ∀ {src dst : CSpaceAddr} {childId : SeLe4n.ObjId} {req : CarveRequest}
      {s s1 : SystemState},
      (s.objects.invExt ∧ boundSchedContextsPresent s ∧ placedThreadsHaveTcbs s) →
      carveIdFresh s src childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) →
      (s1.objects.invExt ∧ boundSchedContextsPresent s1 ∧ placedThreadsHaveTcbs s1) :=
    fun hP hF hC => ⟨untypedRetypeObject_preserves_objects_invExt hP.1 hF hC,
      untypedRetypeObject_preserves_boundSchedContextsPresent hP.1 hP.2.1 hF hC,
      untypedRetypeObject_preserves_placedThreadsHaveTcbs hP.1 hP.2.2 hF hC⟩
  have hP0 : st.objects.invExt ∧ boundSchedContextsPresent st ∧ placedThreadsHaveTcbs st :=
    ⟨hInv, hBi.boundSchedContextsPresent, hPlaced⟩
  have hI := (hChain.preserves hKeep (fun _ hP => hP) hP0).1
  exact stepCoversInv_trans
    (hChain.rel (stepCovers_refl e) stepCovers_trans hKeep
      (fun hP hF hC => (untypedRetypeObject_stepCovers e hP.1 hP.2.1 hP.2.2 hF hC).1)
      (fun {s} _ _ => { stepCovers_refl e s with }) hP0)
    ((capabilityKeyFrame_of_objects_scheduler_eq (st' := Architecture.withAsidPoolMade s k oid)
      hI rfl rfl).stepCoversInv (hRes := rfl) (hBank := banksKeptOffCore_of_eq rfl))

/-! ### The finalising destroyers -/

/-- WS-ZA ZA5.4 part 23: **an endpoint waiter's cancel covers**: the head pop
(`endpointQueuePopHead_keyFrame`, through `popHead_inPlace`) and the waiter's
rewrite move no key input and no scheduler field, and the wake raises the flag
of the core it queues on (`enqueueRunnableOnCore_covers`). -/
theorem storeEndpointWaiterCancelled_stepCovers (e : CoreId) (st : SystemState)
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (ep : Endpoint) (t : SeLe4n.ThreadId)
    (tcb : TCB) (hInv : st.objects.invExt) (hE : st.getEndpoint? endpointId = some ep)
    (hH : (endpointWaitQueue ep isReceiveQ).head = some t) (hT : st.getTcb? t = some tcb)
    (hC : endpointWaiterCancellable st endpointId t tcb = true) (faulted : Bool) :
    stepCovers e st
      (storeEndpointWaiterCancelled st endpointId isReceiveQ t tcb.queueNext faulted) := by
  obtain ⟨-, -, hG⟩ := endpointWaiterCancellable_parts hC
  have hEo := (SystemState.getEndpoint?_eq_some_iff st endpointId ep).mp hE
  have hTo := (SystemState.getTcb?_eq_some_iff st t tcb).mp hT
  have hH' : (if isReceiveQ then ep.receiveQ else ep.sendQ).head = some t := hH
  obtain ⟨hPop, -⟩ := popHead_inPlace st endpointId isReceiveQ ep t tcb hEo hH' hTo hG
  have hF1 := endpointQueuePopHead_keyFrame hInv hPop
  unfold storeEndpointWaiterCancelled storeEndpointWaiterFaulted storeEndpointWaiterRestarted
    wakeCancelledWaiter
  generalize storePopHead st endpointId isReceiveQ t tcb.queueNext = s1 at hPop hF1 ⊢
  -- A faulted waiter's `Inactive` write moves no key input and no scheduler field.
  split
  · exact stepCovers_of_keys_sched (keyInputsEq_trans hF1.1
      (keyInputsEq_updateTcb hF1.2.2 (f := faultedEndpointWaiterTcb) (fun _ => rfl)))
      (by rw [SystemState.updateTcb_scheduler, hF1.2.1])
  have hI2 := SystemState.updateTcb_preserves_objects_invExt s1 t cancelledEndpointWaiterTcb hF1.2.2
  have hK : keyInputsEq s1 (s1.updateTcb t cancelledEndpointWaiterTcb) :=
    keyInputsEq_updateTcb hF1.2.2 (fun _ => rfl)
  have hS : (s1.updateTcb t cancelledEndpointWaiterTcb).scheduler = st.scheduler := by
    rw [SystemState.updateTcb_scheduler, hF1.2.1]
  have h1 : stepCovers e st (s1.updateTcb t cancelledEndpointWaiterTcb) :=
    stepCovers_of_keys_sched (keyInputsEq_trans hF1.1 hK) hS
  exact stepCovers_trans h1
    ⟨enqueueRunnableOnCore_covers e (determineTargetCore (s1.updateTcb t cancelledEndpointWaiterTcb) t)
      _ t hI2, enqueueRunnableOnCore_monotone e _ _ t, enqueueRunnableOnCore_currentKept e _ _ _,
      residentKeptOffCore_of_eq (by rw [enqueueRunnableOnCore_machineEq]), banksKeptOffCore_of_eq (by rw [enqueueRunnableOnCore_machineEq]),
      (tcbsKept_enqueueRunnableOnCore _ _ _ hI2).residentTcbKept⟩

/-- WS-ZA ZA5.4 part 24: **a thread's endpoint cancel covers**: the removal
(`endpointQueueRemoveDual_keyFrame`, through `queueRemove_inPlace`) and the
thread's rewrite move no key input and no scheduler field. -/
theorem storeEndpointBlockedCancelled_stepCovers (e : CoreId) (st : SystemState)
    (en : SeLe4n.ObjId) (q : Bool) (t : SeLe4n.ThreadId) (ep : Endpoint) (tcb : TCB)
    (hInv : st.objects.invExt) (hT : st.getTcb? t = some tcb) (hE : st.getEndpoint? en = some ep)
    (hC : endpointBlockedCancellable st en q t ep tcb = true) :
    stepCovers e st (storeEndpointBlockedCancelled st en q t ep tcb) ∧
      (storeEndpointBlockedCancelled st en q t ep tcb).objects.invExt := by
  obtain ⟨-, -, hG, -⟩ := endpointBlockedCancellable_parts hC
  obtain ⟨hRem, -⟩ := queueRemove_inPlace st en q t ep tcb
    ((SystemState.getEndpoint?_eq_some_iff st en ep).mp hE)
    ((SystemState.getTcb?_eq_some_iff st t tcb).mp hT) hG
  have hF1 := endpointQueueRemoveDual_keyFrame hInv hRem
  unfold storeEndpointBlockedCancelled
  exact (hF1.trans (updateTcb_keyFrame _ t (f := cancelledEndpointWaiterTcb) (fun _ => rfl)
    hF1.2.2)).stepCoversInv

/-- WS-ZA ZA5.4 part 23: **a notification waiter's cancel covers**: the
cancellation (`cancelIpcBlocking_stepCovers`), then the wake. -/
theorem notificationWaiterCancel_stepCovers (e : CoreId) (st : SystemState)
    (t : SeLe4n.ThreadId) (tcb : TCB) (hInv : st.objects.invExt) :
    stepCovers e st (wakeCancelledWaiter (Lifecycle.Suspend.cancelIpcBlocking st t tcb) t) :=
  stepCovers_trans (cancelIpcBlocking_stepCovers e st t tcb hInv)
    ⟨enqueueRunnableOnCore_covers e _ _ t
      (Lifecycle.Suspend.cancelIpcBlocking_preserves_objects_invExt st t tcb hInv),
     enqueueRunnableOnCore_monotone e _ _ t, enqueueRunnableOnCore_currentKept e _ _ _,
     residentKeptOffCore_of_eq (by
       unfold wakeCancelledWaiter; rw [enqueueRunnableOnCore_machineEq]), banksKeptOffCore_of_eq (by
       unfold wakeCancelledWaiter; rw [enqueueRunnableOnCore_machineEq]),
     (tcbsKept_enqueueRunnableOnCore _ _ _
       (Lifecycle.Suspend.cancelIpcBlocking_preserves_objects_invExt st t tcb hInv)).residentTcbKept⟩

/-- **A finalised reply's pop off an unheld context, and its settle, cover**:
the pop (`returnUnheldSchedContext_stepCovers`), then a release-only write
(`settleReturnedContext_stepCovers`); the sever is a key frame
(`severUnheldSchedContext_keyFrame`). -/
theorem finaliseReplyUnheldPop_stepCovers (e : CoreId) (st : SystemState) (r : Reply)
    (c : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    stepCovers e st (finaliseReplyUnheldPop st r c) ∧
      (finaliseReplyUnheldPop st r c).objects.invExt := by
  rcases finaliseReplyUnheldPop_cases st r c with h | ⟨_, _, _, _, _, hOk, h⟩ |
      ⟨_, _, _, _, _, _, hOk, h⟩ <;> rw [h]
  · exact ⟨stepCovers_refl e st, hInv⟩
  · have p := returnUnheldSchedContext_stepCovers e hInv hOk
    exact ⟨stepCovers_trans p.1 (settleReturnedContext_stepCovers e _ _ _),
      SchedContextOps.settleReturnedContext_objects_invExt _ _ _ p.2⟩
  · have hF := severUnheldSchedContext_keyFrame hInv hOk
    have hM := severUnheldSchedContext_machine_eq hOk
    exact ⟨hF.stepCovers (by rw [hM]) (banksKeptOffCore_of_eq (by rw [hM])), hF.2.2⟩

/-- WS-ZA ZA5.4 parts 23–24: **the finalisation covers**, every step of it
(`finaliseFinalObject_closed`): each cancel's, the notification unbind's
(`unbindNotification_keyFrame`, through `unbindNotification_of_inPlace`), a
context's dequeue of its holder (`descheduleAtPlacement_stepCovers`), the
reservation unbind's (`cancelBoundDonationOnCore_stepCovers`), the suspend — the
deschedule wherever the thread is placed (`descheduleAtPlacement_stepCovers`),
then a mark that writes no key field (`updateTcb_keyFrame`) — the release of the
cores' holds on the thread, which writes no object and no scheduler field, a
context's reply-stack unlink (a reply and a context's head, neither a key
input), a reply's caller cancel — a head reply's with its loan returned and its
holder descheduled (`cancelIpcBlockingReclaimed_stepCovers`) — with its boost
reverted (`propagatePipChainCrossCore_stepCovers`), a stashed reply's unlink, a stash
that is no key input (`updateTcb_keyFrame`), and a reply's pop off an unheld
context with its settle (`finaliseReplyUnheldPop_stepCovers`). -/
theorem finaliseFinalObject_stepCovers (e : CoreId) (target : Nat) (st : SystemState)
    (hInv : st.objects.invExt) :
    stepCovers e st (finaliseFinalObject target st) ∧ (finaliseFinalObject target st).objects.invExt :=
  finaliseFinalObject_closed (fun s => stepCovers e st s ∧ s.objects.invExt)
    (fun en q s ep t tcb h hE hH hT hC =>
      ⟨stepCovers_trans h.1 (storeEndpointWaiterCancelled_stepCovers e s en q ep t tcb h.2 hE hH hT
          hC _),
        (FinaliseFrame.storeEndpointWaiterCancelled s en q t _ _ h.2).invExt⟩)
    (fun n s _ t tcb h _ _ _ hC =>
      ⟨stepCovers_trans h.1 (notificationWaiterCancel_stepCovers e s t tcb h.2),
        ((FinaliseFrame.notificationCancel s t tcb n h.2
          (notificationWaiterCancellable_blocked hC)).trans
          (FinaliseFrame.wakeCancelledWaiter _ t
            (FinaliseFrame.notificationCancel s t tcb n h.2
              (notificationWaiterCancellable_blocked hC)).invExt)).invExt⟩)
    (fun n s _ t h _ _ hCode hIn => by
      have hSpec := unbindNotification_of_inPlace s t hIn
      rw [hCode, Nat.add_sub_cancel] at hSpec
      exact stepCoversInv_trans h.1 (unbindNotification_keyFrame _ _ _ h.2 hSpec).stepCoversInv)
    (fun s t _ h _ _ _ _ =>
      have d := descheduleAtPlacement_stepCovers e s t h.2
      ⟨stepCovers_trans h.1 d.1, d.2⟩)
    (fun _ _ _ _ _ _ h _ _ _ _ hOk =>
      stepCoversInv_trans h.1 (cancelBoundDonationOnCore_stepCovers e h.2 hOk))
    (fun s _ t tcb _ h _ _ _ _ =>
      ⟨stepCovers_trans h.1 (cancelIpcBlocking_stepCovers e s t tcb h.2),
        Lifecycle.Suspend.cancelIpcBlocking_preserves_objects_invExt s t tcb h.2⟩)
    (fun s en q t ep tcb h hT hE hC =>
      stepCoversInv_trans h.1 (storeEndpointBlockedCancelled_stepCovers e s en q t ep tcb h.2 hT hE hC))
    (fun s t _ h _ _ _ _ _ =>
      have d := descheduleAtPlacement_stepCovers e s t h.2
      stepCoversInv_trans (stepCovers_trans h.1 d.1) (updateTcb_keyFrame _ t
        (f := finalisedSuspendMark) (fun _ => rfl) d.2).stepCoversInv)
    (fun s t h => by
      have hO := finaliseThreadReleaseCores_objects s t
      refine ⟨stepCovers_trans h.1 (stepCovers_of_scheduler_eq_residentKept
        (keyInputsEq_of_objects_eq hO) (finaliseThreadReleaseCores_scheduler s t)
        (fun c _ u hU => by
          rw [finaliseThreadReleaseCores_machine] at hU
          unfold MachineState.releaseThread at hU
          rw [MachineState.releaseThreadOnCores_residentOnCore] at hU
          split at hU
          · cases hU
          · exact hU)
        (banksKeptOffCore_of_eq (finaliseThreadReleaseCores_coreRegs s t))), ?_⟩
      rw [hO]; exact h.2)
    (fun s s1 x _ _ r h _ _ hR _ hS _ _ _ _ => by
      have hI1 := storeObject_preserves_objects_invExt s s1 _ _ h.2 hS
      have hK1 : keyInputsEq s s1 := keyInputsEq_storeObject h.2 hS (by
        rw [(SystemState.getReply?_eq_some_iff _ _ _).mp hR]; rfl)
      have hK2 : keyInputsEq s1 (s1.updateSchedContext ⟨x.val⟩ fun sc => { sc with scReply := none }) :=
        keyInputsEq_updateSchedContext hI1
      have hSch : (s1.updateSchedContext ⟨x.val⟩ fun sc => { sc with scReply := none }).scheduler =
          s.scheduler := by
        rw [SystemState.updateSchedContext_scheduler, storeObject_scheduler_eq s s1 _ _ hS]
      exact ⟨stepCovers_trans h.1 (stepCovers_of_keys_sched (keyInputsEq_trans hK1 hK2) hSch),
        SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hI1⟩)
    (fun s _ _ c t h _ _ _ _ => by
      have h1 := stepCovers_trans h.1 (cancelIpcBlockingReclaimed_stepCovers e s c t h.2)
      have hI1 := cancelIpcBlockingReclaimed_objects_invExt c t s
        (Lifecycle.Suspend.cancelIpcBlocking_preserves_objects_invExt s c t h.2)
      unfold finaliseReplyRevert
      cases t.blockingServer? with
      | none => exact ⟨h1, hI1⟩
      | some sv =>
        exact ⟨stepCovers_trans h1 (propagatePipChainCrossCore_stepCovers e _ _ _ sv hI1).1,
          (propagatePipChainCrossCore_stepCovers e _ _ _ sv hI1).2⟩)
    (fun s _ _ tid _ h _ _ e => e ▸
      stepCoversInv_trans h.1 ((updateTcb_keyFrame s tid (f := TCB.stashCleared) (fun _ => rfl)
        h.2).stepCoversInv (hRes := by rw [SystemState.updateTcb_machine]) (hBank := banksKeptOffCore_of_eq (by rw [SystemState.updateTcb_machine]))))
    ⟨fun s t h => ⟨stepCovers_trans h.1 (stepCovers_of_keys_sched
        (keyInputsEq_of_objectsAgreeOffYield (SystemState.cancelYieldTo_objectsAgreeOffYield s t h.2))
        (SystemState.cancelYieldTo_scheduler s t)
        (hRes := by rw [SystemState.cancelYieldTo_machine]) (hBank := banksKeptOffCore_of_eq (by rw [SystemState.cancelYieldTo_machine]))),
        SystemState.cancelYieldTo_preserves_objects_invExt _ _ h.2⟩,
     fun s c h => ⟨stepCovers_trans h.1 (stepCovers_of_keys_sched
        (keyInputsEq_of_objectsAgreeOffYield
          (SystemState.completeYieldFrom_objectsAgreeOffYield s c h.2))
        (SystemState.completeYieldFrom_scheduler s c)
        (hRes := by rw [completeYieldFrom_machine]) (hBank := banksKeptOffCore_of_eq (by rw [completeYieldFrom_machine]))),
        SystemState.completeYieldFrom_preserves_objects_invExt _ _ h.2⟩⟩
    (fun s w x _ h _ _ _ =>
      have hK : keyInputsEq s (s.mapTcbInPlace w TCB.serverForgotten) := fun oid => by
        rw [SystemState.objects_mapTcbInPlace]; split
        · cases s.objects[oid]? with
          | none => rfl
          | some o => cases o <;> rfl
        · rfl
      ⟨stepCovers_trans (stepCovers_trans h.1 (stepCovers_of_keys_sched hK rfl (hRes := rfl)
          (hBank := banksKeptOffCore_of_eq rfl))) (unlinkReplyWaiter_stepCovers e _ w x),
        SystemState.unlinkReplyWaiter_objects_invExt _ w x
          (SystemState.mapTcbInPlace_objects_invExt _ _ _ h.2)⟩)
    (fun s _ r c _ h _ _ _ _ => stepCoversInv_trans h.1 (finaliseReplyUnheldPop_stepCovers e s r c h.2))
    (fun s _ _ _ t h _ _ _ _ => stepCoversInv_trans h.1 (cutCancelledCallerHead_stepCovers e s t h.2))
    (fun s c h => stepCoversInv_trans h.1 ((unbindSchedContextNotification_keyFrame s c h.2).stepCoversInv
      (e := e) (hRes := by rw [unbindSchedContextNotification_machine])
      (hBank := banksKeptOffCore_of_eq (by rw [unbindSchedContextNotification_machine]))))
    target st ⟨stepCovers_refl e st, hInv⟩

/-- WS-ZA ZA6.32: a node's retire writes the tree's issued lines and the mask
alone, so it covers. -/
theorem setIrqLineSignal_stepCovers (e : CoreId) (st : SystemState) (line : Nat)
    (signal : Bool) (hInv : st.objects.invExt) :
    stepCovers e st (Architecture.setIrqLineSignal st line signal) ∧
      (Architecture.setIrqLineSignal st line signal).objects.invExt :=
  (capabilityKeyFrame_of_objects_scheduler_eq
    (st' := Architecture.setIrqLineSignal st line signal) hInv rfl rfl).stepCoversInv
    (hRes := rfl) (hBank := banksKeptOffCore_of_eq rfl)

theorem retireIrqNode_stepCovers (e : CoreId) (st : SystemState) (x : SeLe4n.ObjId)
    (hInv : st.objects.invExt) :
    stepCovers e st (retireIrqNode st x) ∧ (retireIrqNode st x).objects.invExt :=
  setIrqLineSignal_stepCovers e st _ false hInv

/-- WS-ZA ZA5.4 part 23: **the finalising delete covers**: the delete and the
page teardown move no key input and no scheduler field, the finalisation covers
(`finaliseFinalObject_stepCovers`), and so does the retire. -/
theorem cspaceDeleteSlotFinalising_stepCovers (e ec : CoreId) (addr : CSpaceAddr)
    (st st' : SystemState) (hB : finalisingDeleteBundle st)
    (hStep : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) :
    stepCovers e st st' ∧ st'.objects.invExt := by
  obtain ⟨st1, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' hStep
  have h1 : capabilityKeyFrame st st1 := cspaceDeleteSlot_keyInputsEq st st1 addr hB.1.2.1 hD
  have h2 := (h1.trans (finaliseDestroyedCapabilities_keyFrame ec _ _ st1 st2 h1.2.2 hF)).trans
    (releaseFinalRegistration_keyFrame (slotRetireTarget st addr.cnode addr.slot) st2
      (h1.trans (finaliseDestroyedCapabilities_keyFrame ec _ _ st1 st2 h1.2.2 hF)).2.2)
  have h3 := finaliseFinalObject_stepCovers e (slotRetireTarget st addr.cnode addr.slot)
    (releaseFinalRegistration (slotRetireTarget st addr.cnode addr.slot) st2) h2.2.2
  have hB3 := finaliseFinalObject_preserves_finalisingDeleteBundle
    (slotRetireTarget st addr.cnode addr.slot)
    (releaseFinalRegistration (slotRetireTarget st addr.cnode addr.slot) st2)
    (releaseFinalRegistration_closed finalisingDeleteBundle
      (fun _ _ _ hs hR => revokeService_preserves_finalisingDeleteBundle hs hR)
      (slotRetireTarget st addr.cnode addr.slot) st2
      (cspaceDeleteSlotTeardown_preserves_finalisingDeleteBundle hB hD hF))
  have hM2 : (releaseFinalRegistration (slotRetireTarget st addr.cnode addr.slot) st2).machine =
      st.machine := by
    rw [releaseFinalRegistration_machine,
      (finaliseDestroyedCapabilities_framed ec _ _ st1 st2 hF).2,
      (cspaceDeleteSlot_scheduler_machine addr st st1 hD).2]
  rcases retireFinalisedObject_cases ec (slotRetireTarget st addr.cnode addr.slot)
    (slotRetireRecorder st addr.cnode addr.slot) st2 with ⟨-, hE⟩ | ⟨-, hE⟩
  · rw [hE]
    have hk := h1.trans (finaliseDestroyedCapabilities_keyFrame ec _ _ st1 st2 h1.2.2 hF)
    have hM : st2.machine = st.machine := by
      rw [(finaliseDestroyedCapabilities_framed ec _ _ st1 st2 hF).2,
        (cspaceDeleteSlot_scheduler_machine addr st st1 hD).2]
    exact stepCoversInv_trans
      (hk.stepCovers (hRes := by rw [hM]) (hBank := banksKeptOffCore_of_eq (by rw [hM])))
      (retireIrqNode_stepCovers e st2 _ hk.2.2)
  · rw [hE]
    exact stepCoversInv_trans (stepCovers_trans (h2.stepCovers (hRes := by rw [hM2]) (hBank := banksKeptOffCore_of_eq (by rw [hM2]))) h3.1)
      (retireFinalObject_stepCovers e ec _ _ _ h3.2 hB3.1.1 hB3.2)

/-- What the delete loops carry: coverage from the start state, and the bundle
the delete carries. -/
def coversWithDeleteBundle (e : CoreId) (st s : SystemState) : Prop :=
  stepCovers e st s ∧ finalisingDeleteBundle s

/-- A finalising delete inside a loop extends the coverage and keeps the bundle. -/
theorem coversWithDeleteBundle.delete {e ec : CoreId} {st s s' : SystemState} {c : CSpaceAddr}
    (hQ : coversWithDeleteBundle e st s) (hD : cspaceDeleteSlotFinalising ec c s = .ok ((), s')) :
    coversWithDeleteBundle e st s' :=
  ⟨stepCovers_trans hQ.1 (cspaceDeleteSlotFinalising_stepCovers e ec c s s' hQ.2 hD).1,
    cspaceDeleteSlotFinalising_preserves_finalisingDeleteBundle ec c s s' hQ.2 hD⟩

/-- A finalisation inside a loop extends the coverage and keeps the bundle. -/
theorem coversWithDeleteBundle.finalise {e : CoreId} {st s : SystemState} (d : Nat)
    (hQ : coversWithDeleteBundle e st s) : coversWithDeleteBundle e st (finaliseFinalObject d s) :=
  ⟨stepCovers_trans hQ.1 (finaliseFinalObject_stepCovers e d s hQ.2.1.2.1).1,
    finaliseFinalObject_preserves_finalisingDeleteBundle d s hQ.2⟩

/-- WS-ZA ZA5.4 part 23: **the finalising revocation covers**, one finalising
delete at a time. -/
theorem cspaceRevokeCdtFinalising_stepCovers (e ec : CoreId) (addr : CSpaceAddr)
    (st st' : SystemState) (hB : finalisingDeleteBundle st)
    (hStep : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    stepCovers e st st' ∧ st'.objects.invExt :=
  have h := cspaceRevokeCdtFinalising_closed (coversWithDeleteBundle e st)
    (fun _ _ _ hQ hD => hQ.delete hD) (fun d _ hQ => hQ.finalise d)
    ⟨stepCovers_refl e st, hB⟩ hStep
  ⟨h.1, h.2.1.2.1⟩

/-- WS-ZA ZA5.4 part 26: **the zombie delete covers**, one finalising delete or
finalisation at a time. -/
theorem cspaceDeleteSlotZombie_stepCovers (e ec : CoreId) (addr : CSpaceAddr)
    (st st' : SystemState) (hB : finalisingDeleteBundle st)
    (hStep : cspaceDeleteSlotZombie ec addr st = .ok ((), st')) :
    stepCovers e st st' ∧ st'.objects.invExt :=
  have h := cspaceDeleteSlotZombie_closed (coversWithDeleteBundle e st)
    (fun _ _ _ hQ hD => hQ.delete hD) (fun d _ hQ => hQ.finalise d)
    ⟨stepCovers_refl e st, hB⟩ hStep
  ⟨h.1, h.2.1.2.1⟩

/-- WS-ZA ZA5.4 part 26: **the space change through the zombie delete covers**,
one finalising delete or finalisation at a time, then the plain space change
(`copyThreadSpaces_stepCovers`). -/
theorem copyThreadSpacesZombie_stepCovers (e ec : CoreId) (st st' : SystemState)
    (vtid : SeLe4n.ValidThreadId) (cnSrc vrSrc : CSpaceAddr) (cnData : UInt64) (fhSrc : CSpaceAddr) (hB : finalisingDeleteBundle st)
    (hStep : copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    stepCovers e st st' ∧ st'.objects.invExt := by
  rcases copyThreadSpacesZombie_cases hStep with h1 | ⟨s, hR, rfl | h2⟩
  · exact copyThreadSpaces_stepCovers e ec st st' vtid cnSrc vrSrc cnData fhSrc hB.1.2.1 hB.1.1 hB.2
      h1
  · have h := hR.closed (coversWithDeleteBundle e st)
      (fun _ _ _ hQ hD => hQ.delete hD) (fun d _ hQ => hQ.finalise d) ⟨stepCovers_refl e st, hB⟩
    exact ⟨h.1, h.2.1.2.1⟩
  · have h := hR.closed (coversWithDeleteBundle e st)
      (fun _ _ _ hQ hD => hQ.delete hD) (fun d _ hQ => hQ.finalise d) ⟨stepCovers_refl e st, hB⟩
    exact stepCoversInv_trans h.1
      (copyThreadSpaces_stepCovers e ec s st' vtid cnSrc vrSrc cnData fhSrc h.2.1.2.1 h.2.1.1 h.2.2
        h2)

/-- WS-ZA ZA6.9: **the Consumed invocation covers**: `setConsumed` moves no key
input and no scheduler field. -/
theorem schedContextConsumedOnCore_stepCovers (e : CoreId) {s : SeLe4n.SchedContextId}
    {c : CoreId} {st st' : SystemState} (hInv : st.objects.invExt)
    (h : schedContextConsumedOnCore s c st = .ok st') :
    stepCovers e st st' ∧ st'.objects.invExt := by
  obtain ⟨caller, -, rfl⟩ := schedContextConsumedOnCore_ok h
  exact ⟨stepCovers_of_keys_sched
      (keyInputsEq_of_objectsAgreeOffYield (SystemState.setConsumed_objectsAgreeOffYield st s caller hInv))
      (SystemState.setConsumed_scheduler st s caller),
    SystemState.setConsumed_preserves_objects_invExt _ _ _ hInv⟩

/-! ### The yieldTo invocation (WS-ZA ZA6.29) -/

/-- WS-ZA ZA6.29: **a step that keeps every core but `h`'s queue, current
thread and flag**: it queues nothing new on any other core and moves neither of
its slots. -/
def runSlotsKeptOffCore (h : CoreId) (pre post : SystemState) : Prop :=
  ∀ c, c ≠ h → (∀ t, post.queuedOn c t = true → pre.queuedOn c t = true) ∧
    post.scheduler.currentOnCore c = pre.scheduler.currentOnCore c ∧
    post.scheduler.reschedulePendingOnCore c = pre.scheduler.reschedulePendingOnCore c

theorem runSlotsKeptOffCore.trans {h : CoreId} {a b d : SystemState}
    (h₁ : runSlotsKeptOffCore h a b) (h₂ : runSlotsKeptOffCore h b d) :
    runSlotsKeptOffCore h a d := fun c hc =>
  let ⟨q1, c1, f1⟩ := h₁ c hc
  let ⟨q2, c2, f2⟩ := h₂ c hc
  ⟨fun t ht => q1 t (q2 t ht), c2.trans c1, f2.trans f1⟩

theorem runSlotsKeptOffCore_runRemove (S : SystemState) (h : CoreId) (x : SeLe4n.ThreadId) :
    runSlotsKeptOffCore h S (S.runRemoveOnCore h x) := fun c hc => by
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · rw [SystemState.runRemoveOnCore_queuedOn] at ht
    split at ht
    · cases ht
    · exact ht
  · simp [SchedulerState.setRunQueueOnCore, SchedulerState.setRunQueueEndsOnCore,
      SchedulerState.currentOnCore]
  · simp [SchedulerState.setRunQueueOnCore, SchedulerState.setRunQueueEndsOnCore,
      SchedulerState.reschedulePendingOnCore]

theorem runSlotsKeptOffCore_deschedule (S : SystemState) (h : CoreId) (x : SeLe4n.ThreadId) :
    runSlotsKeptOffCore h S (S.runDescheduleOnCore h x) := fun c hc => by
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · rw [SystemState.runDescheduleOnCore_queuedOn] at ht
    split at ht
    · cases ht
    · exact ht
  · rw [SystemState.runDescheduleOnCore_currentOnCore, if_neg (fun h' => hc h'.1)]
  · rw [SystemState.runDescheduleOnCore_scheduler,
      SchedulerState.markReschedulePendingOnCoreIf_reschedulePendingOnCore_ne _ _ _ _ (Ne.symm hc)]
    simp [SchedulerState.setCurrentOnCore, SchedulerState.setRunQueueOnCore,
      SchedulerState.setRunQueueEndsOnCore, SchedulerState.reschedulePendingOnCore]

theorem runSlotsKeptOffCore_enqueueHead (S : SystemState) (h : CoreId) (x : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) : runSlotsKeptOffCore h S (S.runEnqueueHeadOnCore h x p) :=
  fun c hc => by
  refine ⟨fun t ht => ?_, SystemState.runEnqueueHeadOnCore_currentOnCore _ _ _ _ _, ?_⟩
  · rw [SystemState.runEnqueueHeadOnCore_queuedOn] at ht
    split at ht
    · simp [hc] at ht
    · exact ht
  · rw [SystemState.runEnqueueHeadOnCore_scheduler]
    split <;> simp [SchedulerState.setRunQueueOnCore, SchedulerState.setRunQueueEndsOnCore,
      SchedulerState.reschedulePendingOnCore]

/-- **The unlinked branch's requeue covers**: it writes core `home`'s queue
alone and flags `home`. -/
theorem yieldToRequeue_stepCovers (e : CoreId) (S : SystemState) (home : CoreId)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    stepCovers e S (SchedContextOps.yieldToRequeue S home t p) := by
  unfold SchedContextOps.yieldToRequeue
  split
  · exact stepCovers_refl e S
  · have hK := (runSlotsKeptOffCore_runRemove S home t).trans
      (runSlotsKeptOffCore_enqueueHead _ home t p)
    have hA : SystemState.objectsAgreeOffRunLinks
        (((S.runRemoveOnCore home t).runEnqueueHeadOnCore home t p).markReschedulePendingOnCore
          home) S :=
      (SystemState.runEnqueueHeadOnCore_objectsAgreeOffRunLinks _ home t p).trans
        (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks S home t)
    have hCur : ∀ c, (((S.runRemoveOnCore home t).runEnqueueHeadOnCore home t
        p).markReschedulePendingOnCore home).scheduler.currentOnCore c =
          S.scheduler.currentOnCore c := fun c => by
      simp only [SystemState.markReschedulePendingOnCore_scheduler,
        SchedulerState.markReschedulePendingOnCore_currentOnCore,
        SystemState.runEnqueueHeadOnCore_currentOnCore]
      simp [SchedulerState.setRunQueueOnCore, SchedulerState.setRunQueueEndsOnCore,
        SchedulerState.currentOnCore]
    refine stepCovers_of_keys_slots (schedKeyView_of_objectsAgreeOffRunLinks hA)
      (budgetEligibleView_of_objectsAgreeOffRunLinks hA) (fun c hc => ?_) (fun c hc hp => ?_)
      (fun c _ x hx => by rw [hCur] at hx; exact hx)
    · by_cases hh : c = home
      · subst hh; exact Or.inl (by simp)
      · exact Or.inr ⟨fun x hx => (hK c hh).1 x hx, hCur c⟩
    · by_cases hh : c = home
      · subst hh; simp
      · rw [SystemState.markReschedulePendingOnCore_scheduler,
          SchedulerState.markReschedulePendingOnCore_reschedulePendingOnCore_ne _ _ _ (Ne.symm hh),
          (hK c hh).2.2]
        exact hp

/-- **The linked branch's writes before its scheduling point cover**: the link
writes no key input and no scheduler field; the dequeues and the two head
enqueues write core `e`'s queue and slot alone. -/
theorem yieldToLinkPrefix_stepCovers (S : SystemState) (e : CoreId) (s : SeLe4n.SchedContextId)
    (caller t : SeLe4n.ThreadId) (pC pT : SeLe4n.Priority) (hInv : S.objects.invExt) :
    stepCovers e S (SchedContextOps.yieldToLinkPrefix S e s caller t pC pT) := by
  have h1 : stepCovers e S (setYieldLink S s caller) :=
    stepCovers_of_keys_sched
      (keyInputsEq_of_objectsAgreeOffYield (SystemState.setYieldLink_objectsAgreeOffYield S s caller hInv))
      (SystemState.setYieldLink_scheduler S s caller)
      (hRes := by rw [SystemState.setYieldLink_eq_objects])
      (hBank := banksKeptOffCore_of_eq (by rw [SystemState.setYieldLink_eq_objects]))
  refine stepCovers_trans h1 ?_
  unfold SchedContextOps.yieldToLinkPrefix
  generalize setYieldLink S s caller = Y
  have hK := (((runSlotsKeptOffCore_runRemove Y e t).trans
    (runSlotsKeptOffCore_deschedule _ e caller)).trans
    (runSlotsKeptOffCore_enqueueHead _ e caller pC)).trans (runSlotsKeptOffCore_enqueueHead _ e t pT)
  have hA : SystemState.objectsAgreeOffRunLinks ((((Y.runRemoveOnCore e t).runDescheduleOnCore e
      caller).runEnqueueHeadOnCore e caller pC).runEnqueueHeadOnCore e t pT) Y :=
    (SystemState.runEnqueueHeadOnCore_objectsAgreeOffRunLinks _ e t pT).trans
      ((SystemState.runEnqueueHeadOnCore_objectsAgreeOffRunLinks _ e caller pC).trans
        ((SystemState.runDescheduleOnCore_objectsAgreeOffRunLinks _ e caller).trans
          (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks Y e t)))
  have hM : ((((Y.runRemoveOnCore e t).runDescheduleOnCore e caller).runEnqueueHeadOnCore e caller
      pC).runEnqueueHeadOnCore e t pT).machine = Y.machine := by
    simp only [SystemState.runEnqueueHeadOnCore_machine]
    unfold SystemState.runDescheduleOnCore
    simp only [SystemState.runRemoveOnCore_machine]
  exact stepCovers_of_local_slots (schedKeyView_of_objectsAgreeOffRunLinks hA)
    (budgetEligibleView_of_objectsAgreeOffRunLinks hA) (fun c hc => (hK c hc).1)
    (fun c hc => ⟨(hK c hc).2.1, (hK c hc).2.2⟩) (by rw [hM]) (banksKeptOffCore_of_eq (by rw [hM]))

/-- WS-ZA ZA6.29: **the yieldTo invocation covers**: the completion and
`setConsumed` move no key input and no scheduler field, the resume's
re-placement is a release-queue edit, the requeue flags the target's home core,
and the link's queue writes and its scheduling point are core `e`'s own. -/
theorem schedContextYieldToOnCore_stepCovers {e : CoreId} {s : SeLe4n.SchedContextId}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : SchedContextOps.schedContextYieldToOnCore s e st = .ok st') :
    stepCovers e st st' ∧ st'.objects.invExt := by
  obtain ⟨caller, -, t, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ :=
    SchedContextOps.schedContextYieldToOnCore_ok h
  have hInv1 := SystemState.completeYieldFrom_preserves_objects_invExt st s hInv
  have h1 : stepCovers e st (completeYieldFrom st s) :=
    stepCovers_of_keys_sched
      (keyInputsEq_of_objectsAgreeOffYield (SystemState.completeYieldFrom_objectsAgreeOffYield st s hInv))
      (SystemState.completeYieldFrom_scheduler st s)
      (hRes := by rw [SystemState.completeYieldFrom_eq_objects])
      (hBank := banksKeptOffCore_of_eq (by rw [SystemState.completeYieldFrom_eq_objects]))
  have h2 := releasePlace_stepCovers e (completeYieldFrom st s)
    (determineTargetCore (completeYieldFrom st s) t) s
  have hInv2 := SystemState.releasePlace_objects_invExt _
    (determineTargetCore (completeYieldFrom st s) t) s hInv1
  have hSet : ∀ X : SystemState, X.objects.invExt →
      stepCovers e X (setConsumed X s caller true) ∧ (setConsumed X s caller true).objects.invExt :=
    fun X hX => ⟨stepCovers_of_keys_sched
      (keyInputsEq_of_objectsAgreeOffYield (SystemState.setConsumed_objectsAgreeOffYield X s caller hX))
      (SystemState.setConsumed_scheduler X s caller),
      SystemState.setConsumed_preserves_objects_invExt _ _ _ hX⟩
  have hFirstTwo := stepCovers_trans h1 h2
  unfold SchedContextOps.yieldToBound
  dsimp only
  generalize (completeYieldFrom st s).releasePlace (determineTargetCore (completeYieldFrom st s) t) s
    = st2 at hFirstTwo hInv2 ⊢
  have hLink : ∀ pC pT, stepCovers e st2 (SchedContextOps.yieldToLink st2 e s caller t pC pT) ∧
      (SchedContextOps.yieldToLink st2 e s caller t pC pT).objects.invExt := fun pC pT =>
    have hPI := SchedContextOps.yieldToLinkPrefix_objects_invExt st2 e s caller t pC pT hInv2
    have hSgi := SchedContextOps.yieldToLink_sgi st2 e s caller t pC pT
    ⟨stepCovers_trans (yieldToLinkPrefix_stepCovers st2 e s caller t pC pT hInv2)
        (handleRescheduleSgiOnCore_stepCovers e _ _ hPI hSgi),
      handleRescheduleSgiOnCore_preserves_objects_invExt _ e _ hPI hSgi⟩
  have hFin : ∀ X : SystemState, stepCovers e st2 X ∧ X.objects.invExt →
      stepCovers e st X ∧ X.objects.invExt := fun X hX => ⟨stepCovers_trans hFirstTwo hX.1, hX.2⟩
  refine hFin _ ?_
  split
  · exact hSet _ hInv2
  · split
    · exact hSet _ hInv2
    · split
      · exact hSet _ hInv2
      · split
        · split
          · exact ⟨stepCovers_trans (yieldToRequeue_stepCovers e st2 _ t _)
              (hSet _ (SchedContextOps.yieldToRequeue_objects_invExt _ _ _ _ hInv2)).1,
              (hSet _ (SchedContextOps.yieldToRequeue_objects_invExt _ _ _ _ hInv2)).2⟩
          · exact hLink _ _
        · exact hSet _ hInv2

/-! ### The interrupt acknowledge (WS-ZA ZA6.32) -/

/-- WS-ZA ZA6.32: **the acknowledge covers**: it writes the line's mask and the
controller write it owes, no object, no scheduler field and no register bank. -/
theorem irqHandlerAck_stepCovers {e : CoreId} {line : Nat} {st st' : SystemState}
    (hInv : st.objects.invExt) (h : Architecture.irqHandlerAck line st = .ok ((), st')) :
    stepCovers e st st' ∧ st'.objects.invExt := by
  rw [Architecture.irqHandlerAck_ok h]
  exact (capabilityKeyFrame_of_objects_scheduler_eq (st' := Architecture.setInterruptLineMask st
      line false) hInv rfl rfl).stepCoversInv (hRes := rfl) (hBank := banksKeptOffCore_of_eq rfl)

/-- WS-ZA ZA6.32: **`seL4_IRQControl_Get` covers**: the line put at
`IRQSignal` writes the tree's issued lines and the mask, then the handler
capability's insert and its derivation edge. -/
theorem irqControlGet_stepCovers {e : CoreId} {control dst : CSpaceAddr} {line : Nat}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : irqControlGet control dst line st = .ok ((), st')) :
    stepCovers e st st' ∧ st'.objects.invExt := by
  obtain ⟨-, stI, hI, rfl⟩ := irqControlGet_ok h
  have k0 := capabilityKeyFrame_of_objects_scheduler_eq
    (st' := Architecture.setIrqLineSignal st line true) hInv rfl rfl
  have k1 := cspaceInsertSlot_keyFrame _ stI dst _ k0.2.2 hI
  have k2 := k1.trans (cdtRecord_keyFrame stI control dst .mint k1.2.2)
  have hM : (stI.cdtAddChild control dst .mint).machine =
      (Architecture.setIrqLineSignal st line true).machine := by
    rw [SystemState.cdtAddChild_machine, cspaceInsertSlot_preserves_machine _ _ _ _ hI]
  exact stepCoversInv_trans (k0.stepCovers (hRes := rfl) (hBank := banksKeptOffCore_of_eq rfl))
    (k2.stepCoversInv (hRes := by rw [hM]) (hBank := banksKeptOffCore_of_eq (by rw [hM])))

/-- WS-ZA ZA6.32: **`seL4_IRQHandler_SetNotification` covers**: the node slot's
finalising delete, then the copy. -/
theorem irqHandlerSetNotification_stepCovers {e ec : CoreId} {line : Nat} {src : CSpaceAddr}
    {st st' : SystemState} (hB : finalisingDeleteBundle st)
    (h : irqHandlerSetNotification ec line src st = .ok ((), st')) :
    stepCovers e st st' ∧ st'.objects.invExt := by
  obtain ⟨-, st1, -, -, -, hD, hC⟩ := irqHandlerSetNotification_ok hB.1.2.1 h
  have h1 := cspaceDeleteSlotZombie_stepCovers e ec _ st st1 hB hD
  exact stepCoversInv_trans h1.1 ((cspaceCopy_keyFrame _ _ _ _ _ h1.2 hC).stepCoversInv
    (hRes := by rw [cspaceCopy_machine_eq hC])
    (hBank := banksKeptOffCore_of_eq (by rw [cspaceCopy_machine_eq hC])))

/-- WS-ZA ZA6.32: **`seL4_IRQHandler_Clear` covers**: the node slot's
finalising delete. -/
theorem irqHandlerClear_stepCovers {e ec : CoreId} {line : Nat} {st st' : SystemState}
    (hB : finalisingDeleteBundle st) (h : irqHandlerClear ec line st = .ok ((), st')) :
    stepCovers e st st' ∧ st'.objects.invExt :=
  cspaceDeleteSlotZombie_stepCovers e ec _ st st' hB (irqHandlerClear_ok h).2

/-! ### The capability-only arms -/

/-- The fault retire then the resume covers. -/
theorem retiredResume_stepCovers {st st' : SystemState} {vtid : SeLe4n.ValidThreadId}
    {e : CoreId} {sgi : Option (CoreId × SgiKind)} (hInv : st.objects.invExt)
    (hU : Lifecycle.Suspend.resumeThreadOnCore (retirePendingFaultForResume st vtid.val) vtid e
      = .ok (st', sgi)) : stepCovers e st st' ∧ st'.objects.invExt :=
  stepCoversInv_trans ((retirePendingFaultForResume_keyFrame _ _ hInv).stepCovers
      (hRes := by rw [retirePendingFaultForResume_machine])
      (hBank := banksKeptOffCore_of_eq (by rw [retirePendingFaultForResume_machine])))
    (resumeThreadOnCore_stepCovers _ _ _ _ _ (retirePendingFaultForResume_keyFrame _ _ hInv).2.2 hU)

/-- WS-SX SX4: **the restart covers** — on each of its three arms. -/
theorem restartThreadOnCore_stepCovers {st st' : SystemState} {vtid : SeLe4n.ValidThreadId}
    {e : CoreId} {sgi : Option (CoreId × SgiKind)} (hInv : st.objects.invExt)
    (hU : Lifecycle.Suspend.restartThreadOnCore st vtid e = .ok (st', sgi)) :
    stepCovers e st st' ∧ st'.objects.invExt := by
  rcases Lifecycle.Suspend.restartThreadOnCore_cases hU with h | ⟨st1, _, hS, h⟩ | ⟨rfl, _⟩
  · exact retiredResume_stepCovers hInv h
  · have h1 := suspendThreadOnCore_stepCovers _ _ _ _ _ hInv hS
    exact stepCoversInv_trans h1.1 (retiredResume_stepCovers h1.2 h)
  · exact ⟨stepCovers_refl e _, hInv⟩

/-- **Every arm `dispatchCapabilityOnly` routes covers**, on the executing core,
under the bundle the finalising delete carries (`finalisingDeleteBundle`, from
which the binding reciprocity follows) and the placement facts — pre-state facts
the dispatch's invariant payoff consumes. -/
theorem dispatchCapabilityOnly_stepCovers {decoded : SyscallDecodeResult} {cap : Capability}
    {tid : SeLe4n.ThreadId} {ec : CoreId} {k : Kernel Unit} {st st' : SystemState}
    (hInv : st.objects.invExt) (hB : finalisingDeleteBundle st)
    (hPlaced : placedThreadsHaveTcbs st) (hReady : st.retypeReady)
    (hK : dispatchCapabilityOnly decoded cap tid ec = some k)
    (h : k st = .ok ((), st')) : stepCovers ec st st' ∧ st'.objects.invExt := by
  have hBi := hB.bidirectional
  unfold dispatchCapabilityOnly at hK
  cases hId : decoded.syscallId <;> rw [hId] at hK <;> simp only [Option.some.injEq,
    reduceCtorEq] at hK
  all_goals subst hK
  all_goals cases hT : cap.target <;> rw [hT] at h <;> dsimp only at h
  all_goals first | (cases h; done) | skip
  all_goals try unfold serviceEndpointArm at h
  all_goals try unfold tcbBindNotificationArm at h
  all_goals (repeat' split at h)
  all_goals first | (cases h; done) | skip
  all_goals try (dsimp only at h; repeat' split at h)
  all_goals first | (cases h; done) | skip
  all_goals try first
    | exact irqHandlerAck_stepCovers hInv h
    | exact irqHandlerClear_stepCovers hB h
    | exact irqControlGet_stepCovers hInv
        (irqControlGetFromCap_ok _ _ _ _ _ _ h).choose_spec.choose_spec.choose_spec.2.2.2
    | exact irqHandlerSetNotification_stepCovers hB
        (irqHandlerSetNotificationFromCap_ok _ _ _ _ _ _ h).choose_spec.choose_spec.2
    | exact cspaceDeleteSlotZombie_stepCovers _ _ _ _ _ hB h
    | exact cspaceRevokeCdtFinalising_stepCovers _ _ _ _ _ hB h
    | exact (mintReplyCapWithCdt_keyFrame _ _ _ _ hInv h).stepCoversInv
        (hRes := by rw [mintReplyCapWithCdt_machine_eq h]) (hBank := banksKeptOffCore_of_eq (by rw [mintReplyCapWithCdt_machine_eq h]))
    | exact (vspaceMapOrRemapFromFrameCap_keyFrame _ _ _ _ _ hInv h).stepCoversInv
    | exact (vspaceUnmapFrameCap_keyFrame _ _ _ _ hInv h).stepCoversInv
    | exact asidPoolAssignFromCap_stepCovers hInv h
    | exact asidControlMakePoolFromCap_stepCovers ec hInv hBi hPlaced hReady h
    | exact (capabilityKeyFrame_of_objects_scheduler_eq hInv
        (Architecture.vspaceUnifyInstructionPage_frame h).1
        (Architecture.vspaceUnifyInstructionPage_frame h).2.2.1).stepCoversInv
        (hRes := by rw [(Architecture.vspaceUnifyInstructionPage_frame h).2.2.2.1]) (hBank := banksKeptOffCore_of_eq (by rw [(Architecture.vspaceUnifyInstructionPage_frame h).2.2.2.1]))
    | exact (revokeServiceByRecordedRegistration_keyFrame hInv h).stepCoversInv
    | exact (schedControlConfigure_stepCovers _ _ _ _ _ _ _ _ _ _ hInv hBi h)
    | exact (schedContextBind_stepCovers _ _ _ _ _ hInv hBi h)
    | exact (schedContextBindNotification_keyFrame hInv h).stepCoversInv
        (hRes := by rw [schedContextBindNotification_machine h])
        (hBank := banksKeptOffCore_of_eq (by rw [schedContextBindNotification_machine h]))
    | exact (bindNotification_keyFrame _ _ _ _ hInv h).stepCoversInv
    | exact (schedContextUnbindNotificationObject_stepCovers hInv h)
    | exact (pageTableMap_keyFrame _ _ _ _ _ hInv h).stepCoversInv
    | exact (pageTableUnmap_keyFrame _ _ _ hInv h).stepCoversInv
    | (cases h; rename_i hU
       first
        | (rw [lookupServiceByRecordedRegistration_preserves_state _ _ _ _ hU]
           exact (writeCallReturnWord_keyFrame _ _ _ hInv).stepCoversInv
             (hRes := by rw [Architecture.writeCallReturnWord_machine]) (hBank := banksKeptOffCore_of_eq (by rw [Architecture.writeCallReturnWord_machine])))
        | exact (schedContextUnbindAllOnCore_stepCovers _ _ _ _ _ hInv hU)
        | exact (schedContextUnbindThreadObjectOnCore_stepCovers _ _ _ _ _ hInv hU)
        | exact (schedContextConsumedOnCore_stepCovers _ hInv hU)
        | exact (schedContextYieldToOnCore_stepCovers hInv hU)
        | exact (unbindNotification_keyFrame _ _ _ hInv hU).stepCoversInv
            (hRes := by rw [unbindNotification_machine_eq hU]) (hBank := banksKeptOffCore_of_eq (by rw [unbindNotification_machine_eq hU]))
        | exact (suspendThreadOnCore_stepCovers _ _ _ _ _ hInv hU)
        | exact restartThreadOnCore_stepCovers hInv hU
        | exact (setPriorityOnCore_stepCovers _ _ _ _ _ _ _ hInv hU)
        | exact (setMCPriorityOnCore_stepCovers _ _ _ _ _ _ _ hInv hU)
        | exact (setThreadCpuAffinityOnCore_stepCovers _ _ _ _ _ _ hInv hU)
        | exact setIPCBufferOp_stepCovers _ _ hB.1.2.1 hB.1.1 hB.2 hU
        | exact copyThreadSpacesZombie_stepCovers _ _ _ _ _ _ _ _ _ hB hU)
  all_goals
    exact untypedRetypeFromCap_stepCovers ec hInv hBi hPlaced hReady h

/-! ### The checked dispatcher -/

/-- Read a pair-returning transition's coverage off the equation that named its
result. -/
theorem stepCovers_of_pair_eq {α : Type} {e : CoreId} {st s : SystemState}
    {p : SystemState × α} {r : α}
    (hCov : stepCovers e st p.1 ∧ p.1.objects.invExt) (hEq : p = (s, r)) :
    stepCovers e st s ∧ s.objects.invExt := by
  subst hEq; exact hCov

/-- The tail every waking arm ends with: clear the woken receiver's stash, then
stage the delivered frames. -/
theorem stepCovers_clearStash_stage {e : CoreId} {st s st' : SystemState}
    {woken? : Option SeLe4n.ThreadId} {stage : SystemState → SystemState}
    (hS : stepCovers e st s) (hInv : s.objects.invExt)
    (hStage : ∀ x, x.objects.invExt → capabilityKeyFrame x (stage x))
    (h : (match clearWokenReceiverStash woken? s with
      | .error e => .error e
      | .ok ((), s') => .ok ((), stage s')) = (.ok ((), st') : Except KernelError (Unit × SystemState)))
    (hStageM : ∀ x, (stage x).machine.residentCode = x.machine.residentCode := by
      intro x; resident_frame)
    (hStageB : ∀ x, (stage x).machine.coreRegs = x.machine.coreRegs := by
      intro x; bank_frame) :
    stepCovers e st st' ∧ st'.objects.invExt := by
  split at h
  · cases h
  · rename_i s3 hClr
    cases h
    have hF := clearWokenReceiverStash_keyFrame woken? hInv hClr
    exact stepCoversInv_trans (stepCovers_trans hS hF.stepCovers)
      ((hStage _ hF.2.2).stepCoversInv (hRes := hStageM _)
        (hBank := banksKeptOffCore_of_eq (hStageB _)))

/-- **A reply holder's cancel covers** (seL4-MCS `cancelIPC` on the reply's
holder): the suspend's IPC cancel, the chain revert and the key-free
`Inactive` write. -/
theorem cancelReplyHolder_stepCovers (e : CoreId) (st : SystemState)
    (holder : SeLe4n.ThreadId) (ec : CoreId) (hInv : st.objects.invExt) :
    stepCovers e st (cancelReplyHolder st holder ec) ∧
      (cancelReplyHolder st holder ec).objects.invExt := by
  rcases cancelReplyHolder_cases st holder ec with h | ⟨tcb, -, -, h⟩
  · rw [h]; exact ⟨stepCovers_refl e st, hInv⟩
  · rw [h]
    have h1 : stepCovers e st (Lifecycle.Suspend.suspendCancelRevert st holder tcb ec) ∧
        (Lifecycle.Suspend.suspendCancelRevert st holder tcb ec).objects.invExt := by
      obtain ⟨h1, h1Inv⟩ := cancelIpcKeepingContexts_stepCovers e st holder tcb hInv
      unfold Lifecycle.Suspend.suspendCancelRevert
      dsimp only
      split
      · rename_i srv _
        have hc := propagatePipChainCrossCore_stepCovers e ec
          (Lifecycle.Suspend.cancelIpcKeepingContexts st holder tcb).objects.size _ srv h1Inv
        exact ⟨stepCovers_trans h1 hc.1, hc.2⟩
      · exact ⟨h1, h1Inv⟩
    obtain ⟨h1, h1Inv⟩ := h1
    exact ⟨stepCovers_trans h1 (stepCovers_of_keys_sched
        (keyInputsEq_updateTcb h1Inv (tid := holder)
          (f := fun t => { t with threadState := .Inactive }) (fun _ => rfl))
        (SystemState.updateTcb_scheduler _ _ _)),
      SystemState.updateTcb_preserves_objects_invExt _ holder _ h1Inv⟩

/-- **seL4-MCS `maybeDonateSchedContext` covers**, on a state where the binding
pair holds: the identity, or the bind's writes under seL4's guard
(`schedContextBindPerform_stepCovers`). -/
theorem maybeDonateSchedContext_stepCovers (e : CoreId) (st : SystemState) (n : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) (hBi : schedContextBindingBidirectional st) :
    stepCovers e st (maybeDonateSchedContext st n tid) ∧
      (maybeDonateSchedContext st n tid).objects.invExt :=
  maybeDonateSchedContext_induct (fun a b => stepCovers e a b ∧ b.objects.invExt) st n tid
    ⟨stepCovers_refl e st, hInv⟩
    (fun vS vT _ hA => schedContextBindPerform_stepCovers st vS vT e hInv hBi hA)

/-- **seL4's return on a running receiver covers**: the two object writes move
only the receiver's key, the flag on its running core only rises, and the key
hook flags every core the key change stales (`markKeyChangeFrom_covers`). -/
theorem schedContextReturnLinks_stepCovers (e : CoreId) (st : SystemState)
    (vS : SeLe4n.ValidObjId) (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    stepCovers e st (schedContextReturnLinks st vS tid) ∧
      (schedContextReturnLinks st vS tid).objects.invExt := by
  unfold schedContextReturnLinks
  split
  · exact ⟨stepCovers_refl e st, hInv⟩
  rename_i sc hSc hW
  have hScRaw : st.objects[vS.val]? = some (.schedContext sc) :=
    (SystemState.getSchedContext?_eq_some_iff st _ sc).mp hSc
  have hScRaw' : st.objects[(SeLe4n.SchedContextId.ofObjId vS.val).toObjId]? =
      some (.schedContext sc) := hScRaw
  split
  · exact ⟨stepCovers_refl e st, hInv⟩
  rename_i tcb hT
  dsimp only
  rw [markKeyChangeFor_markCandidacyGainFor_eq hT]
  generalize hAdm : SystemState.rewriteAdmissible_schedContext hSc { sc with boundThreadCode := 0 }
    = adm
  have hK1 : keyInputsEq st (st.rewriteObject vS.val _ adm) :=
    keyInputsEq_rewriteObject adm hInv (by rw [hScRaw']; rfl)
  have hInv1 := SystemState.rewriteObject_preserves_objects_invExt st _ _ adm hInv
  have hT1 : (st.rewriteObject vS.val _ adm).getTcb? tid = some tcb :=
    (SystemState.rewriteObject_schedContext_getTcb? st _ _ adm hInv _).trans hT
  have hInv2 := SystemState.updateTcb_preserves_objects_invExt
    (st.rewriteObject vS.val _ adm) tid
    (fun t => { t with scBindingScCode := 0, scBindingOwnerCode := 0 }) hInv1
  have hK2 := keyInputsEq.trans_keyInputsEqExcept hK1
    (keyInputsEqExcept_updateTcb (f := fun t => { t with
      scBindingScCode := 0, scBindingOwnerCode := 0 }) hInv1 (by rw [hT1]; rfl))
  have hA2 : SystemState.RunCoresAgree ((st.rewriteObject vS.val _ adm).updateTcb tid
      fun t => { t with scBindingScCode := 0, scBindingOwnerCode := 0 }) st :=
    SystemState.RunCoresAgree.trans (SystemState.RunCoresAgree.updateTcb hInv1 fun _ => rfl)
      (SystemState.RunCoresAgree.rewriteObject_not_tcb adm hInv
        (fun t h => by rw [hScRaw'] at h; cases h) (fun t h => by cases h))
  generalize hS2 : (st.rewriteObject vS.val _ adm).updateTcb tid
      (fun t => { t with scBindingScCode := 0, scBindingOwnerCode := 0 }) = S2 at hK2 hA2 hInv2
  have hSch2 : S2.scheduler = st.scheduler := by
    rw [← hS2]; simp only [SystemState.updateTcb_scheduler, SystemState.rewriteObject_scheduler]
  have hMach2 : S2.machine = st.machine := by
    rw [← hS2]; simp only [SystemState.updateTcb_machine, SystemState.rewriteObject_machine]
  -- The flag on the running core: the objects of `S2`, its scheduler but a flag.
  suffices key : ∀ S3 : SystemState, S3.objects = S2.objects →
      (∀ c, S3.scheduler.currentOnCore c = st.scheduler.currentOnCore c) →
      SystemState.RunCoresAgree S3 st →
      (∀ c, S2.scheduler.reschedulePendingOnCore c = true →
        S3.scheduler.reschedulePendingOnCore c = true) →
      S3.machine = st.machine →
      stepCovers e st (markKeyChangeFrom st S3 tid) ∧
        (markKeyChangeFrom st S3 tid).objects.invExt by
    split
    · rename_i c0 _
      refine key _ rfl (fun c => by simp [SystemState.markReschedulePendingOnCore, hSch2])
        ((SystemState.RunCoresAgree.of_objects rfl).trans hA2) (fun c hF => ?_) ?_
      simp only [SystemState.markReschedulePendingOnCore]
      by_cases hc : c0 = c
      · subst hc; simp
      · simpa [hc] using hF
      · simp only [SystemState.markReschedulePendingOnCore]; exact hMach2
    · exact key _ rfl (fun c => by rw [hSch2]) hA2 (fun _ h => h) hMach2
  intro S3 hObj3 hCur3 hRq3 hMono3 hMach3
  have hM : (markKeyChangeFrom st S3 tid).machine = st.machine :=
    (markKeyChangeFrom_extract_frame (fun s => s.machine) st S3 tid fun _ _ => rfl).trans hMach3
  have hK3 : keyInputsEqExcept tid st S3 :=
    hK2.trans_keyInputsEq (keyInputsEq_of_objects_eq hObj3)
  refine ⟨⟨markKeyChangeFrom_covers (fun t ht => ⟨schedKeyView_eq_of_keyInputsEqExcept hK3 ht,
      budgetEligibleView_eq_of_keyInputsEqExcept hK3 ht⟩)
      (fun c _ => Or.inr ⟨fun t ht => by rw [← hRq3.queuedOn]; exact ht, hCur3 c⟩),
    fun c _ hF => markKeyChangeFrom_reschedulePendingOnCore_mono _ _ _ _
      (hMono3 c (by rw [hSch2]; exact hF)),
    currentKeptOffCore_of_eq fun c _ => by rw [markKeyChangeFrom_currentOnCore, hCur3],
    residentKeptOffCore_of_eq (by rw [hM]), banksKeptOffCore_of_eq (by rw [hM]), ?_⟩, ?_⟩
  · refine ((tcbsKept.of_getTcb? (post := st.rewriteObject vS.val _ adm) fun t =>
        SystemState.rewriteObject_schedContext_getTcb? _ _ _ _ hInv t).trans ?_).residentTcbKept
    rw [← hS2] at hObj3
    exact (tcbsKept.updateTcb _ _ _ hInv1).trans
      ((tcbsKept.of_objects_eq hObj3).trans
        (tcbsKept.of_objects_eq (markKeyChangeFrom_objects _ _ _)))
  · rw [markKeyChangeFrom_objects, hObj3]; exact hInv2

/-- **The return covers**: seL4's three writes, then the purge, a write to the
release links alone. -/
theorem schedContextReturnPerform_stepCovers (e : CoreId) (st : SystemState)
    (vS : SeLe4n.ValidObjId) (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    stepCovers e st (schedContextReturnPerform st vS tid) ∧
      (schedContextReturnPerform st vS tid).objects.invExt :=
  let h := schedContextReturnLinks_stepCovers e st vS tid hInv
  ⟨stepCovers_trans h.1 (stepCovers_of_releaseOnlyWrite e
      (SchedContextOps.purgeReplenishment_releaseOnlyWrite _ _)
      (SchedContextOps.purgeReplenishment_agree _ _)),
    SchedContextOps.purgeReplenishment_objects_invExt _ _ h.2⟩

/-- **seL4-MCS `maybeReturnSchedContext` covers its reschedule writes**: the
identity, or seL4's writes and the purge (`schedContextReturnPerform_stepCovers`). -/
theorem maybeReturnSchedContext_stepCovers (e : CoreId) (st : SystemState) (n : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    stepCovers e st (maybeReturnSchedContext st n tid) ∧
      (maybeReturnSchedContext st n tid).objects.invExt :=
  maybeReturnSchedContext_induct (fun a b => stepCovers e a b ∧ b.objects.invExt) st n tid
    ⟨stepCovers_refl e st, hInv⟩
    (fun vS _ _ _ => schedContextReturnPerform_stepCovers e st vS tid hInv)

/-- **seL4's return from a running receiver covers**: the identity, or seL4's
writes (`schedContextReturnPerform_stepCovers`). -/
theorem receiveReturnSchedContext_stepCovers (e : CoreId) (blocks : Bool) (st : SystemState)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    stepCovers e st (receiveReturnSchedContext blocks st tid) ∧
      (receiveReturnSchedContext blocks st tid).objects.invExt :=
  receiveReturnSchedContext_induct (fun a b => stepCovers e a b ∧ b.objects.invExt) blocks st tid
    ⟨stepCovers_refl e st, hInv⟩
    (fun vS _ _ _ => schedContextReturnPerform_stepCovers e st vS tid hInv)


/-- The per-core reply-and-receive covers on its `.ok`: the reply leg, the
donation pop, the reply leg's capability transfer, seL4-MCS `receiveIPC`'s return,
the receive leg, the post-receive donation, the chain walk and the
staging. -/
theorem endpointReplyRecvOnCore_stepCovers (e : CoreId)
    {answer : Option Architecture.FaultReplyOutcome} {epId : SeLe4n.ObjId}
    {tid : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId}
    {msg : IpcMessage} {grant : Bool}
    {executingCore : CoreId} {st st' : SystemState} {summary : CapTransferSummary}
    (hInv : st.objects.invExt)
    (h : endpointReplyRecvAnsweringOnCore answer epId tid rid prevCaller msg grant executingCore st = .ok (summary, st')) :
    stepCovers e st st' ∧ st'.objects.invExt := by
  unfold endpointReplyRecvAnsweringOnCore at h
  dsimp only at h
  obtain ⟨hR, hRInv⟩ := endpointReplyOnCore_stepCovers e (replier := tid) (target := prevCaller)
    (msg := msg) (executingCore := executingCore) hInv
  revert h hR hRInv
  generalize endpointReplyOnCore tid prevCaller msg executingCore st = r1
  obtain ⟨st1, res1⟩ := r1
  cases res1 with
  | error _ => intro h; cases h
  | ok _ =>
  intro h hR hRInv
  dsimp only at h hR hRInv
  split at h
  · cases h
  rename_i ret st1q hPop
  obtain ⟨hP0, hP0Inv⟩ := replyRecvPopDonation_stepCovers e hRInv hPop
  -- The reply leg's capability transfer: a capability-key frame.
  obtain ⟨⟨xs, st1p⟩, hX⟩ := replyRecvReplyTransfer_ok answer st tid prevCaller grant st1q
  rw [hX] at h
  dsimp only at h
  have hXU := hX
  rw [replyRecvReplyTransfer_eq_receiveTransferCaps] at hXU
  have hXK := receiveTransferCaps_keyFrame hP0Inv hXU
  have hP := stepCovers_trans hP0 (hXK.stepCovers (congrArg MachineState.residentCode
    (receiveTransferCaps_preserves_machine hXU)) (banksKeptOffCore_of_eq
      (congrArg MachineState.coreRegs (receiveTransferCaps_preserves_machine hXU))))
  have hPInv : st1p.objects.invExt := hXK.2.2
  -- The caller is answered in the reply step (WS-SX SX32), before the receive leg.
  obtain ⟨hS1, hS1Inv⟩ : stepCovers e st1p (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo) ∧
      (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo).objects.invExt := by
    cases answer with
    | none =>
      have hK := stageDeliveredMessage_keyFrame st1p prevCaller xs.capInfo hPInv
      exact ⟨hK.stepCovers, hK.2.2⟩
    | some o => exact faultReplyApplyOnCore_stepCovers e st1p prevCaller o hPInv
  generalize replyRecvAnswerCaller answer st1p prevCaller xs.capInfo = st1a at hS1 hS1Inv h
  obtain ⟨hRt, hRtInv⟩ := receiveReturnSchedContext_stepCovers e true st1a tid hS1Inv
  obtain ⟨hV, hVInv⟩ := endpointReceiveDualWithCapsOnCore_stepCovers e (endpointId := epId)
    (receiver := tid) (replyId := some rid)
    (executingCore := executingCore) hRtInv
  revert h hV hVInv
  generalize endpointReceiveDualWithCapsOnCore epId tid (some rid) executingCore
    (receiveReturnSchedContext true st1a tid) = r2
  obtain ⟨st2, res2⟩ := r2
  cases res2 with
  | error _ => intro h; cases h
  | ok q =>
  obtain ⟨nextThread, summ, _⟩ := q
  intro h hV hVInv
  dsimp only at h hV hVInv
  split at h
  · cases h
  rename_i st3 hPost
  cases h
  obtain ⟨hD, hDInv⟩ := replyRecvPostReceiveDonation_stepCovers e hVInv hPost
  obtain ⟨hW, hWInv⟩ := applyReceiveLegPipHandoff_stepCovers e st3 tid nextThread
    ((recordedReplyServer? st prevCaller).getD tid) executingCore hDInv
  exact ⟨stepCovers_trans (stepCovers_trans (stepCovers_trans (stepCovers_trans
    (stepCovers_trans (stepCovers_trans hR hP) hS1) hRt) hV) hD) hW, hWInv⟩

/-- **seL4's `sendSignal` covers**, on a state where the binding pair holds: the
wake (`notificationSignalBoundOnCore_stepCovers`), then the donation to the thread
it woke, whose binding pair the wake left as it found it (the wake moves no
scheduling link: `notificationSignalBoundOnCore_schedLinkFrame`). -/
theorem sendSignalOnCore_stepCovers (e : CoreId)
    {n : SeLe4n.ObjId} {badge : SeLe4n.Badge}
    {c : CoreId} {st : SystemState} (hInv : st.objects.invExt)
    (hBi : schedContextBindingBidirectional st) :
    stepCovers e st (sendSignalOnCore n badge c st).1 ∧
      (sendSignalOnCore n badge c st).1.objects.invExt := by
  have hW := notificationSignalBoundOnCore_stepCovers e (notificationId := n) (badge := badge)
    (executingCore := c) hInv
  refine sendSignalOnCore_induct (fun s => stepCovers e st s ∧ s.objects.invExt) n
    badge c st hW
    (fun t _ _ _ => ?_)
  exact stepCoversInv_trans hW.1 (maybeDonateSchedContext_stepCovers e _ n t hW.2
    (schedContextBindingBidirectional.of_bindingLinksAgree
      (notificationSignalBoundOnCore_schedLinkFrame n badge c st hInv).binding hBi))

/-- **The declassifying dispatch covers**, on a state where the binding pair
holds: the declassifying signal, then seL4's `sendSignal` donation, whose
binding pair the signal left as it found it. -/
theorem notificationSignalDeclassifiedCrossCoreDispatch_stepCovers (e : CoreId)
    {ctx : GenericLabelingContext} {declPolicy : DeclassificationPolicy}
    {notificationId : SeLe4n.ObjId} {badge : SeLe4n.Badge} {c : CoreId} {st : SystemState}
    (hInv : st.objects.invExt) (hBi : schedContextBindingBidirectional st) :
    stepCovers e st (notificationSignalDeclassifiedCrossCoreDispatch ctx declPolicy
      notificationId badge c st).1 ∧
    (notificationSignalDeclassifiedCrossCoreDispatch ctx declPolicy notificationId badge
      c st).1.objects.invExt := by
  have hS := notificationSignalDeclassifiedOnCore_stepCovers e (ctx := ctx)
    (declPolicy := declPolicy) (notificationId := notificationId) (badge := badge) (c := c) hInv
  refine notificationSignalDeclassifiedCrossCoreDispatch_induct
    (fun s => stepCovers e st s ∧ s.objects.invExt) ctx declPolicy notificationId badge c st hS
    (fun t _ _ hOk => ?_)
  exact stepCoversInv_trans hS.1 (maybeDonateSchedContext_stepCovers e _ notificationId t hS.2
    (schedContextBindingBidirectional.of_bindingLinksAgree
      (notificationSignalDeclassifiedOnCore_bindingLinksAgree hOk hInv) hBi))

/-- The checked signal covers: a refused gate is the identity, a passed one is
the signal (`sendSignalOnCore`). -/
theorem notificationSignalBoundCrossCoreDispatchChecked_stepCovers (e : CoreId)
    {ctx : LabelingContext} {notificationId : SeLe4n.ObjId} {signaler : SeLe4n.ThreadId}
    {badge : SeLe4n.Badge} {executingCore : CoreId} {st : SystemState}
    (hInv : st.objects.invExt) (hBi : schedContextBindingBidirectional st) :
    stepCovers e st (notificationSignalBoundCrossCoreDispatchChecked ctx notificationId signaler
      badge executingCore st).1 ∧
    (notificationSignalBoundCrossCoreDispatchChecked ctx notificationId signaler
      badge executingCore st).1.objects.invExt :=
  notificationSignalBoundCrossCoreDispatchChecked_induct
    (fun s => stepCovers e st s ∧ s.objects.invExt) ctx notificationId signaler badge
    executingCore st ⟨stepCovers_refl e st, hInv⟩ (sendSignalOnCore_stepCovers e hInv hBi)

/-- **A completion's consumption, badge register and donation cover**, on a state
where the binding pair holds: neither the consumption nor the register write
moves a scheduling link, so the donation finds the pair as the completion was
handed it. -/
theorem completeSignalArm_consumed_stepCovers (e : CoreId) {ctx : LabelingContext}
    {notifId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId} (n : SeLe4n.ObjId)
    {st st1 : SystemState} {badge : SeLe4n.Badge} (hInv : st.objects.invExt)
    (hBi : schedContextBindingBidirectional st)
    (hW : notificationWaitCrossCoreDispatchChecked ctx notifId tid e st = (st1, .ok (some badge))) :
    stepCovers e st (maybeDonateSchedContext (Architecture.writeReturnFrameToTcb st1 tid
      (Architecture.badgeReturnFrame st1 tid badge)) n tid) ∧
      (maybeDonateSchedContext (Architecture.writeReturnFrameToTcb st1 tid
        (Architecture.badgeReturnFrame st1 tid badge)) n tid).objects.invExt := by
  have hW' := notificationWaitCrossCoreDispatchChecked_ok_inner hW
  obtain ⟨hS, hSInv⟩ := stepCovers_of_pair_eq
    (notificationWaitCrossCoreDispatchChecked_stepCovers e hInv) hW
  have hF : stepCovers e st1 (Architecture.writeReturnFrameToTcb st1 tid
      (Architecture.badgeReturnFrame st1 tid badge)) ∧
      (Architecture.writeReturnFrameToTcb st1 tid
        (Architecture.badgeReturnFrame st1 tid badge)).objects.invExt :=
    (writeReturnFrameToTcb_keyFrame st1 tid
      (Architecture.badgeReturnFrame st1 tid badge) hSInv).stepCoversInv
  refine stepCoversInv_trans (stepCovers_trans hS hF.1)
    (maybeDonateSchedContext_stepCovers e _ n tid hF.2 ?_)
  exact schedContextBindingBidirectional.of_bindingLinksAgree
    (completeSignalArm_donationPre_schedLinkFrame hInv hW').binding hBi

/-- A receive's busy-reply cancel covers. -/
theorem cancelRecvBusyReply_stepCovers (e : CoreId) (ctx : LabelingContext)
    (tid : SeLe4n.ThreadId) (gate : SyscallGate) (decoded : SyscallDecodeResult)
    (ec : CoreId) (st : SystemState) (hInv : st.objects.invExt) :
    stepCovers e st (cancelRecvBusyReply ctx tid gate decoded ec st) ∧
      (cancelRecvBusyReply ctx tid gate decoded ec st).objects.invExt := by
  unfold cancelRecvBusyReply
  split
  · exact ⟨stepCovers_refl e st, hInv⟩
  · exact cancelReplyHolder_stepCovers e st _ ec hInv

/-- **A reply-receive whose receive completes its bound notification is
covered**: the reply, then the wait's consumption and the badge register. -/
theorem replyRecvCompletesSignalArm_stepCovers (e : CoreId) {ctx : LabelingContext}
    {tid prevCaller : SeLe4n.ThreadId} {label : Nat} {msg : IpcMessage} {grant : Bool}
    {st st' : SystemState} (hInv : st.objects.invExt) (hP : schedContextBindingPair st)
    (h : replyRecvCompletesSignalArm ctx tid prevCaller label msg grant e st = .ok ((), st')) :
    stepCovers e st st' ∧ st'.objects.invExt := by
  obtain ⟨st1, hR, hOr⟩ := replyRecvCompletesSignalArm_cases h
  obtain ⟨hC, hCInv⟩ := replyTransferOnCoreChecked_stepCovers e hInv hR
  rcases hOr with rfl | ⟨st2, badge, _, _, hW, _, rfl⟩
  · exact ⟨hC, hCInv⟩
  · -- seL4-MCS: the reply returns a donated context first, so the receive's
    -- donation finds the binding pair the reply left.
    exact stepCoversInv_trans hC (completeSignalArm_consumed_stepCovers e _ hCInv
      (replyTransferOnCoreChecked_bindingPair hInv hP hR).1 hW)

/-- A receive run on its busy-reply-cancelled state covers: the cancel, the
dual-queue receive, the rendezvous hand-off and the two stagings.  The
`.receive` arm, and the `.replyRecv` arm whose reply is skipped. -/
theorem receiveResolvedArm_cancelled_stepCovers (e : CoreId) {ctx : LabelingContext}
    {decoded : SyscallDecodeResult} {tid : SeLe4n.ThreadId} {gate : SyscallGate}
    {epId : SeLe4n.ObjId} {st st' : SystemState} (hInv : st.objects.invExt)
    (hBi : schedContextBindingBidirectional st)
    (h : receiveResolvedArm ctx decoded gate tid epId e
      (cancelRecvBusyReply ctx tid gate decoded e st) = .ok ((), st')) :
    stepCovers e st st' ∧ st'.objects.invExt := by
  unfold receiveResolvedArm at h
  obtain ⟨hC, hCInv⟩ := cancelRecvBusyReply_stepCovers e ctx tid gate decoded e st hInv
  have hBiC := cancelRecvBusyReply_bidirectional (ctx := ctx) (tid := tid) (gate := gate)
    (decoded := decoded) (ec := e) hInv hBi
  generalize cancelRecvBusyReply ctx tid gate decoded e st = stC at h hC hCInv hBiC
  by_cases hSig : receiveCompletesSignal ctx stC tid = true
  · -- seL4-MCS `receiveIPC`: the bound notification is active, so the receive
    -- completes it -- the wait's consumption, then the badge register written.
    cases hRes : resolveRecvReplyId gate decoded stC with
    | error _ => rw [hRes] at h; cases h
    | ok r =>
    rw [hRes] at h
    simp only [hSig, ↓reduceIte] at h
    obtain ⟨st1, badge, hW, _, hPost⟩ := completeSignalArm_consumes hSig h
    subst hPost
    exact stepCoversInv_trans hC (completeSignalArm_consumed_stepCovers e _ hCInv hBiC hW)
  simp only [Bool.not_eq_true] at hSig
  by_cases hNb : receiveFindsNothing (Syscall.wordReceiveBlocks (callerSyscallWord stC tid)) stC
      epId = true
  · -- WS-SX SX7.2: `NBRecv` with no sender waiting writes the badge register.
    cases hRes : resolveRecvReplyId gate decoded stC with
    | error _ => rw [hRes] at h; cases h
    | ok r =>
    rw [hRes] at h
    simp only [hSig, Bool.false_eq_true, hNb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq,
      true_and] at h
    subst h
    exact stepCoversInv_trans hC (writeReturnFrameToTcb_keyFrame _ _ _ hCInv).stepCoversInv
  simp only [Bool.not_eq_true] at hNb
  split at h
  · cases h
  simp only [hSig, hNb, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i st1 dequeued summ sgi hRecv
    split at h
    · cases h
    rename_i stDon hHand
    cases h
    -- seL4-MCS `receiveIPC`'s `maybeReturnSchedContext`, before the endpoint.
    obtain ⟨hRt, hRtInv⟩ := receiveReturnSchedContext_stepCovers e
      (Syscall.wordReceiveBlocks (callerSyscallWord stC tid)) stC tid hCInv
    obtain ⟨hV, hVInv⟩ := stepCovers_of_pair_eq
      (endpointReceiveDualWithCapsOnCore_stepCovers e hRtInv) hRecv
    obtain ⟨hD, hDInv⟩ := applyReceiveRendezvousHandoff_stepCovers e hVInv hHand
    have hS2 := stageDeliveredMessage_keyFrame _ tid summ.capInfo hDInv
    exact stepCoversInv_trans
      (stepCovers_trans (stepCovers_trans (stepCovers_trans hC hRt) hV) hD)
      hS2.stepCoversInv
  · cases h

/-- **Every arm `dispatchWithCapChecked` routes covers** on the executing core,
the capability-only arms it delegates included. -/
theorem dispatchWithCapChecked_stepCovers (e : CoreId) {ctx : LabelingContext}
    {decoded : SyscallDecodeResult} {tid : SeLe4n.ThreadId}
    {gate : SyscallGate} {cap : Capability} {st st' : SystemState} (hInv : st.objects.invExt)
    (hB : finalisingDeleteBundle st)
    (hPlaced : placedThreadsHaveTcbs st) (hReady : st.retypeReady)
    (h : dispatchWithCapChecked ctx decoded tid e gate cap st = .ok ((), st')) :
    stepCovers e st st' ∧ st'.objects.invExt := by
  unfold dispatchWithCapChecked at h
  cases hC : dispatchCapabilityOnly decoded cap tid e with
  | some k =>
    rw [hC] at h
    exact dispatchCapabilityOnly_stepCovers hInv hB hPlaced hReady hC (dispatchCapabilityOnlyChecked_ok hC h)
  | none =>
  rw [hC] at h
  dsimp only at h
  cases hId : decoded.syscallId <;> rw [hId] at h <;> dsimp only at h
  all_goals first | (cases h; done) | skip
  case none.auditRead =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    rename_i hA
    cases h
    rw [auditReadFromCore_frame _ _ _ _ _ _ _ hA]
    exact (writeCallReturnWord_keyFrame _ _ _ hInv).stepCoversInv
      (hRes := by rw [Architecture.writeCallReturnWord_machine])
      (hBank := banksKeptOffCore_of_eq (by rw [Architecture.writeCallReturnWord_machine]))
  case none.auditDrain =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    rename_i hA
    cases h
    unfold auditDrainVisiblePrefix at hA
    split at hA
    · cases hA
      refine stepCoversInv_trans (stepCovers_of_scheduler_eq (keyInputsEq_of_objects_eq rfl) rfl) ?_
      apply capabilityKeyFrame.stepCoversInv
      all_goals first
        | exact writeCallReturnWord_keyFrame _ _ _ (by exact hInv)
        | rw [Architecture.writeCallReturnWord_machine]
        | exact banksKeptOffCore_of_eq (by rw [Architecture.writeCallReturnWord_machine])
    · cases hA
  all_goals
    cases hT : cap.target <;> rw [hT] at h <;> dsimp only at h
  all_goals first | (cases h; done) | skip
  case none.send.object epId =>
    by_cases hNb : sendDropsMessage ctx (Syscall.wordSendBlocks (callerSyscallWord st tid)) st tid
        epId = true
    · -- WS-SX SX7.2: `NBSend` with no receiver waiting writes nothing.
      simp only [hNb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq, true_and] at h
      subst h
      exact ⟨stepCovers_refl e st, hInv⟩
    simp only [Bool.not_eq_true] at hNb
    simp only [hNb, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    rename_i hSend
    obtain ⟨hS, hSInv⟩ := stepCovers_of_pair_eq
      (endpointSendCrossCoreDispatchChecked_stepCovers e hInv) hSend
    exact stepCovers_clearStash_stage hS hSInv
      (fun x hx => stageWokenDelivery_keyFrame x _ _ hx) h
  case none.receive.object epId =>
    split at h
    · cases h
    exact receiveResolvedArm_cancelled_stepCovers e hInv hB.bidirectional h
  case none.call.object epId =>
    split at h
    · rename_i hCall
      cases h
      obtain ⟨hS, hSInv⟩ := stepCovers_of_pair_eq
        (endpointCallCrossCoreDispatchChecked_stepCovers e hInv) hCall
      exact stepCoversInv_trans hS (stageWokenDelivery_keyFrame _ _ _ hSInv).stepCoversInv
    · cases h
  case none.reply.replyCap rid =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    exact replyTransferOnCoreChecked_stepCovers e hInv h
  case none.cspaceMint.object cnodeId =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    all_goals
      unfold cspaceMintChecked at h
      dsimp only at h
      split at h
      · exact (cspaceMintWithCdt_keyFrame _ _ _ _ _ _ hInv h).stepCoversInv
          (hRes := by rw [cspaceMintWithCdt_machine_eq h]) (hBank := banksKeptOffCore_of_eq (by rw [cspaceMintWithCdt_machine_eq h]))
      · cases h
  case none.cspaceCopy.object cnodeId =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    unfold cspaceCopyChecked at h
    dsimp only at h
    split at h
    · exact (cspaceCopy_keyFrame _ _ _ _ _ hInv h).stepCoversInv
        (hRes := by rw [cspaceCopy_machine_eq h]) (hBank := banksKeptOffCore_of_eq (by rw [cspaceCopy_machine_eq h]))
    · cases h
  case none.cspaceMove.object cnodeId =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    unfold cspaceMoveChecked at h
    dsimp only at h
    split at h
    · exact (cspaceMove_keyFrame _ _ _ _ hInv h).stepCoversInv
        (hRes := by rw [cspaceMove_machine_eq h]) (hBank := banksKeptOffCore_of_eq (by rw [cspaceMove_machine_eq h]))
    · cases h
  case none.serviceRegister.serviceRegistry _ =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    replace h := serviceEndpointArm_ok h
    obtain ⟨_, epId, -, h⟩ := h
    try dsimp only at h
    unfold registerServiceChecked at h
    split at h
    · exact (registerService_keyFrame hInv h).stepCoversInv
        (hRes := by rw [registerService_preserves_machine _ _ _ h]) (hBank := banksKeptOffCore_of_eq (by rw [registerService_preserves_machine _ _ _ h]))
    · cases h
  case none.notificationSignal.object notifId =>
    try dsimp only at h
    split at h
    · rename_i hSig
      obtain ⟨hS, hSInv⟩ := stepCovers_of_pair_eq
        (notificationSignalBoundCrossCoreDispatchChecked_stepCovers e hInv hB.bidirectional) hSig
      cases h
      exact ⟨hS, hSInv⟩
    · cases h
  case none.notificationWait.object notifId =>
    by_cases hNb : waitFindsNothing ctx (Syscall.wordReceiveBlocks (callerSyscallWord st tid)) st tid
        notifId = true
    · -- WS-SX SX7.2: `NBWait` with nothing pending writes the badge register.
      simp only [hNb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq, true_and] at h
      subst h
      exact stepCoversInv_trans (stepCovers_refl e st)
        (writeReturnFrameToTcb_keyFrame _ _ _ hInv).stepCoversInv
    simp only [Bool.not_eq_true] at hNb
    simp only [hNb, Bool.false_eq_true, ↓reduceIte] at h
    unfold completeSignalArm at h
    split at h
    · rename_i hW
      cases h
      exact completeSignalArm_consumed_stepCovers e _ hInv hB.bidirectional hW
    · rename_i hW
      cases h
      have hC := stepCovers_of_pair_eq (notificationWaitCrossCoreDispatchChecked_stepCovers e hInv) hW
      exact stepCoversInv_trans hC.1 (maybeReturnSchedContext_stepCovers e _ _ _ hC.2)
    · cases h
  case none.replyRecv.object epId =>
    split at h
    · cases h
    split at h
    · exact receiveResolvedArm_cancelled_stepCovers e hInv hB.bidirectional h
    -- the reply's resolution: refused, a reply with no caller (the receive
    -- runs, as on a skipped reply), or a caller to answer
    split at h
    · cases h
    · exact receiveResolvedArm_cancelled_stepCovers e hInv hB.bidirectional h
    repeat' split at h
    -- WS-SX SX33: a refused reply runs the receive alone, as the skip does
    all_goals first | (cases h; done) | (exact receiveResolvedArm_cancelled_stepCovers e hInv hB.bidirectional h) | skip
    · exact replyRecvCompletesSignalArm_stepCovers e hInv
        (schedContextBindingPair_of_consistent hB.2.binding hB.1.1.donationOwnerValid) h
    rename_i summ stR hRR
    cases h
    obtain ⟨hS, hSInv⟩ := endpointReplyRecvOnCore_stepCovers e hInv (replyRecvTransferOnCore_ok hRR).2
    exact stepCoversInv_trans hS (stageDeliveredMessage_keyFrame _ tid _ hSInv).stepCoversInv
  case none.declassify.auditTrail code =>
    split at h
    · cases h
    unfold declassifyObjectFromCore at h
    repeat' split at h
    all_goals first | (cases h; done) | skip
    rw [(authorizeDeclassificationOnCore_frame _ _ _ _ _ _ _ _ _ h).1]
    exact ⟨stepCovers_of_scheduler_eq (keyInputsEq_of_objects_eq rfl) rfl, hInv⟩
  case none.declassifySignal.auditTrail code =>
    split at h
    · cases h
    try dsimp only at h
    split at h
    · rename_i hSig
      obtain ⟨hS, hSInv⟩ := stepCovers_of_pair_eq
        (notificationSignalDeclassifiedCrossCoreDispatch_stepCovers e hInv hB.bidirectional) hSig
      cases h
      exact ⟨hS, hSInv⟩
    · cases h

/-! ### The checked syscall dispatch -/

theorem syscallResolveCap_state {gate : SyscallGate} {st st' : SystemState} {cap : Capability}
    (h : syscallResolveCap gate st = .ok (cap, st')) : st' = st := by
  unfold syscallResolveCap at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

/-- **The checked dispatch covers** on the executing core: the capability
resolution reads, the routed arm covers, and the taint pass writes the taint
ledger alone.  The yield's charge may release a ready refill (WS-ZA ZA6.4), so it
reads that the executing core's current thread is on no queue (`hAwayCur`,
which `currentDequeuedUnique` gives between scheduling points). -/
theorem dispatchSyscallChecked_stepCovers {ctx : LabelingContext}
    {decoded : SyscallDecodeResult} {tid : SeLe4n.ThreadId} {e : CoreId}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (hB : finalisingDeleteBundle st)
    (hPlaced : placedThreadsHaveTcbs st) (hReady : st.retypeReady)
    (hAwayCur : ∀ t, st.scheduler.currentOnCore e = some t → ∀ c, st.queuedOn c t = false)
    (h : dispatchSyscallChecked ctx decoded tid e st = .ok ((), st')) :
    stepCovers e st st' ∧ st'.objects.invExt := by
  unfold dispatchSyscallChecked at h
  split at h
  · cases h
  -- WS-ZA ZA4.3: the capability-free yield runs before any lookup.
  by_cases hY : decoded.syscallId = .yield
  · simp only [hY, ↓reduceIte, dispatchYield] at h
    split at h
    · cases h
    · rename_i hYieldOk
      cases h
      exact yieldOnCore_stepCovers st _ e hInv hB.bidirectional hAwayCur hYieldOk
  simp only [hY, ↓reduceIte] at h
  split at h <;> try (cases h; done)
  split at h
  · cases h
  rename_i stPost hD
  cases h
  suffices hP : stepCovers e st stPost ∧ stPost.objects.invExt from
    ⟨stepCovers_trans hP.1 (stepCovers_of_scheduler_eq
        (keyInputsEq_of_objectsAgreeOffTaint (checkedArmTaint_objectsAgreeOffTaint _))
        (checkedArmTaint_scheduler _)),
      checkedArmTaint_invExt hP.2⟩
  obtain ⟨-, cap, -, -, -, hD⟩ := dispatchSyscallArmChecked_ok hD
  exact dispatchWithCapChecked_stepCovers e hInv hB hPlaced hReady hD

/-- **The checked syscall entry covers** on the executing core: the register
read and the decode read, and the IPC-buffer fill writes one core's TLB. -/
theorem syscallEntryChecked_stepCovers {ctx : LabelingContext}
    {layout : SeLe4n.SyscallRegisterLayout} {e : CoreId} {regCount : Nat}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (hB : finalisingDeleteBundle st) (hPlaced : placedThreadsHaveTcbs st)
    (hReady : st.retypeReady)
    (hAwayCur : ∀ t, st.scheduler.currentOnCore e = some t → ∀ c, st.queuedOn c t = false)
    (h : syscallEntryChecked ctx layout e regCount st = .ok ((), st')) :
    stepCovers e st st' ∧ st'.objects.invExt := by
  unfold syscallEntryChecked at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i tid hCur
  split at h
  · cases h
  rename_i regs s hLk
  split at h
  · cases h
  rename_i decoded hDec
  have hD := dispatchSyscallChecked_stepCovers (st := st) hInv
    (finalisingDeleteBundle.of_objects_scheduler_eq (s := st) rfl rfl hB) hPlaced hReady
    (fun t ht c => hAwayCur t ht c)
    h
  exact ⟨⟨hD.1.1, hD.1.2, hD.1.3, hD.1.4, hD.1.5, hD.1.6⟩, hD.2⟩

end SeLe4n.Kernel
