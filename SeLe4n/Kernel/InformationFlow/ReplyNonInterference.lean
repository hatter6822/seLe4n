-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.CallNonInterference
import SeLe4n.Kernel.ContextLenders.Reply
import SeLe4n.Kernel.ReplyStepCNodeSlotsKept
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyNI
import SeLe4n.Kernel.IPC.CrossCore.CancellationNI

/-!
# The reply arm, stated over its operation

The projection of the checked `.reply` arm's operation (WS-SX SX52): the
checked reply transfer (`replyTransferOnCoreChecked`) at a hidden replier the
reply gate admitted (`replyTransferOnCoreChecked_preserves_projection`).  The
reply gate is one-way, from the replier to the caller, so the caller is hidden
with the replier.

* **The leg** (`endpointReplyOnCore`): the caller's delivery and wake, its
  answered frame taken off the reply stack, and the caller unlinked from its
  server's reply-waiter queue, on both of the caller's recorded-server cases.
* **The donation return** (`applyReplyDonationOnCore`): the context the
  answered frame heads is hidden, because the answered caller lent it and a
  lender carries its context's label (`answeredFrame_labelEq`, read across
  the leg's links shrink); the thread holding it is hidden under equal binding
  labels.
* **The inheritance revert** from the recorded server, which the caller's
  blocking edge names, so the blocking-chain labelling hides it.
* **The fault branch** (`faultReplyOnCore`): the reply leg, then the restart
  frame or the abandon, writes of the hidden caller.
* **The transfer** (`replyTransferCaps`) at the state the dispatch leaves,
  whose CNodes are the pre-state's; its CNodes are taken hidden
  (`capTransferHidden`, the hidden-target kind the authority policy derives,
  D81).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency

section ReplyProjection

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **The reply leg (`endpointReplyOnCore`) is invisible** at a hidden caller,
whatever server the caller records: the delivery and the wake write the
caller, the frame removal writes the caller and its reply objects' stack and
caller links, and the reply-waiter unlink writes only queue links. -/
theorem endpointReplyOnCore_preserves_projection {replier target : SeLe4n.ThreadId}
    {msg : IpcMessage} {c : CoreId} {st : SystemState}
    (hTH : threadObservable ctx observer target = false)
    (hTO : objectObservable ctx observer target.toObjId = false)
    (hObjInv : st.objects.invExt) (hIdx : objectIndexSetComplete st)
    (hSet : st.objectIndexSet.table.invExt) :
    projectState ctx observer (endpointReplyOnCore replier target msg c st).1 =
      projectState ctx observer st := by
  unfold endpointReplyOnCore
  split
  · rfl
  cases hLk : lookupTcb st target with
  | none => rfl
  | some tcb =>
    dsimp only
    split
    · cases hS : storeTcbIpcStateAndMessage_fromTcb st target tcb .ready (some msg) with
      | error e => rfl
      | ok st' =>
        dsimp only
        have hStore' : storeTcbIpcStateAndMessage st target .ready (some msg) = .ok st' := by
          rw [← storeTcbIpcStateAndMessage_fromTcb_eq hLk]; exact hS
        have hInv' : st'.objects.invExt := storeTcbIpcStateAndMessage_preserves_objects_invExt
          st st' target .ready (some msg) hObjInv hStore'
        have hChain : projectState ctx observer (wakeThread st' target c).1 =
            projectState ctx observer st := by
          rw [wakeThread_preserves_projection ctx observer st' target c hTH hTO hInv',
            storeTcbIpcStateAndMessage_preserves_projection ctx observer st st' target _ _ hTO
              hObjInv hStore']
        cases hRO : tcb.replyObject with
        | none =>
          dsimp only
          rw [unlinkReplyWaiterOpt_preserves_projection]
          exact hChain
        | some rid =>
          dsimp only
          cases hR : removeCallerReplyFrame target rid (wakeThread st' target c).1 with
          | error e => rfl
          | ok p =>
            obtain ⟨⟨⟩, stC⟩ := p
            dsimp only
            rw [unlinkReplyWaiterOpt_preserves_projection]
            obtain ⟨tr, hGet, hReady⟩ := storeTcbIpcStateAndMessage_getTcb?_ipcState st st'
              target .ready (some msg) hObjInv hStore'
            have hC' : objectIndexSetComplete st' :=
              storeTcbIpcStateAndMessage_preserves_objectIndexSetComplete st st' target .ready
                (some msg) hObjInv hSet hIdx hStore'
            rw [removeCallerReplyFrame_preserves_projection ctx observer _ stC target rid hTO
              (wakeThread_preserves_objectIndexSetComplete_of_ready st' target c tr hGet hReady
                hInv' hC')
              (wakeThread_preserves_objects_invExt st' target c hInv')
              (wakeThread_preserves_objectIndexSet_invExt st' target c
                (storeTcbIpcStateAndMessage_preserves_objectIndexSet_invExt st st' target _ _
                  hSet hStore')) hR]
            exact hChain
    · rfl

/-- The reply leg keeps the object index complete and well formed: every slot
it writes held an object before, and it inserts no key. -/
theorem endpointReplyOnCore_objectIndex {replier target : SeLe4n.ThreadId}
    {msg : IpcMessage} {c : CoreId} {st : SystemState}
    (hObjInv : st.objects.invExt) (hIdx : objectIndexSetComplete st)
    (hSet : st.objectIndexSet.table.invExt) :
    objectIndexSetComplete (endpointReplyOnCore replier target msg c st).1 ∧
      (endpointReplyOnCore replier target msg c st).1.objectIndexSet.table.invExt := by
  have hUnlink : ∀ (s : SystemState) (s? : Option SeLe4n.ThreadId), objectIndexSetComplete s →
      s.objectIndexSet.table.invExt →
      objectIndexSetComplete (s.unlinkReplyWaiterOpt target s?) ∧
        (s.unlinkReplyWaiterOpt target s?).objectIndexSet.table.invExt := by
    intro s s? hC hT
    refine ⟨fun oid hoid => ?_, by rw [SystemState.unlinkReplyWaiterOpt_objectIndexSet]; exact hT⟩
    rw [SystemState.unlinkReplyWaiterOpt_objectIndexSet]
    exact hC oid fun h => hoid
      ((SystemState.unlinkReplyWaiterOpt_objectsAgreeOffRunLinks s target s?).get_none_iff.mpr h)
  unfold endpointReplyOnCore
  split
  · exact ⟨hIdx, hSet⟩
  cases hLk : lookupTcb st target with
  | none => exact ⟨hIdx, hSet⟩
  | some tcb =>
    dsimp only
    split
    · cases hS : storeTcbIpcStateAndMessage_fromTcb st target tcb .ready (some msg) with
      | error e => exact ⟨hIdx, hSet⟩
      | ok st' =>
        dsimp only
        have hStore' : storeTcbIpcStateAndMessage st target .ready (some msg) = .ok st' := by
          rw [← storeTcbIpcStateAndMessage_fromTcb_eq hLk]; exact hS
        have hInv' : st'.objects.invExt := storeTcbIpcStateAndMessage_preserves_objects_invExt
          st st' target .ready (some msg) hObjInv hStore'
        obtain ⟨tr, hGet, hReady⟩ := storeTcbIpcStateAndMessage_getTcb?_ipcState st st'
          target .ready (some msg) hObjInv hStore'
        have hC' : objectIndexSetComplete st' :=
          storeTcbIpcStateAndMessage_preserves_objectIndexSetComplete st st' target .ready
            (some msg) hObjInv hSet hIdx hStore'
        have hCW := wakeThread_preserves_objectIndexSetComplete_of_ready st' target c tr hGet
          hReady hInv' hC'
        have hTW := wakeThread_preserves_objectIndexSet_invExt st' target c
          (storeTcbIpcStateAndMessage_preserves_objectIndexSet_invExt st st' target _ _ hSet hStore')
        cases hRO : tcb.replyObject with
        | none => exact hUnlink _ _ hCW hTW
        | some rid =>
          dsimp only
          cases hR : removeCallerReplyFrame target rid (wakeThread st' target c).1 with
          | error e => exact ⟨hIdx, hSet⟩
          | ok p =>
            obtain ⟨⟨⟩, stC⟩ := p
            dsimp only
            obtain ⟨hCC, hTC⟩ := removeCallerReplyFrame_preserves_objectIndexSetComplete_and_invExt
              _ stC target rid (wakeThread_preserves_objects_invExt st' target c hInv') hTW hCW hR
            exact hUnlink _ _ hCC hTC
    · exact ⟨hIdx, hSet⟩
theorem endpointReplyOnCore_idPools {replier target : SeLe4n.ThreadId}
    {msg : IpcMessage} {c : CoreId} {st : SystemState}
    (hObjInv : st.objects.invExt) (hIdx : objectIndexSetComplete st)
    (hSet : st.objectIndexSet.table.invExt) :
    objectIndexSetComplete (endpointReplyOnCore replier target msg c st).1 ∧
      (endpointReplyOnCore replier target msg c st).1.objectIndexSet.table.invExt := by
  have hUnlink : ∀ (s : SystemState) (s? : Option SeLe4n.ThreadId), objectIndexSetComplete s →
      s.objectIndexSet.table.invExt →
      objectIndexSetComplete (s.unlinkReplyWaiterOpt target s?) ∧
        (s.unlinkReplyWaiterOpt target s?).objectIndexSet.table.invExt := by
    intro s s? hC hT
    refine ⟨fun oid hoid => ?_, by rw [SystemState.unlinkReplyWaiterOpt_objectIndexSet]; exact hT⟩
    rw [SystemState.unlinkReplyWaiterOpt_objectIndexSet]
    exact hC oid fun h => hoid
      ((SystemState.unlinkReplyWaiterOpt_objectsAgreeOffRunLinks s target s?).get_none_iff.mpr h)
  unfold endpointReplyOnCore
  split
  · exact ⟨hIdx, hSet⟩
  cases hLk : lookupTcb st target with
  | none => exact ⟨hIdx, hSet⟩
  | some tcb =>
    dsimp only
    split
    · cases hS : storeTcbIpcStateAndMessage_fromTcb st target tcb .ready (some msg) with
      | error e => exact ⟨hIdx, hSet⟩
      | ok st' =>
        dsimp only
        have hStore' : storeTcbIpcStateAndMessage st target .ready (some msg) = .ok st' := by
          rw [← storeTcbIpcStateAndMessage_fromTcb_eq hLk]; exact hS
        have hInv' : st'.objects.invExt := storeTcbIpcStateAndMessage_preserves_objects_invExt
          st st' target .ready (some msg) hObjInv hStore'
        obtain ⟨tr, hGet, hReady⟩ := storeTcbIpcStateAndMessage_getTcb?_ipcState st st'
          target .ready (some msg) hObjInv hStore'
        have hC' : objectIndexSetComplete st' :=
          storeTcbIpcStateAndMessage_preserves_objectIndexSetComplete st st' target .ready
            (some msg) hObjInv hSet hIdx hStore'
        have hCW := wakeThread_preserves_objectIndexSetComplete_of_ready st' target c tr hGet
          hReady hInv' hC'
        have hTW := wakeThread_preserves_objectIndexSet_invExt st' target c
          (storeTcbIpcStateAndMessage_preserves_objectIndexSet_invExt st st' target _ _ hSet hStore')
        cases hRO : tcb.replyObject with
        | none => exact hUnlink _ _ hCW hTW
        | some rid =>
          dsimp only
          cases hR : removeCallerReplyFrame target rid (wakeThread st' target c).1 with
          | error e => exact ⟨hIdx, hSet⟩
          | ok p =>
            obtain ⟨⟨⟩, stC⟩ := p
            dsimp only
            obtain ⟨hCC, hTC⟩ := removeCallerReplyFrame_preserves_objectIndexSetComplete_and_invExt
              _ stC target rid (wakeThread_preserves_objects_invExt st' target c hInv') hTW hCW hR
            exact hUnlink _ _ hCC hTC
    · exact ⟨hIdx, hSet⟩

/-- **The thread holding a context a reply frame heads** carries the context's
label under equal binding labels, so it is hidden with the context. -/
theorem replyFrameHeadHolder?_holderHidden {st : SystemState} (hBind : bindingLabelsEqual ctx st)
    {rid : SeLe4n.ReplyId} {scId : SeLe4n.SchedContextId} {holder : SeLe4n.ThreadId}
    (h : replyFrameHeadHolder? st rid = some (scId, holder))
    (hS : objectObservable ctx observer scId.toObjId = false) :
    threadObservable ctx observer holder = false := by
  obtain ⟨-, hBt⟩ := replyFrameHeadHolder?_eq_some h
  cases hSc : st.getSchedContext? scId with
  | none => rw [hSc] at hBt; cases hBt
  | some sc =>
    rw [hSc] at hBt
    simp only [Option.bind_some] at hBt
    have hk : sc.boundThreadCode = holder.val + 1 := by
      have e := SeLe4n.ThreadId.optCode_ofOptCode sc.boundThreadCode
      rw [show SeLe4n.ThreadId.ofOptCode sc.boundThreadCode = some holder from hBt] at e
      exact e.symm
    unfold threadObservable
    rw [hBind.2.1 scId sc holder ((SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc) hk]
    unfold objectObservable at hS
    exact hS

/-- **The reply's donation return (`applyReplyDonationOnCore`) is invisible**
when the context the answered frame heads is hidden: a frame heading no held
context pops it to the caller (`returnUnheldSchedContext_preserves_projection`,
then the settle) or severs it; a held one is returned to the caller from its
holder, hidden under equal binding labels, then settled, and the holder
descheduled (`returnDonatedSchedContext_preserves_projection`), or kept by its
holder (`keepDonatedSchedContext_preserves_projection`). -/
theorem applyReplyDonationOnCore_preserves_projection {st st' : SystemState}
    {rid : SeLe4n.ReplyId} {targetVtid : SeLe4n.ValidThreadId} {ownerHome : CoreId}
    {keep : Bool} {ec : CoreId} (hValid : LabelingContextValid ctx)
    (hCtx : ∀ s, replyFrameHeadContext? st rid = some s →
      objectObservable ctx observer s.toObjId = false)
    (hBind : bindingLabelsEqual ctx st) (hObjInv : st.objects.invExt)
    (hIdx : objectIndexSetComplete st) (hSet : st.objectIndexSet.table.invExt)
    (h : applyReplyDonationOnCore st rid targetVtid ownerHome keep ec = .ok st') :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold applyReplyDonationOnCore at h
  dsimp only at h
  split at h
  · rcases popUnheldReplyHead_ok_cases h with ⟨-, rfl⟩ | ⟨scId, st1, hH, hR, rfl⟩ |
        ⟨scId, hH, -, hS⟩
    · rfl
    · unfold returnUnheldSchedContextResolved at hR
      split at hR
      · cases hR
      · rw [settleReturnedContext_preserves_projection ctx observer _ _ _ (hCtx scId hH)]
        exact (returnUnheldSchedContext_preserves_projection ctx observer hObjInv hIdx hSet hR
          (hCtx scId hH)).1
    · obtain ⟨_, _, hP⟩ := severUnheldSchedContextResolved_ok_decompose hS
      exact (severUnheldSchedContext_preserves_projection ctx observer hObjInv hIdx hSet hP).1
  · rename_i scId holder hHH
    have hScH := hCtx scId (replyFrameHeadHolder?_eq_some hHH).1
    have hHolderT := replyFrameHeadHolder?_holderHidden hBind hHH hScH
    have hHolderO := hValid.coherenceImpliesObjectHigh observer holder hHolderT
    split at h
    · rename_i holderVtid hV
      have hVal : holderVtid.val = holder := SeLe4n.ThreadId.toValid?_some_val_eq _ _ hV
      split at h
      · split at h
        · cases h
        · rename_i st1 hRet
          cases h
          obtain ⟨n, -, hRet'⟩ := returnDonatedSchedContextResolved_ok_decompose hRet
          have hP1 := returnDonatedSchedContext_preserves_projection ctx observer st st1 _ scId _
            hObjInv n hRet' hIdx hSet (.inl (by rw [hVal]; exact hHolderO)) (.inl hScH)
          refine (descheduleReturnedHolder_induct
            (fun a b => projectState ctx observer b = projectState ctx observer a) keep ec _ holder
            rfl (descheduleAtPlacement_preserves_projection ctx observer _ holder hHolderT)).trans ?_
          rw [settleReturnedContext_preserves_projection ctx observer _ _ _ hScH]
          exact hP1
      · obtain ⟨n, -, hK⟩ := keepDonatedSchedContextResolved_ok_decompose h
        exact keepDonatedSchedContext_preserves_projection ctx observer st st' _ scId n hObjInv hK
          hIdx hSet (.inr hScH)
    · cases h

/-- The server a caller blocked on reply records is the caller's blocking
server. -/
theorem recordedReplyServer?_blockingServer {st : SystemState} {target server : SeLe4n.ThreadId}
    (h : recordedReplyServer? st target = some server) :
    PriorityInheritance.blockingServer st target = some server := by
  unfold recordedReplyServer? at h
  unfold PriorityInheritance.blockingServer
  cases hT : st.getTcb? target with
  | none => rw [hT] at h; cases h
  | some tcb =>
    rw [hT] at h
    dsimp only at h
    simp only [Option.bind_some, TCB.blockingServer?]
    split at h
    · rename_i hIpc
      rw [hIpc]
      exact h
    · cases h

/-- **The cross-core reply (`endpointReplyCrossCoreDispatch`) is invisible** at
a hidden caller: the leg (`endpointReplyOnCore_preserves_projection`); the
donation return at the answered frame, whose head context the caller lent, so
it carries the caller's label (`answeredFrame_labelEq`, across the leg's links
shrink), its holder hidden under the equal binding labels the leg keeps
(`applyReplyDonationOnCore_preserves_projection`); and the inheritance revert
from the recorded server, the caller's blocking server, hidden by the
blocking-chain labelling. -/
theorem endpointReplyCrossCoreDispatch_preserves_projection {replier target : SeLe4n.ThreadId}
    {msg : IpcMessage} {c : CoreId} {st : SystemState} {keep : Bool}
    (hValid : LabelingContextValid ctx)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
      threadObservable ctx observer t = false →
      PriorityInheritance.blockingServer s t = some server →
      threadObservable ctx observer server = false)
    (hTH : threadObservable ctx observer target = false)
    (hObjInv : st.objects.invExt) (hIdx : objectIndexSetComplete st)
    (hSet : st.objectIndexSet.table.invExt) (hLend : lendingLabelsEqual ctx st)
    (hLink : replyCallerLinkageReciprocal st) :
    projectState ctx observer (endpointReplyCrossCoreDispatch replier target msg c st keep).1 =
      projectState ctx observer st := by
  have hTO := hValid.coherenceImpliesObjectHigh observer target hTH
  have hCoh : ∀ t : SeLe4n.ThreadId, threadObservable ctx observer t = false →
      objectObservable ctx observer t.toObjId = false :=
    fun t ht => hValid.coherenceImpliesObjectHigh observer t ht
  have A := LendersFrame.endpointReplyOnCore (replier := replier) (target := target) (msg := msg)
    (c := c) hObjInv
  have hP1 := endpointReplyOnCore_preserves_projection (replier := replier) (msg := msg) (c := c)
    hTH hTO hObjInv hIdx hSet
  have hI1 := endpointReplyOnCore_objectIndex (replier := replier) (target := target) (msg := msg)
    (c := c) hObjInv hIdx hSet
  have hLend1 : lendingLabelsEqual ctx (endpointReplyOnCore replier target msg c st).1 :=
    A.stage hLend
  have hCtx1 : ∀ rid, answeredReplyObject? st target = some rid → ∀ s,
      replyFrameHeadContext? (endpointReplyOnCore replier target msg c st).1 rid = some s →
      objectObservable ctx observer s.toObjId = false := by
    intro rid hA s hH
    have e := answeredFrame_labelEq hLend.1 hLink hA A.links s hH
    unfold objectObservable
    rw [← e]
    unfold threadObservable at hTH
    exact hTH
  have hInv1 := A.invExt
  unfold endpointReplyCrossCoreDispatch
  generalize endpointReplyOnCore replier target msg c st = r at hP1 hI1 hLend1 hCtx1 hInv1
  obtain ⟨st1, res⟩ := r
  dsimp only at hP1 hI1 hLend1 hCtx1 hInv1
  cases res with
  | error _ => rfl
  | ok sgi =>
    dsimp only
    have hDon : ∀ rid tv st2, answeredReplyObject? st target = some rid →
        applyReplyDonationOnCore st1 rid tv (determineTargetCore st1 target) keep c = .ok st2 →
        projectState ctx observer st2 = projectState ctx observer st ∧ st2.objects.invExt :=
      fun rid tv st2 hA hD =>
        ⟨(applyReplyDonationOnCore_preserves_projection hValid (hCtx1 rid hA) hLend1.2 hInv1
          hI1.1 hI1.2 hD).trans hP1,
         applyReplyDonationOnCore_preserves_objects_invExt _ _ _ _ _ hInv1 hD⟩
    cases hS : recordedReplyServer? st target with
    | some expected =>
      dsimp only
      have hEH := hBlockingChainHigh st target expected hTH (recordedReplyServer?_blockingServer hS)
      cases hV : SeLe4n.ThreadId.toValid? expected with
      | none => rfl
      | some _ =>
        dsimp only
        cases hA : answeredReplyObject? st target with
        | none =>
          dsimp only
          rw [propagatePipChainCrossCore_preserves_projection ctx observer hCoh hBlockingChainHigh
            _ _ _ _ hEH hInv1]
          exact hP1
        | some rid =>
          dsimp only
          cases hT : SeLe4n.ThreadId.toValid? target with
          | none => rfl
          | some tv =>
            dsimp only
            cases hD : applyReplyDonationOnCore st1 rid tv (determineTargetCore st1 target) keep c with
            | error _ => rfl
            | ok st2 =>
              dsimp only
              obtain ⟨hP2, hInv2⟩ := hDon rid tv st2 hA hD
              rw [propagatePipChainCrossCore_preserves_projection ctx observer hCoh
                hBlockingChainHigh _ _ _ _ hEH hInv2]
              exact hP2
    | none =>
      dsimp only
      cases hA : answeredReplyObject? st target with
      | none => exact hP1
      | some rid =>
        dsimp only
        cases hT : SeLe4n.ThreadId.toValid? target with
        | none => rfl
        | some tv =>
          dsimp only
          cases hD : applyReplyDonationOnCore st1 rid tv (determineTargetCore st1 target) keep c with
          | error _ => rfl
          | ok st2 => exact (hDon rid tv st2 hA hD).1

/-- **A fault reply's outcome (`faultReplyApplyOnCore`) is invisible** at a
hidden faulted thread: the restart frame is a write of its thread record, and
the abandon removes it from its core and writes its record. -/
theorem faultReplyApplyOnCore_preserves_projection {st : SystemState}
    {faulted : SeLe4n.ThreadId} {outcome : Architecture.FaultReplyOutcome}
    (hTH : threadObservable ctx observer faulted = false)
    (hTO : objectObservable ctx observer faulted.toObjId = false)
    (hObjInv : st.objects.invExt) :
    projectState ctx observer (faultReplyApplyOnCore st faulted outcome) =
      projectState ctx observer st := by
  unfold faultReplyApplyOnCore
  split
  · unfold applyFaultRestart
    exact updateTcb_high_preserves_projection ctx observer _ _ _ hTO hObjInv
  · unfold faultAbandonOnCore
    rw [updateTcb_high_preserves_projection ctx observer _ _ _ hTO
      (removeRunnableOnCore_objects_invExt _ _ _ hObjInv)]
    exact removeRunnableOnCore_preserves_projection ctx observer _ _ _ hTH

/-- **The fault reply (`faultReplyOnCore`) is invisible** at a hidden faulted
thread: the cross-core reply with the empty message
(`endpointReplyCrossCoreDispatch_preserves_projection`), then the restart or
the abandon (`faultReplyApplyOnCore_preserves_projection`). -/
theorem faultReplyOnCore_preserves_projection {replier faulted : SeLe4n.ThreadId}
    {mi : MessageInfo} {regs : Array SeLe4n.RegValue} {c : CoreId} {st : SystemState}
    {keep : Bool} (hValid : LabelingContextValid ctx)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
      threadObservable ctx observer t = false →
      PriorityInheritance.blockingServer s t = some server →
      threadObservable ctx observer server = false)
    (hTH : threadObservable ctx observer faulted = false)
    (hObjInv : st.objects.invExt) (hIdx : objectIndexSetComplete st)
    (hSet : st.objectIndexSet.table.invExt) (hLend : lendingLabelsEqual ctx st)
    (hLink : replyCallerLinkageReciprocal st) :
    projectState ctx observer (faultReplyOnCore replier faulted mi regs c st keep).1 =
      projectState ctx observer st := by
  have hTO := hValid.coherenceImpliesObjectHigh observer faulted hTH
  have hP := endpointReplyCrossCoreDispatch_preserves_projection (replier := replier)
    (msg := IpcMessage.empty) (c := c) (keep := keep) hValid hBlockingChainHigh hTH hObjInv hIdx
    hSet hLend hLink
  have hI := endpointReplyCrossCoreDispatch_preserves_objects_invExt replier faulted
    IpcMessage.empty c st hObjInv keep
  unfold faultReplyOnCore
  split
  · rfl
  · split
    · rfl
    · dsimp only
      generalize endpointReplyCrossCoreDispatch replier faulted IpcMessage.empty c st keep = r
        at hP hI
      obtain ⟨st1, res⟩ := r
      cases res with
      | error _ => rfl
      | ok _ =>
        dsimp only at hP hI ⊢
        rw [faultReplyApplyOnCore_preserves_projection hTH hTO hI]
        exact hP

/-- **The `.reply` arm's operation (`replyTransferOnCoreChecked`) is invisible**
at a hidden replier the reply gate admitted (`hFlow`, the one-way gate from the
replier to the caller, so the caller is hidden with it): a faulted caller
through the fault reply (`faultReplyOnCore_preserves_projection`), any other
through the checked cross-core reply
(`endpointReplyCrossCoreDispatch_preserves_projection`), the reply's
capability transfer at the state it leaves, which keeps every CNode
(`endpointReplyCrossCoreDispatch_cnodeSlotsKept`), its CNodes taken hidden
(`capTransferHidden`), and the delivered message staged in the caller's
slot. -/
theorem replyTransferOnCoreChecked_preserves_projection {replier callerTid : SeLe4n.ThreadId}
    {mi : MessageInfo} {regs : Array SeLe4n.RegValue} {msg : IpcMessage} {grant : Bool}
    {c : CoreId} {st st' : SystemState} {keep : Bool} (hValid : LabelingContextValid ctx)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
      threadObservable ctx observer t = false →
      PriorityInheritance.blockingServer s t = some server →
      threadObservable ctx observer server = false)
    (hReplierHigh : threadObservable ctx observer replier = false)
    (hFlow : securityFlowsTo (ctx.threadLabelOf replier) (ctx.threadLabelOf callerTid) = true)
    (hTransfer : ∀ s, CNodeSlotsKept st s → capTransferHidden ctx observer
      (replyCapRequest st replier grant) (receiverCapTarget? st callerTid) s)
    (hObjInv : st.objects.invExt) (hIdx : objectIndexSetComplete st)
    (hSet : st.objectIndexSet.table.invExt) (hLend : lendingLabelsEqual ctx st)
    (hLink : replyCallerLinkageReciprocal st)
    (h : replyTransferOnCoreChecked ctx replier callerTid mi regs msg grant c st keep =
      .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  have hCH := threadHigh_of_flowsTo hFlow hReplierHigh
  unfold replyTransferOnCoreChecked at h
  split at h
  · have hP := faultReplyOnCore_preserves_projection (replier := replier) (mi := mi)
      (regs := regs) (c := c) (keep := keep) hValid hBlockingChainHigh hCH hObjInv hIdx hSet
      hLend hLink
    generalize faultReplyOnCore replier callerTid mi regs c st keep = r at h hP
    obtain ⟨st1, res⟩ := r
    cases res with
    | error _ => cases h
    | ok _ =>
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
      subst h
      exact hP
  · unfold endpointReplyCrossCoreDispatchChecked at h
    rw [if_pos hFlow] at h
    have hP := endpointReplyCrossCoreDispatch_preserves_projection (replier := replier)
      (msg := msg) (c := c) (keep := keep) hValid hBlockingChainHigh hCH hObjInv hIdx hSet hLend
      hLink
    have hK := endpointReplyCrossCoreDispatch_cnodeSlotsKept (replier := replier)
      (target := callerTid) (msg := msg) (executingCore := c) hObjInv keep
    have hI := endpointReplyCrossCoreDispatch_preserves_objects_invExt replier callerTid msg c st
      hObjInv keep
    generalize endpointReplyCrossCoreDispatch replier callerTid msg c st keep = r at h hP hK hI
    obtain ⟨st1, res⟩ := r
    cases res with
    | error _ => cases h
    | ok _ =>
      dsimp only at h hP hK hI
      cases hX : replyTransferCaps st replier callerTid grant st1 with
      | error _ => rw [hX] at h; cases h
      | ok p =>
        obtain ⟨summary, stX⟩ := p
        rw [hX] at h
        simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
        subst h
        unfold replyTransferCaps at hX
        rw [stageDeliveredMessage_preserves_projection ctx observer stX callerTid _
            (receiveTransferCaps_objects_invExt hI hX),
          receiveTransferCaps_preserves_projection (hTransfer st1 hK) hI hX]
        exact hP

end ReplyProjection

end SeLe4n.Kernel
