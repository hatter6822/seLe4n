-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.SendNonInterference
import SeLe4n.Kernel.InformationFlow.ReplyNonInterference
import SeLe4n.Kernel.InformationFlow.ReceiveNonInterference
import SeLe4n.Kernel.ContextLenders.ReplyRecv
import SeLe4n.Kernel.ContextLenders.SyscallDispatch
import SeLe4n.Kernel.QueueLabels.IpcReplyRecv
import SeLe4n.Kernel.KernelRecords.IpcReplyRecv

/-!
# The reply-receive arm, stated over its operation

The projection of the checked `.replyRecv` arm's operation (WS-SX SX52), seL4-MCS
`handleReplyRecv`: the reply (`doReplyTransfer`), then the receive
(`receiveIPC`).  Its receive gate is two-way, so the endpoint carries the
receiver's label; its reply gate is one-way, from the receiver to the caller it
answers, so that caller is hidden with the receiver.

* **The pop** (`replyRecvPopDonation`, seL4-MCS `reply_pop`): the context the
  answered frame heads carries the answered caller's label (the frame records
  that caller, `calledFrame_labelEq`, read across the reply leg's links
  shrink), and the thread holding it carries the context's label under equal
  binding labels.
* **The post-receive donation** (`replyRecvPostReceiveDonation`): the holder's
  deschedule, the lend of the dequeued `Call`'s own context to the receiver,
  and the inheritance revert from the recorded server, the answered caller's
  blocking server, hidden by the blocking-chain labelling.
* **The composite** (`endpointReplyRecvAnsweringOnCore`): the reply leg, the
  pop, the reply's capability transfer, the caller's answer, seL4-MCS's return,
  the receive leg with its transfer, the post-receive donation and the priority
  hand-off.  The threads the receive leg writes beyond the receiver (the send
  queue's head and its successor, the receive queue's tail) carry the
  endpoint's label under the endpoint queues' labels, carried to the leg's
  state by the reply step's frames.  The two transfers' CNodes are taken hidden
  (`capTransferHidden`, the hidden-target kind the authority policy derives,
  D81).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency

section ReplyRecvProjection

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **The reply-receive's pop (`replyRecvPopDonation`) is invisible** when the
context the frame heads is hidden: a frame heading no held context pops it to
the caller (`returnUnheldSchedContext_preserves_projection`, then the settle) or
severs it; a held one is returned to the caller from its holder, hidden under
equal binding labels, then settled, or kept by its holder.  The holder it
reports is hidden. -/
theorem replyRecvPopDonation_preserves_projection {st st' : SystemState}
    {rid : SeLe4n.ReplyId} {target : SeLe4n.ThreadId}
    {r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)} (hValid : LabelingContextValid ctx)
    (hCtx : ∀ s, replyFrameHeadContext? st rid = some s →
      objectObservable ctx observer s.toObjId = false)
    (hBind : bindingLabelsEqual ctx st) (hObjInv : st.objects.invExt)
    (hIdx : objectIndexSetComplete st) (hSet : st.objectIndexSet.table.invExt)
    (h : replyRecvPopDonation rid target st = .ok (r, st')) :
    projectState ctx observer st' = projectState ctx observer st ∧
      ∀ sc holder, r = some (sc, holder) → threadObservable ctx observer holder = false := by
  unfold replyRecvPopDonation at h
  split at h
  · rename_i scId holder hHH
    have hScH := hCtx scId (replyFrameHeadHolder?_eq_some hHH).1
    have hHolderT := replyFrameHeadHolder?_holderHidden hBind hHH hScH
    have hHolderO := hValid.coherenceImpliesObjectHigh observer holder hHolderT
    split at h
    · split at h
      · split at h
        · cases h
        · rename_i st1 hRet
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨n, -, hRet'⟩ := returnDonatedSchedContextResolved_ok_decompose hRet
          have hP1 := returnDonatedSchedContext_preserves_projection ctx observer st st1 _ scId _
            hObjInv n hRet' hIdx hSet (.inl hHolderO) (.inl hScH)
          refine ⟨?_, fun sc hd hE => ?_⟩
          · rw [settleReturnedContext_preserves_projection ctx observer _ _ _ hScH]
            exact hP1
          · cases hE; exact hHolderT
      · split at h
        · cases h
        · rename_i st1 hK
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨n, -, hK'⟩ := keepDonatedSchedContextResolved_ok_decompose hK
          exact ⟨keepDonatedSchedContext_preserves_projection ctx observer st st1 _ scId n hObjInv
            hK' hIdx hSet (.inr hScH), fun _ _ hE => by cases hE⟩
    · cases h
  · split at h
    · cases h
    · rename_i st1 hPop
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, fun _ _ hE => by cases hE⟩
      rcases popUnheldReplyHead_ok_cases hPop with ⟨-, rfl⟩ | ⟨scId, s1, hH, hR, rfl⟩ |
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

/-- **The rendezvous lend (`applyRendezvousCallDonation`) is invisible** when
the receiver and the dequeued thread are hidden, with the context the dequeued
thread lends. -/
theorem applyRendezvousCallDonation_preserves_projection {st st' : SystemState}
    {receiver donor : SeLe4n.ThreadId} (hValid : LabelingContextValid ctx)
    (hReceiverHigh : threadObservable ctx observer receiver = false)
    (hDonorHigh : threadObservable ctx observer donor = false)
    (hCtx : ∀ s, callDonationSchedContext? st donor receiver = some s →
      objectObservable ctx observer s.toObjId = false)
    (hInv : st.objects.invExt) (h : applyRendezvousCallDonation st receiver donor = .ok st') :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold applyRendezvousCallDonation at h
  split at h
  · rename_i dV rV hD hR
    have hDv : dV.val = donor := SeLe4n.ThreadId.toValid?_some_val_eq _ _ hD
    have hRv : rV.val = receiver := SeLe4n.ThreadId.toValid?_some_val_eq _ _ hR
    subst hDv hRv
    exact applyCallDonationOnCore_preserves_projection hCtx
      (hValid.coherenceImpliesObjectHigh observer _ hDonorHigh)
      (hValid.coherenceImpliesObjectHigh observer _ hReceiverHigh) hInv h
  · cases h

/-- **The post-receive donation (`replyRecvPostReceiveDonation`) is invisible**
at a hidden receiver, a hidden dequeued thread, a hidden recorded server and a
hidden holder, with the context the dequeued thread lends: the holder's deschedule
(`descheduleAtPlacement`, run-queue links alone), the lend of the dequeued
`Call`'s own context (`applyRendezvousCallDonation_preserves_projection`, read
across the deschedule, which keeps every binding), then the inheritance walk
from the recorded server. -/
theorem replyRecvPostReceiveDonation_preserves_projection
    {tid recordedServer nextThread : SeLe4n.ThreadId} {serverCore : CoreId}
    {returned? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)} {st st' : SystemState}
    (hValid : LabelingContextValid ctx)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
      threadObservable ctx observer t = false →
      PriorityInheritance.blockingServer s t = some server →
      threadObservable ctx observer server = false)
    (hReceiverHigh : threadObservable ctx observer tid = false)
    (hNextHigh : threadObservable ctx observer nextThread = false)
    (hServerHigh : threadObservable ctx observer recordedServer = false)
    (hHolderHigh : ∀ sc holder, returned? = some (sc, holder) →
      threadObservable ctx observer holder = false)
    (hCtx0 : ∀ s, callDonationSchedContext? st nextThread tid = some s →
      objectObservable ctx observer s.toObjId = false)
    (hInv : st.objects.invExt)
    (h : replyRecvPostReceiveDonation tid recordedServer nextThread serverCore returned? st =
      .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  have hCoh := hValid.coherenceImpliesObjectHigh observer
  unfold replyRecvPostReceiveDonation at h
  split at h
  · split at h
    · split at h
      · cases h
      rename_i st2 hD
      cases h
      have hI2 := applyRendezvousCallDonation_preserves_objects_invExt st st2 tid nextThread hInv hD
      rw [propagatePipChainCrossCore_preserves_projection ctx observer hCoh hBlockingChainHigh _ _ _ _
        hServerHigh hI2]
      exact applyRendezvousCallDonation_preserves_projection hValid hReceiverHigh hNextHigh hCtx0
        hInv hD
    · cases h
      exact propagatePipChainCrossCore_preserves_projection ctx observer hCoh hBlockingChainHigh _ _
        _ _ hServerHigh hInv
  · rename_i sc holder
    have hHd := hHolderHigh sc holder rfl
    have hRL := replyRecvHolderDeschedule_objectsAgreeOffRunLinks tid holder st
    have hIX := (LendersFrame.replyRecvHolderDeschedule tid holder st hInv).invExt
    have hPX : projectState ctx observer (replyRecvHolderDeschedule tid holder st) =
        projectState ctx observer st := by
      unfold replyRecvHolderDeschedule
      split
      · rfl
      · exact descheduleAtPlacement_preserves_projection ctx observer st holder hHd
    split at h
    · split at h
      · cases h
      rename_i st2 hD
      cases h
      have hI2 := applyRendezvousCallDonation_preserves_objects_invExt _ st2 tid nextThread hIX hD
      rw [propagatePipChainCrossCore_preserves_projection ctx observer hCoh hBlockingChainHigh _ _ _ _
        hServerHigh hI2, applyRendezvousCallDonation_preserves_projection hValid hReceiverHigh
        hNextHigh (fun s hS => hCtx0 s (callDonationSchedContext?_some_of_sameSchedContextBindings
          (sameSchedContextBindings.of_objectsAgreeOffRunLinks hRL) nextThread tid s hS)) hIX hD]
      exact hPX
    · cases h
      rw [propagatePipChainCrossCore_preserves_projection ctx observer hCoh hBlockingChainHigh _ _ _ _
        hServerHigh (descheduleAtPlacement_preserves_objects_invExt st holder hInv)]
      exact descheduleAtPlacement_preserves_projection ctx observer st holder hHd

/-- **What the reply-receive's receive leg reads beyond the receiver and the
endpoint, at the state it runs from** (after the reply step and seL4-MCS's
return, `replyRecvReceiveLegState`): the object index, and the receive
transfer's CNodes (`capTransferHidden`, the hidden-target kind the authority
policy derives).  The queue neighbours the leg writes are not here: they carry
the endpoint's label under the endpoint queues' labels, which the reply step's
frames carry to this state. -/
def replyRecvReceiveLegHidden (ctx : LabelingContext) (observer : IfObserver)
    (answer : Option Architecture.FaultReplyOutcome) (st : SystemState) (epId : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId)
    (msg : IpcMessage) (grant : Bool) (c : CoreId) : Prop :=
  objectIndexSetComplete (replyRecvReceiveLegState answer st tid grant rid prevCaller
      (endpointReplyOnCore tid prevCaller msg c st).1) ∧
    (replyRecvReceiveLegState answer st tid grant rid prevCaller
      (endpointReplyOnCore tid prevCaller msg c st).1).objectIndexSet.table.invExt ∧
    ∀ s, CNodeSlotsKept (replyRecvReceiveLegState answer st tid grant rid prevCaller
        (endpointReplyOnCore tid prevCaller msg c st).1) s →
      capTransferHidden ctx observer
        (receiveCapRequest (replyRecvReceiveLegState answer st tid grant rid prevCaller
          (endpointReplyOnCore tid prevCaller msg c st).1) epId)
        (receiverCapTarget? (replyRecvReceiveLegState answer st tid grant rid prevCaller
          (endpointReplyOnCore tid prevCaller msg c st).1) tid) s

/-- **The receive leg's queue neighbours are hidden** under the endpoint queues'
labels at a hidden receiver the endpoint admitted: the send queue's head, its
successor and the receive queue's tail carry the endpoint's label. -/
theorem receiveLegNeighboursHidden {st : SystemState} {epId : SeLe4n.ObjId}
    {tid : SeLe4n.ThreadId} (hValid : LabelingContextValid ctx)
    (hReceiverHigh : threadObservable ctx observer tid = false)
    (hG : ctx.threadLabelOf tid = ctx.endpointLabelOf epId) (hQ : endpointQueueLabelsAgree ctx st) :
    (∀ ep sender, st.objects[epId]? = some (.endpoint ep) →
      ep.sendQ.head = some sender → threadObservable ctx observer sender = false) ∧
    (∀ ep sender senderTcb nextTid,
      st.objects[epId]? = some (.endpoint ep) →
      ep.sendQ.head = some sender →
      st.objects[sender.toObjId]? = some (.tcb senderTcb) →
      senderTcb.queueNext = some nextTid →
      objectObservable ctx observer nextTid.toObjId = false) ∧
    (∀ ep tailTid, st.objects[epId]? = some (.endpoint ep) →
      ep.receiveQ.tail = some tailTid → objectObservable ctx observer tailTid.toObjId = false) := by
  have hLab : ∀ t, ctx.threadLabelOf t = ctx.endpointLabelOf epId →
      threadObservable ctx observer t = false :=
    fun t ht => threadHigh_of_labelEq (ht.trans hG.symm) hReceiverHigh
  refine ⟨fun ep s hEp hH => hLab s ((hQ epId _ hEp).1.1 s hH), ?_, fun ep t hEp hT =>
    hValid.coherenceImpliesObjectHigh observer t (hLab t ((hQ epId _ hEp).2.2 t hT))⟩
  intro ep s sTcb n hEp hH hS hN
  have hSH := hLab s ((hQ epId _ hEp).1.1 s hH)
  exact hValid.coherenceImpliesObjectHigh observer n
    (threadHigh_of_labelEq ((hQ _ _ hS).2 n hN) hSH)

/-- **The reply-receive composite (`endpointReplyRecvAnsweringOnCore`) is
invisible** at a hidden receiver the endpoint admitted (`hG`) and the reply
gate admitted to the answered caller (`hFlow`, so the caller is hidden with
it):
- the reply leg (`endpointReplyOnCore_preserves_projection`);
- the pop (`replyRecvPopDonation_preserves_projection`), the context the frame
  heads carrying the answered caller's label (`calledFrame_labelEq`, read
  across the leg's links shrink);
- the reply's capability transfer, its CNodes taken hidden over every state
  that keeps the entry's CNodes (`capTransferHidden`), and the caller's answer
  (its staged message, or the fault outcome, writes of the hidden caller);
- seL4-MCS's return, then the receive leg with its transfer
  (`endpointReceiveDualWithCapsOnCore_preserves_projection`), its queue
  neighbours hidden under the endpoint queues' labels carried by the reply
  step's frames (`receiveLegNeighboursHidden`), and what it reads beyond them
  `replyRecvReceiveLegHidden`;
- the post-receive donation (`replyRecvPostReceiveDonation_preserves_projection`):
  the holder the pop reported, the dequeued thread (the receiver or the send
  queue's head) with the context it lends, read back across the leg, and the
  recorded server, the answered caller's blocking server;
- the priority hand-off, a walk from the hidden receiver. -/
theorem endpointReplyRecvAnsweringOnCore_preserves_projection
    {answer : Option Architecture.FaultReplyOutcome} {epId : SeLe4n.ObjId}
    {tid : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId}
    {msg : IpcMessage} {grant : Bool} {c : CoreId} {st st' : SystemState}
    {summary : CapTransferSummary} (hValid : LabelingContextValid ctx)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
      threadObservable ctx observer t = false →
      PriorityInheritance.blockingServer s t = some server →
      threadObservable ctx observer server = false)
    (hReceiverHigh : threadObservable ctx observer tid = false)
    (hG : ctx.threadLabelOf tid = ctx.endpointLabelOf epId)
    (hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf prevCaller) = true)
    (hC : replyAnsweredCaller? st rid = some prevCaller)
    (hReplyTransfer : ∀ s, CNodeSlotsKept st s → capTransferHidden ctx observer
      (replyCapRequest st tid grant) (receiverCapTarget? st prevCaller) s)
    (hLegH : replyRecvReceiveLegHidden ctx observer answer st epId tid rid prevCaller msg grant c)
    (hQ : endpointQueueLabelsAgree ctx st) (hLend : lendingLabelsEqual ctx st)
    (hObjInv : st.objects.invExt) (hIdx : objectIndexSetComplete st)
    (hSet : st.objectIndexSet.table.invExt)
    (h : endpointReplyRecvAnsweringOnCore answer epId tid rid prevCaller msg grant c st =
      .ok (summary, st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  have hCH := threadHigh_of_flowsTo hFlow hReceiverHigh
  have hCO := hValid.coherenceImpliesObjectHigh observer prevCaller hCH
  have hCoh := hValid.coherenceImpliesObjectHigh observer
  have hServerHigh : threadObservable ctx observer ((recordedReplyServer? st prevCaller).getD tid)
      = false := by
    cases hS : recordedReplyServer? st prevCaller with
    | none => exact hReceiverHigh
    | some s => exact hBlockingChainHigh st prevCaller s hCH (recordedReplyServer?_blockingServer hS)
  have A := LendersFrame.endpointReplyOnCore (replier := tid) (target := prevCaller) (msg := msg)
    (c := c) hObjInv
  have hP1 := endpointReplyOnCore_preserves_projection (replier := tid) (msg := msg) (c := c)
    hCH hCO hObjInv hIdx hSet
  have hI1 := endpointReplyOnCore_objectIndex (replier := tid) (target := prevCaller) (msg := msg)
    (c := c) hObjInv hIdx hSet
  have hK1 := endpointReplyOnCore_cnodeSlotsKept (replier := tid) (target := prevCaller) (msg := msg)
    (executingCore := c) hObjInv
  unfold replyRecvReceiveLegHidden at hLegH
  unfold endpointReplyRecvAnsweringOnCore at h
  dsimp only at h
  generalize hR : endpointReplyOnCore tid prevCaller msg c st = r at h A hP1 hI1 hK1 hLegH
  obtain ⟨st1, res1⟩ := r
  cases res1 with
  | error _ => cases h
  | ok sgi =>
  dsimp only at h A hP1 hI1 hK1 hLegH
  have hLend1 : lendingLabelsEqual ctx st1 := A.stage hLend
  have hCtx1 : ∀ s, replyFrameHeadContext? st1 rid = some s →
      objectObservable ctx observer s.toObjId = false := by
    intro s hH
    have e := calledFrame_labelEq hLend.1 hC A.links s hH
    unfold objectObservable
    rw [← e]
    unfold threadObservable at hCH
    exact hCH
  split at h
  · cases h
  rename_i ret st1q hPop
  obtain ⟨hPq, hHolder⟩ := replyRecvPopDonation_preserves_projection hValid hCtx1 hLend1.2 A.invExt
    hI1.1 hI1.2 hPop
  have hIq := replyRecvPopDonation_preserves_objects_invExt _ _ _ _ _ A.invExt hPop
  have hKq := hK1.trans (replyRecvPopDonation_cnodeSlotsKept A.invExt hPop)
  split at h
  · cases h
  rename_i xs st1p hX
  have hX' := hX
  rw [replyRecvReplyTransfer_eq_receiveTransferCaps] at hX'
  have hIp := receiveTransferCaps_objects_invExt hIq hX'
  have hPp : projectState ctx observer st1p = projectState ctx observer st1q := by
    cases answer with
    | none =>
      exact receiveTransferCaps_preserves_projection (hReplyTransfer st1q hKq) hIq hX'
    | some o =>
      simp only [replyRecvReplyTransfer_some, Except.ok.injEq, Prod.mk.injEq] at hX
      rw [← hX.2]
  have hPA : projectState ctx observer (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo) =
      projectState ctx observer st1p := by
    cases answer with
    | none => exact stageDeliveredMessage_preserves_projection ctx observer st1p prevCaller _ hIp
    | some o => exact faultReplyApplyOnCore_preserves_projection hCH hCO hIp
  have hLendA : lendingLabelsEqual ctx (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo) := by
    have := replyRecvReplyStep_lendersStage (ctx := ctx) (answer := answer) (grant := grant) hObjInv
      hC hR hPop hLend
    rwa [replyRecvReplyStepState_eq_of_ok hPop hX] at this
  have hQA : endpointQueueLabelsAgree ctx
      (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo) := by
    have := (QueueLabelsFrame.replyRecvReplyStep (answer := answer) (grant := grant) hObjInv hR
      hPop).endpointQueue ctx hQ
    rwa [replyRecvReplyStepState_eq_of_ok hPop hX] at this
  have hIA := (LendersFrame.replyRecvAnswerCaller answer st1p prevCaller xs.capInfo hIp).invExt
  rw [replyRecvReceiveLegState_eq_of_ok _ _ _ _ _ _ _ _ _ _ _ hPop hX] at hLegH
  generalize replyRecvAnswerCaller answer st1p prevCaller xs.capInfo = stA at h hPA hLendA hQA hIA hLegH
  have hPR := receiveReturnSchedContext_preserves_projection (blocks := true) hValid hReceiverHigh
    hIA hLendA.2
  have FR := LendersStep.receiveReturnSchedContext (ctx := ctx) true stA tid hIA
  have hLendL := FR.stage hLendA
  have hQL := (QueueLabelsFrame.receiveReturnSchedContext true stA tid hIA).endpointQueue ctx hQA
  have hInvL := FR.invExt
  generalize receiveReturnSchedContext true stA tid = L at h hPR hLendL hQL hInvL hLegH
  obtain ⟨hIdxL, hSetL, hTrL⟩ := hLegH
  have hEpHigh : objectObservable ctx observer epId = false :=
    endpointObjectHigh_of_admittedThreadHigh ctx observer epId tid hValid
      (by rw [hG]; exact securityFlowsTo_refl _) hReceiverHigh
  obtain ⟨hHd, hNx, hTl⟩ := receiveLegNeighboursHidden (st := L) hValid hReceiverHigh hG hQL
  split at h
  · cases h
  rename_i st2 nextThread summ sgi' hRecv
  have hP2 := endpointReceiveDualWithCapsOnCore_preserves_projection hValid hEpHigh hReceiverHigh
    hHd hNx hTl hTrL hInvL hIdxL hSetL hLendL.2 hRecv
  have hInv2 : st2.objects.invExt := by
    have := endpointReceiveDualWithCapsOnCore_preserves_objects_invExt epId tid (some rid) c L hInvL
    rw [hRecv] at this; exact this
  have hDeq : threadObservable ctx observer nextThread = false ∧
      ∀ s, callDonationSchedContext? st2 nextThread tid = some s →
        objectObservable ctx observer s.toObjId = false := by
    rcases endpointReceiveDualWithCapsOnCore_dequeued_cases hRecv with rfl | ⟨ep, _, hEp, hH, _⟩
    · refine ⟨hReceiverHigh, fun s hS => ?_⟩
      rw [callDonationSchedContext?_self] at hS
      cases hS
    · have hDH := hHd ep nextThread hEp hH
      refine ⟨hDH, fun s hS => ?_⟩
      have hSame := endpointReceiveDualWithCapsOnCore_sameSchedContextBindings_of_rendezvous
        epId tid (some rid) c L ep nextThread hInvL
        ((SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hEp) hH
      rw [hRecv] at hSame
      exact callDonationSchedContext?_hidden hLendL.2 hDH
        (callDonationSchedContext?_some_of_sameSchedContextBindings hSame nextThread tid s hS)
  split at h
  · cases h
  rename_i st3 hPost
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  have hP3 := replyRecvPostReceiveDonation_preserves_projection hValid hBlockingChainHigh
    hReceiverHigh hDeq.1 hServerHigh hHolder hDeq.2 hInv2 hPost
  have hI3 := (RecordsFrame.replyRecvPostReceiveDonation hInv2 hPost).invExt
  have hP4 : projectState ctx observer (applyReceiveLegPipHandoff st3 tid nextThread
      ((recordedReplyServer? st prevCaller).getD tid) c) = projectState ctx observer st3 := by
    unfold applyReceiveLegPipHandoff
    split
    · rfl
    split
    · unfold applyReceiverPipHandoff
      exact propagatePipChainCrossCore_preserves_projection ctx observer hCoh hBlockingChainHigh _ _
        _ _ hReceiverHigh hI3
    · rfl
  rw [hP4, hP3, hP2, hPR, hPA, hPp, hPq, hP1]

/-- **The `.replyRecv` arm's transition (`replyRecvTransferOnCore`) is
invisible**: a refused pop admission writes nothing; otherwise the composite at
the answer the caller's fault record selects
(`endpointReplyRecvAnsweringOnCore_preserves_projection`). -/
theorem replyRecvTransferOnCore_preserves_projection {epId : SeLe4n.ObjId}
    {tid : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {label : Nat}
    {msg : IpcMessage} {grant : Bool} {c : CoreId} {st st' : SystemState}
    {summary : CapTransferSummary} (hValid : LabelingContextValid ctx)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
      threadObservable ctx observer t = false →
      PriorityInheritance.blockingServer s t = some server →
      threadObservable ctx observer server = false)
    (hReceiverHigh : threadObservable ctx observer tid = false)
    (hG : ctx.threadLabelOf tid = ctx.endpointLabelOf epId)
    (hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf prevCaller) = true)
    (hC : replyAnsweredCaller? st rid = some prevCaller)
    (hReplyTransfer : ∀ s, CNodeSlotsKept st s → capTransferHidden ctx observer
      (replyCapRequest st tid grant) (receiverCapTarget? st prevCaller) s)
    (hLegH : replyRecvReceiveLegHidden ctx observer
      (replyRecvCallerFaultAnswer? st prevCaller label msg) st epId tid rid prevCaller
      (replyRecvLegMessage (replyRecvCallerFaultAnswer? st prevCaller label msg) msg) grant c)
    (hQ : endpointQueueLabelsAgree ctx st) (hLend : lendingLabelsEqual ctx st)
    (hObjInv : st.objects.invExt) (hIdx : objectIndexSetComplete st)
    (hSet : st.objectIndexSet.table.invExt)
    (h : replyRecvTransferOnCore epId tid rid prevCaller label msg grant c st =
      .ok (summary, st')) :
    projectState ctx observer st' = projectState ctx observer st :=
  endpointReplyRecvAnsweringOnCore_preserves_projection hValid hBlockingChainHigh hReceiverHigh
    hG hFlow hC hReplyTransfer hLegH hQ hLend hObjInv hIdx hSet (replyRecvTransferOnCore_ok h).2

/-- **The reply-receive that completes a signal (`replyRecvCompletesSignalArm`)
is invisible** at a hidden receiver the reply gate admitted to the caller: the
`.reply` arm's transition (`replyTransferOnCoreChecked_preserves_projection`,
keeping the core's current thread), then, when the receive completes the bound
notification on the state it left, `completeSignalArm_preserves_projection`,
whose wait-queue tail is never read (the notification holds a word), under
the equal binding labels the reply carries. -/
theorem replyRecvCompletesSignalArm_preserves_projection {tid prevCaller : SeLe4n.ThreadId}
    {label : Nat} {msg : IpcMessage} {grant : Bool} {c : CoreId} {st st' : SystemState}
    (hValid : LabelingContextValid ctx)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
      threadObservable ctx observer t = false →
      PriorityInheritance.blockingServer s t = some server →
      threadObservable ctx observer server = false)
    (hReceiverHigh : threadObservable ctx observer tid = false)
    (hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf prevCaller) = true)
    (hTransfer : ∀ s, CNodeSlotsKept st s → capTransferHidden ctx observer
      (replyCapRequest st tid grant) (receiverCapTarget? st prevCaller) s)
    (hObjInv : st.objects.invExt) (hIdx : objectIndexSetComplete st)
    (hSet : st.objectIndexSet.table.invExt) (hLend : lendingLabelsEqual ctx st)
    (hLink : replyCallerLinkageReciprocal st)
    (h : replyRecvCompletesSignalArm ctx tid prevCaller label msg grant c st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨st1, h1, h2⟩ := replyRecvCompletesSignalArm_split h
  have hP1 := replyTransferOnCoreChecked_preserves_projection hValid hBlockingChainHigh
    hReceiverHigh hFlow hTransfer hObjInv hIdx hSet hLend hLink h1
  have L := LendersStep.replyTransferOnCoreChecked (ctx := ctx) hObjInv hLink h1
  rcases h2 with rfl | ⟨hSig, -, h3⟩
  · exact hP1
  · refine (completeSignalArm_preserves_projection hValid hReceiverHigh
      (fun ntfn _ hN hPB _ => by
        have := receiveCompletesSignal_pendingBadge hSig ntfn hN
        rw [hPB] at this
        cases this)
      L.invExt (L.stage hLend).2 h3).trans hP1

/-- **What the checked `.replyRecv` arm reads beyond its receiver, read at the
states its steps run from**: for the receive run alone (a skipped or refused
reply), part of the `.receive` arm's reading (the busy holder's reply-frame
context, the object index at the cancelled state, `receiveLegHidden` at the
leg's state); for an answered reply, the reply transfer's CNodes and
`replyRecvReceiveLegHidden` at the reply-receive's leg state.  Every premise is
a hidden-target or object-index fact; none is a projection equation. -/
structure ReplyRecvArmHidden (ctx : LabelingContext) (observer : IfObserver)
    (decoded : SyscallDecodeResult) (gate : SyscallGate) (tid : SeLe4n.ThreadId)
    (epId : SeLe4n.ObjId) (ec : CoreId) (st : SystemState) : Prop where
  busyReply : ∀ k tcb, recvBusyReplyHolderCode ctx tid gate decoded st = k + 1 →
    st.getTcb? ⟨k⟩ = some tcb → replyHeadContextHidden ctx observer st tcb
  cancelledIndex : objectIndexSetComplete (cancelRecvBusyReply ctx tid gate decoded ec st)
  cancelledIndexSet : (cancelRecvBusyReply ctx tid gate decoded ec st).objectIndexSet.table.invExt
  receiveLeg : receiveLegHidden ctx observer
    (receiveReturnSchedContext
      (Syscall.wordReceiveBlocks
        (callerSyscallWord (cancelRecvBusyReply ctx tid gate decoded ec st) tid))
      (cancelRecvBusyReply ctx tid gate decoded ec st) tid)
    epId tid
  replyTransfer : ∀ rid prevCaller b g,
    resolveReplyRecvReply gate decoded st = .ok (some (rid, prevCaller, b, g)) →
    ∀ s, CNodeSlotsKept st s → capTransferHidden ctx observer
      (replyCapRequest st tid g) (receiverCapTarget? st prevCaller) s
  replyRecvLeg : ∀ rid prevCaller b g,
    resolveReplyRecvReply gate decoded st = .ok (some (rid, prevCaller, b, g)) →
    replyRecvReceiveLegHidden ctx observer
      (replyRecvCallerFaultAnswer? st prevCaller decoded.msgInfo.label
        { registers := Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs
            decoded.msgInfo, badge := b })
      st epId tid rid prevCaller
      (replyRecvLegMessage (replyRecvCallerFaultAnswer? st prevCaller decoded.msgInfo.label
        { registers := Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs
            decoded.msgInfo, badge := b })
        { registers := Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs
            decoded.msgInfo, badge := b }) g ec

/-- **The checked `.replyRecv` arm's operation is invisible** at a hidden
receiver (seL4-MCS `handleReplyRecv`, the arm `dispatchWithCapChecked` runs on
a `.replyRecv` whose capability names an object): a denied receive writes
nothing; a skipped or refused reply runs the receive alone
(`receiveResolvedArm_afterBusyReplyCancel_preserves_projection`); an answered
reply runs the reply-receive that completes a signal
(`replyRecvCompletesSignalArm_preserves_projection`) or the reply-receive
(`replyRecvTransferOnCore_preserves_projection`) with the delivered message
staged.  The receive gate is two-way, so the endpoint carries the receiver's
label; the reply gate (`replyRecvReplyAnswers`) is one-way, so the answered
caller is hidden with the receiver. -/
theorem dispatchWithCapChecked_replyRecv_preserves_projection {decoded : SyscallDecodeResult}
    {tid : SeLe4n.ThreadId} {ec : CoreId} {gate : SyscallGate} {cap : Capability}
    {epId : SeLe4n.ObjId} {st st' : SystemState} (hValid : LabelingContextValid ctx)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
      threadObservable ctx observer t = false →
      PriorityInheritance.blockingServer s t = some server →
      threadObservable ctx observer server = false)
    (hId : decoded.syscallId = .replyRecv) (hT : cap.target = .object epId)
    (hReceiverHigh : threadObservable ctx observer tid = false)
    (H : ReplyRecvArmHidden ctx observer decoded gate tid epId ec st)
    (hQ : endpointQueueLabelsAgree ctx st) (hN : notificationLabelsAgree ctx st)
    (hLend : lendingLabelsEqual ctx st) (hLink : replyCallerLinkageReciprocal st)
    (hObjInv : st.objects.invExt) (hIdx : objectIndexSetComplete st)
    (hSet : st.objectIndexSet.table.invExt)
    (h : dispatchWithCapChecked ctx decoded tid ec gate cap st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  have hNone : dispatchCapabilityOnly decoded cap tid ec = none := by
    unfold dispatchCapabilityOnly; rw [hId]
  unfold dispatchWithCapChecked at h
  rw [hNone] at h
  dsimp only at h
  rw [hId] at h
  dsimp only at h
  rw [hT] at h
  dsimp only at h
  have hAlone : receiveResolvedArm ctx decoded gate tid epId ec
      (cancelRecvBusyReply ctx tid gate decoded ec st) = .ok ((), st') →
      projectState ctx observer st' = projectState ctx observer st := fun hR => by
    split at h
    · cases h
    rename_i hGate
    exact receiveResolvedArm_afterBusyReplyCancel_preserves_projection hValid hBlockingChainHigh
      hReceiverHigh (endpointFlowGate_implies_eq ctx epId _ _ (by simpa using hGate)).symm
      H.busyReply hQ hN hObjInv hIdx hSet hLend H.cancelledIndex H.cancelledIndexSet H.receiveLeg hR
  split at h
  · cases h
  rename_i hGate
  have hG : ctx.threadLabelOf tid = ctx.endpointLabelOf epId :=
    (endpointFlowGate_implies_eq ctx epId _ _ (by simpa using hGate)).symm
  split at h
  · exact hAlone h
  split at h
  · cases h
  · exact hAlone h
  rename_i rid prevCaller replyBadge replyGrant hRes
  split at h
  · rename_i hAns
    have hFlow : securityFlowsTo (ctx.threadLabelOf tid) (ctx.threadLabelOf prevCaller) = true := by
      unfold replyRecvReplyAnswers at hAns
      simp only [Bool.and_eq_true] at hAns
      exact hAns.1
    split at h
    · exact replyRecvCompletesSignalArm_preserves_projection hValid hBlockingChainHigh
        hReceiverHigh hFlow (H.replyTransfer rid prevCaller replyBadge replyGrant hRes) hObjInv hIdx
        hSet hLend hLink h
    · split at h
      · rename_i summary stX hX
        simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
        subst h
        have hI := endpointReplyRecvOnCore_preserves_objects_invExt _ _ _ _ _ _ _ _ _ _ hObjInv
          (replyRecvTransferOnCore_ok hX).2
        rw [stageDeliveredMessage_preserves_projection ctx observer stX tid _ hI]
        exact replyRecvTransferOnCore_preserves_projection hValid hBlockingChainHigh hReceiverHigh
          hG hFlow (resolveReplyRecvReply_answered _ _ _ _ _ _ _ hRes)
          (H.replyTransfer rid prevCaller replyBadge replyGrant hRes)
          (H.replyRecvLeg rid prevCaller replyBadge replyGrant hRes) hQ hLend hObjInv hIdx hSet hX
      · cases h
  · exact hAlone h

end ReplyRecvProjection

end SeLe4n.Kernel
