-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.CallNonInterference

/-!
# The send arm, stated over its operation

The projection of the checked `.send` arm's operation (WS-SX SX52): the checked
cross-core send (`endpointSendCrossCoreDispatchChecked`), the woken receiver's
stash clear and its staged delivery, at a hidden sender.  The endpoint gate is
two-way, so the endpoint carries the sender's label, and under the endpoint
queues' labels (`endpointQueueLabelsAgree`) so does every thread the send writes
beside the sender: the receive queue's head and its successor, and the send
queue's tail.  The capability transfer's CNodes are taken hidden
(`capTransferHidden`), as the `.call` arm takes them.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency

/-- **The per-core send is a kind-preserving write**: a rendezvous pops the
receiver, completes its receive and wakes it; a block enqueues the sender,
writes its state, removes it from the core and records its send capability. -/
theorem endpointSendDualOnCore_kindPreservingWrite
    (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState)
    (hObjInv : st.objects.invExt) :
    kindPreservingWrite st (endpointSendDualOnCore endpointId sender payload executingCore st).1 := by
  unfold endpointSendDualOnCore
  cases hEp : st.getEndpoint? endpointId with
  | none => simp only; split <;> exact kindPreservingWrite.refl st
  | some ep =>
    simp only
    cases hHead : ep.receiveQ.head with
    | some receiver =>
      simp only
      cases hSnd : st.getTcb? sender with
      | none => simp only; exact kindPreservingWrite.refl st
      | some senderTcb =>
        simp only
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp only; exact kindPreservingWrite.refl st
        | ok popRes =>
          obtain ⟨popped, poppedTcb, st1⟩ := popRes
          simp only
          have w1 := endpointQueuePopHead_kindPreservingWrite hObjInv hPop
          have h1 := endpointQueuePopHead_preserves_objects_invExt endpointId true
            st st1 popped poppedTcb hObjInv hPop
          cases hStore : storeTcbReceiveComplete st1 popped
              (some (sendPayloadMessage st sender payload)) with
          | error e => simp only; exact kindPreservingWrite.refl st
          | ok st2 =>
            simp only
            have w2 := storeTcbReceiveComplete_kindPreservingWrite h1 hStore
            have h2 := storeTcbReceiveComplete_preserves_objects_invExt st1 st2 popped _ h1 hStore
            exact (w1.trans w2).trans (wakeThread_kindPreservingWrite st2 popped executingCore h2)
    | none =>
      simp only
      cases hEnq : endpointQueueEnqueue endpointId false sender st with
      | error e => simp only; exact kindPreservingWrite.refl st
      | ok st1 =>
        simp only
        have w1 := endpointQueueEnqueue_kindPreservingWrite hObjInv hEnq
        have h1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false sender
          st st1 hObjInv hEnq
        cases hStore : storeTcbIpcStateAndMessage st1 sender (.blockedOnSend endpointId) none with
        | error e => simp only; exact kindPreservingWrite.refl st
        | ok st2 =>
          simp only
          have w2 := storeTcbIpcStateAndMessage_kindPreservingWrite h1 hStore
          exact ((w1.trans w2).trans
            ((removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _).kindPreserving
              (removeRunnableOnCore_onlyObjectsSchedulerDiffer _ _ _).ghostsKept)).trans
            (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _).kindPreserving

section SendProjection

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **The per-core send (`endpointSendDualOnCore`) is invisible** at a hidden
sender the endpoint admitted (`hG`, the gate's label equation), under the
endpoint queues' labels: the endpoint is hidden through its object coherence,
and the receiver a rendezvous pops (with its successor) and the send queue's
tail carry the endpoint's label.  A rendezvous pops the receiver, completes its
receive and wakes it; a block enqueues the sender, writes its state, removes it
from the executing core and records its send capability. -/
theorem endpointSendDualOnCore_preserves_projection {epId : SeLe4n.ObjId}
    {sender : SeLe4n.ThreadId} {payload : SendPayload} {ec : CoreId}
    {st st' : SystemState} {sgi : Option (CoreId × SgiKind)}
    (hValid : LabelingContextValid ctx)
    (hSenderHigh : threadObservable ctx observer sender = false)
    (hG : ctx.threadLabelOf sender = ctx.endpointLabelOf epId)
    (hQ : endpointQueueLabelsAgree ctx st)
    (hObjInv : st.objects.invExt)
    (h : endpointSendDualOnCore epId sender payload ec st = (st', .ok sgi)) :
    projectState ctx observer st' = projectState ctx observer st := by
  have hSO := hValid.coherenceImpliesObjectHigh observer sender hSenderHigh
  have hEpHigh : objectObservable ctx observer epId = false :=
    endpointObjectHigh_of_admittedThreadHigh ctx observer epId sender hValid
      (by rw [hG]; exact securityFlowsTo_refl _) hSenderHigh
  have hLab : ∀ t, ctx.threadLabelOf t = ctx.endpointLabelOf epId →
      threadObservable ctx observer t = false :=
    fun t ht => threadHigh_of_labelEq (ht.trans hG.symm) hSenderHigh
  cases hEp : st.getEndpoint? epId with
  | none =>
    unfold endpointSendDualOnCore at h
    rw [hEp] at h
    dsimp only at h
    split at h <;> cases h
  | some ep =>
    have hObj := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp
    have hEnds := hQ epId _ hObj
    simp only [endpointQueueEntryLabelsAgree] at hEnds
    unfold endpointSendDualOnCore at h
    rw [hEp] at h
    dsimp only at h
    cases hHead : ep.receiveQ.head with
    | none =>
      rw [hHead] at h
      dsimp only at h
      cases hEnq : endpointQueueEnqueue epId false sender st with
      | error e => rw [hEnq] at h; cases h
      | ok st1 =>
        rw [hEnq] at h
        dsimp only at h
        cases hS : storeTcbIpcStateAndMessage st1 sender (.blockedOnSend epId) none with
        | error e => rw [hS] at h; cases h
        | ok st2 =>
          rw [hS] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have hInv1 := endpointQueueEnqueue_preserves_objects_invExt epId false sender st st1
            hObjInv hEnq
          rw [recordSendCap_preserves_projection,
            removeRunnableOnCore_preserves_projection ctx observer _ sender ec hSenderHigh,
            storeTcbIpcStateAndMessage_preserves_projection ctx observer st1 st2 sender _ _ hSO
              hInv1 hS,
            endpointQueueEnqueue_preserves_projection ctx observer epId false sender st st1
              hEpHigh hSO (fun ep' t hO hT => by
                rw [hObj] at hO
                cases hO
                simp only [Bool.false_eq_true, ↓reduceIte] at hT
                exact hValid.coherenceImpliesObjectHigh observer t (hLab t (hEnds.1.2 t hT)))
              hObjInv hEnq]
    | some r =>
      rw [hHead] at h
      dsimp only at h
      have hRH := hLab r (hEnds.2.1 r hHead)
      have hRO := hValid.coherenceImpliesObjectHigh observer r hRH
      cases hSnd : st.getTcb? sender with
      | none => rw [hSnd] at h; cases h
      | some _ =>
        rw [hSnd] at h
        dsimp only at h
        cases hPop : endpointQueuePopHead epId true st with
        | error e => rw [hPop] at h; cases h
        | ok triple =>
          obtain ⟨rr, tcb0, s1⟩ := triple
          rw [hPop] at h
          dsimp only at h
          have hHd := endpointQueuePopHead_returns_head epId true st ep rr s1 hObj hPop
          simp only [↓reduceIte, hHead, Option.some.injEq] at hHd
          subst hHd
          have hN : ∀ n, tcb0.queueNext = some n → objectObservable ctx observer n.toObjId = false := by
            intro n hN
            have hPre := endpointQueuePopHead_returns_pre_tcb epId true st ep _ tcb0 s1 hObj hPop
            have hL := (hQ _ _ hPre).2 n hN
            exact hValid.coherenceImpliesObjectHigh observer n (threadHigh_of_labelEq hL hRH)
          cases hS : storeTcbReceiveComplete s1 r (some (sendPayloadMessage st sender payload)) with
          | error e => rw [hS] at h; cases h
          | ok s2 =>
            rw [hS] at h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            have hInv1 := endpointQueuePopHead_preserves_objects_invExt epId true st s1 r tcb0
              hObjInv hPop
            rw [wakeThread_preserves_projection ctx observer s2 r ec hRH hRO
                (storeTcbReceiveComplete_preserves_objects_invExt s1 s2 r _ hInv1 hS),
              storeTcbReceiveComplete_preserves_projection ctx observer s1 s2 r _ hRO hInv1 hS,
              endpointQueuePopHead_preserves_projection ctx observer epId true st s1 r tcb0
                hEpHigh hRO hN hObjInv hPop]

/-- **The per-core send with its capability transfer
(`endpointSendDualWithCapsOnCore`) is invisible**, and keeps the object table
well formed: the send (`endpointSendDualOnCore_preserves_projection`), then, on
a rendezvous that transfers, `receiveTransferCaps_preserves_projection` at the
state the send leaves, whose CNodes are the pre-state's (the send is a
kind-preserving write).  The transfer's CNodes are taken hidden
(`capTransferHidden`, the hidden-target kind the authority policy derives). -/
theorem endpointSendDualWithCapsOnCore_preserves_projection {epId : SeLe4n.ObjId}
    {sender : SeLe4n.ThreadId} {payload : SendPayload} {ec : CoreId}
    {st st' : SystemState} {r : CapTransferSummary × Option (CoreId × SgiKind)}
    (hValid : LabelingContextValid ctx)
    (hSenderHigh : threadObservable ctx observer sender = false)
    (hG : ctx.threadLabelOf sender = ctx.endpointLabelOf epId)
    (hQ : endpointQueueLabelsAgree ctx st)
    (hTransfer : ∀ s, CNodeSlotsKept st s → capTransferHidden ctx observer
      (sendCapRequest st epId sender payload)
      (((st.getEndpoint? epId).bind (·.receiveQ.head)).bind (receiverCapTarget? st)) s)
    (hObjInv : st.objects.invExt)
    (h : endpointSendDualWithCapsOnCore epId sender payload ec st = (st', .ok r)) :
    projectState ctx observer st' = projectState ctx observer st ∧ st'.objects.invExt := by
  unfold endpointSendDualWithCapsOnCore at h
  dsimp only at h
  have hK := CNodeSlotsKept.of_kindPreservingWrite
    (endpointSendDualOnCore_kindPreservingWrite epId sender payload ec st hObjInv)
  have hInv1 := endpointSendDualOnCore_preserves_objects_invExt epId sender payload ec st hObjInv
  generalize hC : endpointSendDualOnCore epId sender payload ec st = c at h hK hInv1
  obtain ⟨s1, res⟩ := c
  cases res with
  | error e => cases h
  | ok sgi =>
    have hP1 := endpointSendDualOnCore_preserves_projection hValid hSenderHigh hG hQ hObjInv hC
    dsimp only at h hK hInv1
    split at h
    · cases h; exact ⟨hP1, hInv1⟩
    · split at h
      · split at h
        · cases h
        · rename_i summary s2 hT
          cases h
          exact ⟨(receiveTransferCaps_preserves_projection (hTransfer s1 hK) hInv1 hT).trans hP1,
            receiveTransferCaps_objects_invExt hInv1 hT⟩
      · cases h; exact ⟨hP1, hInv1⟩

/-- **The checked cross-core send (`endpointSendCrossCoreDispatchChecked`) is
invisible** at a hidden sender: the gate admits only an endpoint carrying the
sender's label (two-way), and the admitted send is
`endpointSendDualWithCapsOnCore_preserves_projection`. -/
theorem endpointSendCrossCoreDispatchChecked_preserves_projection {epId : SeLe4n.ObjId}
    {sender : SeLe4n.ThreadId} {payload : SendPayload} {ec : CoreId}
    {st st' : SystemState} {r : CapTransferSummary × Option (CoreId × SgiKind)}
    (hValid : LabelingContextValid ctx)
    (hSenderHigh : threadObservable ctx observer sender = false)
    (hQ : endpointQueueLabelsAgree ctx st)
    (hTransfer : ∀ s, CNodeSlotsKept st s → capTransferHidden ctx observer
      (sendCapRequest st epId sender payload)
      (((st.getEndpoint? epId).bind (·.receiveQ.head)).bind (receiverCapTarget? st)) s)
    (hObjInv : st.objects.invExt)
    (h : endpointSendCrossCoreDispatchChecked ctx epId sender payload ec st = (st', .ok r)) :
    projectState ctx observer st' = projectState ctx observer st ∧ st'.objects.invExt := by
  unfold endpointSendCrossCoreDispatchChecked at h
  split at h
  · rename_i hGate
    have hG : ctx.threadLabelOf sender = ctx.endpointLabelOf epId :=
      (twoWayLabelGate_iff_eq _ _).mp (endpointFlowGate_implies_twoWay ctx epId _ _ hGate)
    exact endpointSendDualWithCapsOnCore_preserves_projection hValid hSenderHigh hG hQ hTransfer
      hObjInv h
  · cases h

/-- **Clearing the woken receiver's stash is invisible** at a hidden receiver:
one store of its own TCB, or nothing. -/
theorem clearWokenReceiverStash_preserves_projection {receiver? : Option SeLe4n.ThreadId}
    {st st' : SystemState}
    (hHigh : ∀ t, receiver? = some t → objectObservable ctx observer t.toObjId = false)
    (hObjInv : st.objects.invExt)
    (h : clearWokenReceiverStash receiver? st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st ∧ st'.objects.invExt := by
  unfold clearWokenReceiverStash at h
  cases hR : receiver? with
  | none => rw [hR] at h; cases h; exact ⟨rfl, hObjInv⟩
  | some t =>
    rw [hR] at h
    dsimp only at h
    split at h
    · split at h
      · exact ⟨storeObject_preserves_projection ctx observer st st' _ _ (hHigh t hR) hObjInv h,
          storeObject_preserves_objects_invExt st st' _ _ hObjInv h⟩
      · cases h; exact ⟨rfl, hObjInv⟩
    · cases h; exact ⟨rfl, hObjInv⟩

/-- **The `.send` arm's operation is invisible** at a hidden sender: the checked
cross-core send (`endpointSendCrossCoreDispatchChecked_preserves_projection`),
the woken receiver's stash clear (the receiver, the receive queue's head,
carries the endpoint's label) and its staged delivery.  A non-blocking send to
an endpoint no receiver waits on drops the message and writes nothing. -/
theorem endpointSendCrossCoreDispatchChecked_staged_preserves_projection
    {epId : SeLe4n.ObjId} {sender : SeLe4n.ThreadId} {payload : SendPayload} {ec : CoreId}
    {st st1 st2 : SystemState} {summary : CapTransferSummary}
    {sgi : Option (CoreId × SgiKind)}
    (hValid : LabelingContextValid ctx)
    (hSenderHigh : threadObservable ctx observer sender = false)
    (hQ : endpointQueueLabelsAgree ctx st)
    (hTransfer : ∀ s, CNodeSlotsKept st s → capTransferHidden ctx observer
      (sendCapRequest st epId sender payload)
      (((st.getEndpoint? epId).bind (·.receiveQ.head)).bind (receiverCapTarget? st)) s)
    (hObjInv : st.objects.invExt)
    (h : endpointSendCrossCoreDispatchChecked ctx epId sender payload ec st =
      (st1, .ok (summary, sgi)))
    (hC : clearWokenReceiverStash ((st.getEndpoint? epId).bind (·.receiveQ.head)) st1 =
      .ok ((), st2)) :
    projectState ctx observer (Architecture.stageWokenDelivery st2
        ((st.getEndpoint? epId).bind (·.receiveQ.head)) summary.capInfo) =
      projectState ctx observer st := by
  have hGate : ctx.threadLabelOf sender = ctx.endpointLabelOf epId := by
    unfold endpointSendCrossCoreDispatchChecked at h
    split at h
    · rename_i hGate
      exact (twoWayLabelGate_iff_eq _ _).mp (endpointFlowGate_implies_twoWay ctx epId _ _ hGate)
    · cases h
  obtain ⟨hP1, hInv1⟩ := endpointSendCrossCoreDispatchChecked_preserves_projection hValid
    hSenderHigh hQ hTransfer hObjInv h
  have hRecv : ∀ t, (st.getEndpoint? epId).bind (·.receiveQ.head) = some t →
      objectObservable ctx observer t.toObjId = false := by
    intro t ht
    cases hEp : st.getEndpoint? epId with
    | none => rw [hEp] at ht; cases ht
    | some ep =>
      rw [hEp] at ht
      have hObj := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp
      have hEnds := hQ epId _ hObj
      simp only [endpointQueueEntryLabelsAgree] at hEnds
      exact hValid.coherenceImpliesObjectHigh observer t
        (threadHigh_of_labelEq ((hEnds.2.1 t ht).trans hGate.symm) hSenderHigh)
  obtain ⟨hP2, hInv2⟩ := clearWokenReceiverStash_preserves_projection hRecv hInv1 hC
  exact (stageWokenDelivery_preserves_projection ctx observer st2 _ _ hInv2).trans
    (hP2.trans hP1)

end SendProjection

end SeLe4n.Kernel
