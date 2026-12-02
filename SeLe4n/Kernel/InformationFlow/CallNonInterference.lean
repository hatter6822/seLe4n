-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.ReceiveNonInterference

/-!
# The call arm, stated over its operation

The projection of the checked `.call` arm's operation (WS-SX SX52): the checked
cross-core call (`endpointCallCrossCoreDispatchChecked`), then the woken
receiver's staged delivery, at a hidden caller
(`endpointCallCrossCoreDispatchChecked_staged_preserves_projection`).  The call
gate is two-way, so the endpoint carries the caller's label, and under the
endpoint queues' labels (`endpointQueueLabelsAgree`) so does every thread the
leg writes beside the caller.

* **The leg** (`endpointCallOnCore`): a linking rendezvous
  (`endpointCallOnCore_call_path_NI`), a non-linking one (the receiver's
  receive completed and woken, the caller left `Inactive`), or the block (the
  caller enqueued, its state written, removed from the executing core).
* **The transfer** (`receiveTransferCaps`) at the state the leg leaves, whose
  CNodes are the pre-state's; its CNodes are taken hidden
  (`capTransferHidden`, the hidden-target kind the authority policy derives,
  D81).
* **The donation and the inheritance walk**: the caller's own context, hidden
  under equal binding labels, lent to the hidden receiver, and the walk from
  the receiver.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency

section CallProjection

variable {ctx : LabelingContext} {observer : IfObserver}

/-- A thread with a hidden thread's label is hidden. -/
theorem threadHigh_of_labelEq {a b : SeLe4n.ThreadId}
    (hE : ctx.threadLabelOf b = ctx.threadLabelOf a)
    (hA : threadObservable ctx observer a = false) : threadObservable ctx observer b = false := by
  unfold threadObservable at hA ⊢
  rw [hE]
  exact hA

/-- **The per-core call leg (`endpointCallOnCore`) is invisible** at a hidden
caller the endpoint admitted (`hG`, the call gate's label equation), under the
endpoint queues' labels: the endpoint is hidden through its object coherence,
and every thread the leg writes beside the caller (the receive queue's head,
its successor, the send queue's tail) carries the endpoint's label.  The
linking rendezvous is `endpointCallOnCore_call_path_NI`; the non-linking one
pops the receiver, completes its receive, wakes it, and leaves the caller
`Inactive`; the block enqueues the caller, writes its state, removes it from the
executing core and records its send capability. -/
theorem endpointCallOnCore_preserves_projection {epId : SeLe4n.ObjId}
    {caller : SeLe4n.ThreadId} {payload : SendPayload} {ec : CoreId}
    {st st' : SystemState} {sgi : Option (CoreId × SgiKind)}
    (hValid : LabelingContextValid ctx)
    (hCallerHigh : threadObservable ctx observer caller = false)
    (hG : ctx.threadLabelOf caller = ctx.endpointLabelOf epId)
    (hQ : endpointQueueLabelsAgree ctx st)
    (hObjInv : st.objects.invExt)
    (hIdx : objectIndexSetComplete st) (hSet : st.objectIndexSet.table.invExt)
    (h : endpointCallOnCore epId caller payload ec st = (st', .ok sgi)) :
    projectState ctx observer st' = projectState ctx observer st := by
  have hCO := hValid.coherenceImpliesObjectHigh observer caller hCallerHigh
  have hEpHigh : objectObservable ctx observer epId = false :=
    endpointObjectHigh_of_admittedThreadHigh ctx observer epId caller hValid
      (by rw [hG]; exact securityFlowsTo_refl _) hCallerHigh
  have hLab : ∀ t, ctx.threadLabelOf t = ctx.endpointLabelOf epId →
      threadObservable ctx observer t = false :=
    fun t ht => threadHigh_of_labelEq (ht.trans hG.symm) hCallerHigh
  cases hEp : st.getEndpoint? epId with
  | none =>
    unfold endpointCallOnCore at h
    rw [hEp] at h
    dsimp only at h
    split at h <;> cases h
  | some ep =>
    have hObj := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp
    have hEnds := hQ epId _ hObj
    simp only [endpointQueueEntryLabelsAgree] at hEnds
    cases hHead : ep.receiveQ.head with
    | none =>
      unfold endpointCallOnCore at h
      rw [hEp] at h
      dsimp only at h
      rw [hHead] at h
      dsimp only at h
      cases hEnq : endpointQueueEnqueue epId false caller st with
      | error e => rw [hEnq] at h; cases h
      | ok st1 =>
        rw [hEnq] at h
        dsimp only at h
        cases hS : storeTcbIpcStateAndMessage st1 caller (.blockedOnCall epId) none with
        | error e => rw [hS] at h; cases h
        | ok st2 =>
          rw [hS] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have hInv1 := endpointQueueEnqueue_preserves_objects_invExt epId false caller st st1
            hObjInv hEnq
          rw [recordSendCap_preserves_projection,
            removeRunnableOnCore_preserves_projection ctx observer _ caller ec hCallerHigh,
            storeTcbIpcStateAndMessage_preserves_projection ctx observer st1 st2 caller _ _ hCO
              hInv1 hS,
            endpointQueueEnqueue_preserves_projection ctx observer epId false caller st st1
              hEpHigh hCO (fun ep' t hO hT => by
                rw [hObj] at hO
                cases hO
                simp only [Bool.false_eq_true, ↓reduceIte] at hT
                exact hValid.coherenceImpliesObjectHigh observer t (hLab t (hEnds.1.2 t hT)))
              hObjInv hEnq]
    | some r =>
      have hRH := hLab r (hEnds.2.1 r hHead)
      have hRO := hValid.coherenceImpliesObjectHigh observer r hRH
      have hNext : ∀ (tcb : TCB) (s1 : SystemState) (rr : SeLe4n.ThreadId),
          endpointQueuePopHead epId true st = .ok (rr, tcb, s1) →
          rr = r ∧ ∀ n, tcb.queueNext = some n → objectObservable ctx observer n.toObjId = false := by
        intro tcb s1 rr hPop
        have hHd := endpointQueuePopHead_returns_head epId true st ep rr s1 hObj hPop
        simp only [↓reduceIte, hHead, Option.some.injEq] at hHd
        subst hHd
        refine ⟨rfl, fun n hN => ?_⟩
        have hPre := endpointQueuePopHead_returns_pre_tcb epId true st ep _ tcb s1 hObj hPop
        have hL := (hQ _ _ hPre).2 n hN
        exact hValid.coherenceImpliesObjectHigh observer n (threadHigh_of_labelEq hL hRH)
      by_cases hL : callRendezvousLinks st r payload = true
      · obtain ⟨recvTcb0, s1, s2, s4, s5, hPop, hStore, hCS, hLink, -⟩ :=
          endpointCallOnCore_ok_rendezvous_decompose epId caller payload ec st ep r hEp hHead hL
            sgi (by rw [h])
        have hP := endpointCallOnCore_call_path_NI ctx observer epId caller payload ec st ep r
          recvTcb0 s1 s2 s4 s5 hObj hHead hPop hStore hCS hLink hL hObjInv hSet hIdx hEpHigh hRH
          hRO hCallerHigh hCO ((hNext recvTcb0 s1 r hPop).2)
        rw [h] at hP
        exact hP
      · unfold endpointCallOnCore at h
        rw [hEp] at h
        dsimp only at h
        rw [hHead] at h
        dsimp only at h
        rw [if_neg hL] at h
        cases hPop : endpointQueuePopHead epId true st with
        | error e => rw [hPop] at h; cases h
        | ok triple =>
          obtain ⟨rr, tcb0, s1⟩ := triple
          rw [hPop] at h
          dsimp only at h
          obtain ⟨rfl, hN⟩ := hNext tcb0 s1 rr hPop
          cases hS : storeTcbReceiveComplete s1 rr (some (sendPayloadMessage st caller payload)) with
          | error e => rw [hS] at h; cases h
          | ok s2 =>
            rw [hS] at h
            dsimp only at h
            cases hC : lookupTcb st caller with
            | none => rw [hC] at h; cases h
            | some _ =>
              rw [hC] at h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              have hInv1 := endpointQueuePopHead_preserves_objects_invExt epId true st s1 rr tcb0
                hObjInv hPop
              have hInv2 := storeTcbReceiveComplete_preserves_objects_invExt s1 s2 rr _ hInv1 hS
              have hInvW := wakeThread_preserves_objects_invExt s2 rr ec hInv2
              rw [updateTcb_high_preserves_projection ctx observer _ caller _ hCO
                  (removeRunnableOnCore_objects_invExt _ caller ec hInvW),
                removeRunnableOnCore_preserves_projection ctx observer _ caller ec hCallerHigh,
                wakeThread_preserves_projection ctx observer s2 rr ec hRH hRO hInv2,
                storeTcbReceiveComplete_preserves_projection ctx observer s1 s2 rr _ hRO hInv1 hS,
                endpointQueuePopHead_preserves_projection ctx observer epId true st s1 rr tcb0
                  hEpHigh hRO hN hObjInv hPop]

/-- **The per-core call with its capability transfer
(`endpointCallWithCapsOnCore`) is invisible**: the leg
(`endpointCallOnCore_preserves_projection`), then, on a rendezvous that
transfers, `receiveTransferCaps_preserves_projection` at the state the leg
leaves, whose CNodes are the pre-state's (the leg is a kind-preserving write).
The transfer's CNodes are taken hidden (`capTransferHidden`, the hidden-target
kind the authority policy derives). -/
theorem endpointCallWithCapsOnCore_preserves_projection {epId : SeLe4n.ObjId}
    {caller : SeLe4n.ThreadId} {payload : SendPayload} {ec : CoreId}
    {st st' : SystemState} {r : CapTransferSummary × Option (CoreId × SgiKind)}
    (hValid : LabelingContextValid ctx)
    (hCallerHigh : threadObservable ctx observer caller = false)
    (hG : ctx.threadLabelOf caller = ctx.endpointLabelOf epId)
    (hQ : endpointQueueLabelsAgree ctx st)
    (hTransfer : ∀ s, CNodeSlotsKept st s → capTransferHidden ctx observer
      (sendCapRequest st epId caller payload)
      (((st.getEndpoint? epId).bind (·.receiveQ.head)).bind (receiverCapTarget? st)) s)
    (hObjInv : st.objects.invExt)
    (hIdx : objectIndexSetComplete st) (hSet : st.objectIndexSet.table.invExt)
    (h : endpointCallWithCapsOnCore epId caller payload ec st = (st', .ok r)) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold endpointCallWithCapsOnCore at h
  dsimp only at h
  have hK := CNodeSlotsKept.of_kindPreservingWrite
    (endpointCallOnCore_kindPreservingWrite epId caller payload ec st hObjInv)
  have hInv1 := endpointCallOnCore_preserves_objects_invExt epId caller payload ec st hObjInv
  generalize hC : endpointCallOnCore epId caller payload ec st = c at h hK hInv1
  obtain ⟨s1, res⟩ := c
  cases res with
  | error e => cases h
  | ok sgi =>
    have hP1 := endpointCallOnCore_preserves_projection hValid hCallerHigh hG hQ hObjInv hIdx
      hSet hC
    dsimp only at h hK hInv1
    split at h
    · cases h; exact hP1
    · split at h
      · split at h
        · cases h
        · rename_i summary s2 hT
          cases h
          exact (receiveTransferCaps_preserves_projection (hTransfer s1 hK) hInv1 hT).trans hP1
      · cases h; exact hP1

/-- **The full cross-core call (`endpointCallCrossCoreDispatch`) is invisible**:
the call with its transfer, then, on a linking rendezvous, the donation of the
caller's own context (hidden under equal binding labels, read back across the
leg, which keeps every binding) to the hidden receiver, and the inheritance walk
from the receiver. -/
theorem endpointCallCrossCoreDispatch_preserves_projection {epId : SeLe4n.ObjId}
    {caller : SeLe4n.ThreadId} {payload : SendPayload} {ec : CoreId}
    {st st' : SystemState} {r : CapTransferSummary × Option (CoreId × SgiKind)}
    (hValid : LabelingContextValid ctx)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
      threadObservable ctx observer t = false →
      PriorityInheritance.blockingServer s t = some server →
      threadObservable ctx observer server = false)
    (hCallerHigh : threadObservable ctx observer caller = false)
    (hG : ctx.threadLabelOf caller = ctx.endpointLabelOf epId)
    (hQ : endpointQueueLabelsAgree ctx st)
    (hTransfer : ∀ s, CNodeSlotsKept st s → capTransferHidden ctx observer
      (sendCapRequest st epId caller payload)
      (((st.getEndpoint? epId).bind (·.receiveQ.head)).bind (receiverCapTarget? st)) s)
    (hObjInv : st.objects.invExt)
    (hIdx : objectIndexSetComplete st) (hSet : st.objectIndexSet.table.invExt)
    (hBind : bindingLabelsEqual ctx st)
    (h : endpointCallCrossCoreDispatch epId caller payload ec st = (st', .ok r)) :
    projectState ctx observer st' = projectState ctx observer st := by
  have hCO := hValid.coherenceImpliesObjectHigh observer caller hCallerHigh
  unfold endpointCallCrossCoreDispatch at h
  dsimp only at h
  have hSame := endpointCallWithCapsOnCore_sameSchedContextBindings epId caller payload ec st
    hObjInv
  have hInv1 := endpointCallWithCapsOnCore_preserves_objects_invExt epId caller payload ec st
    hObjInv
  generalize hW : endpointCallWithCapsOnCore epId caller payload ec st = w at h hSame hInv1
  obtain ⟨s1, res⟩ := w
  cases res with
  | error e => cases h
  | ok v =>
    obtain ⟨summary, sgi⟩ := v
    have hP1 := endpointCallWithCapsOnCore_preserves_projection hValid hCallerHigh hG hQ
      hTransfer hObjInv hIdx hSet hW
    dsimp only at h hSame hInv1
    split at h
    · rename_i rcv hRcv
      have hRH : threadObservable ctx observer rcv = false := by
        split at hRcv
        · rename_i ep hEp
          have hObj := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hEp
          have hEnds := hQ epId _ hObj
          simp only [endpointQueueEntryLabelsAgree] at hEnds
          exact threadHigh_of_labelEq ((hEnds.2.1 rcv hRcv).trans hG.symm) hCallerHigh
        · cases hRcv
      split at h
      · split at h
        · rename_i cV rV hCV hRV
          have hCv : cV.val = caller := SeLe4n.ThreadId.toValid?_some_val_eq _ _ hCV
          have hRv : rV.val = rcv := SeLe4n.ThreadId.toValid?_some_val_eq _ _ hRV
          split at h
          · cases h
          · rename_i s2 hDon
            cases h
            have hP2 := applyCallDonationOnCore_preserves_projection
              (fun s hS => by
                rw [hCv, hRv] at hS
                exact callDonationSchedContext?_hidden hBind hCallerHigh
                  (callDonationSchedContext?_some_of_sameSchedContextBindings hSame caller rcv s
                    hS))
              (by rw [hCv]; exact hCO)
              (by rw [hRv]; exact hValid.coherenceImpliesObjectHigh observer rcv hRH) hInv1 hDon
            have hInv2 := applyCallDonationOnCore_preserves_objects_invExt _ _ _ _ _ _ hInv1 hDon
            exact (propagatePipChainCrossCore_preserves_projection ctx observer
              (hValid.coherenceImpliesObjectHigh observer) hBlockingChainHigh s2 rcv ec _ hRH
              hInv2).trans (hP2.trans hP1)
        · cases h
      · cases h; exact hP1
    · cases h; exact hP1

/-- **The checked cross-core call (`endpointCallCrossCoreDispatchChecked`) is
invisible** at a hidden caller: the gate admits only an endpoint carrying the
caller's label (two-way), and the admitted call is
`endpointCallCrossCoreDispatch_preserves_projection`. -/
theorem endpointCallCrossCoreDispatchChecked_preserves_projection {epId : SeLe4n.ObjId}
    {caller : SeLe4n.ThreadId} {payload : SendPayload} {ec : CoreId}
    {st st' : SystemState} {r : CapTransferSummary × Option (CoreId × SgiKind)}
    (hValid : LabelingContextValid ctx)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
      threadObservable ctx observer t = false →
      PriorityInheritance.blockingServer s t = some server →
      threadObservable ctx observer server = false)
    (hCallerHigh : threadObservable ctx observer caller = false)
    (hQ : endpointQueueLabelsAgree ctx st)
    (hTransfer : ∀ s, CNodeSlotsKept st s → capTransferHidden ctx observer
      (sendCapRequest st epId caller payload)
      (((st.getEndpoint? epId).bind (·.receiveQ.head)).bind (receiverCapTarget? st)) s)
    (hObjInv : st.objects.invExt)
    (hIdx : objectIndexSetComplete st) (hSet : st.objectIndexSet.table.invExt)
    (hBind : bindingLabelsEqual ctx st)
    (h : endpointCallCrossCoreDispatchChecked ctx epId caller payload ec st = (st', .ok r)) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold endpointCallCrossCoreDispatchChecked at h
  split at h
  · rename_i hGate
    have hG : ctx.threadLabelOf caller = ctx.endpointLabelOf epId :=
      (twoWayLabelGate_iff_eq _ _).mp (endpointFlowGate_implies_twoWay ctx epId _ _ hGate)
    exact endpointCallCrossCoreDispatch_preserves_projection hValid hBlockingChainHigh
      hCallerHigh hG hQ hTransfer hObjInv hIdx hSet hBind h
  · cases h

/-- **The `.call` arm's operation is invisible** at a hidden caller: the checked
cross-core call (`endpointCallCrossCoreDispatchChecked_preserves_projection`),
then the woken receiver's staged delivery. -/
theorem endpointCallCrossCoreDispatchChecked_staged_preserves_projection
    {epId : SeLe4n.ObjId} {caller : SeLe4n.ThreadId} {payload : SendPayload} {ec : CoreId}
    {st st' : SystemState} {summary : CapTransferSummary} {sgi : Option (CoreId × SgiKind)}
    (hValid : LabelingContextValid ctx)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
      threadObservable ctx observer t = false →
      PriorityInheritance.blockingServer s t = some server →
      threadObservable ctx observer server = false)
    (hCallerHigh : threadObservable ctx observer caller = false)
    (hQ : endpointQueueLabelsAgree ctx st)
    (hTransfer : ∀ s, CNodeSlotsKept st s → capTransferHidden ctx observer
      (sendCapRequest st epId caller payload)
      (((st.getEndpoint? epId).bind (·.receiveQ.head)).bind (receiverCapTarget? st)) s)
    (hObjInv : st.objects.invExt)
    (hIdx : objectIndexSetComplete st) (hSet : st.objectIndexSet.table.invExt)
    (hBind : bindingLabelsEqual ctx st)
    (h : endpointCallCrossCoreDispatchChecked ctx epId caller payload ec st =
      (st', .ok (summary, sgi))) :
    projectState ctx observer (Architecture.stageWokenDelivery st'
        ((st.getEndpoint? epId).bind (·.receiveQ.head)) summary.capInfo) =
      projectState ctx observer st := by
  have hInv' : st'.objects.invExt := by
    unfold endpointCallCrossCoreDispatchChecked at h
    split at h
    · have := endpointCallCrossCoreDispatch_preserves_objects_invExt epId caller payload ec st
        hObjInv
      rw [h] at this
      exact this
    · cases h
  exact (stageWokenDelivery_preserves_projection ctx observer st' _ _ hInv').trans
    (endpointCallCrossCoreDispatchChecked_preserves_projection hValid hBlockingChainHigh
      hCallerHigh hQ hTransfer hObjInv hIdx hSet hBind h)

end CallProjection

end SeLe4n.Kernel
