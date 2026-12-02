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
hidden holder, under equal binding labels: the holder's deschedule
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
    (hBind : bindingLabelsEqual ctx st) (hInv : st.objects.invExt)
    (h : replyRecvPostReceiveDonation tid recordedServer nextThread serverCore returned? st =
      .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  have hCoh := hValid.coherenceImpliesObjectHigh observer
  have hCtx0 : ∀ s, callDonationSchedContext? st nextThread tid = some s →
      objectObservable ctx observer s.toObjId = false :=
    fun s hS => callDonationSchedContext?_hidden hBind hNextHigh hS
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

end ReplyRecvProjection

end SeLe4n.Kernel
