-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.OperationLiftNonInterference
import SeLe4n.Kernel.ContextLenders.CapabilityOnly
import SeLe4n.Kernel.QueueLabels.ThreadLifecycle

/-!
# The suspend and the restart, stated over the operation

The `.tcbSuspend` and `.tcbResume` dispatch arms' projection theorems, each over
the operation the arm calls (WS-SX SX52, D78/D80):

* `.tcbSuspend` (`suspendThreadOnCore`, seL4's `suspend`): the IPC cancel with
  the frame's head cut, the inheritance revert, the deschedule, the state
  writes, the release removal, the yield-link cancel and the executing core's
  scheduling point.
* `.tcbResume` (`restartThreadOnCore`, seL4's `restart`): the fault retirement,
  then the resume, after the suspend for a thread blocked in an IPC.

They replace the closure forms over the boot-core model operations, which took
the projection result as a premise.

The suspend's release removal edits the context the victim runs on.  That
context's thread word names the victim, so its label is the victim's
(`bindingLabelsEqual`), read at the state the teardown reaches: the teardown
only clears binding words (`LendersFrame.cancelIpcKeepingContexts`, a lenders
frame once the head cut leaves no donation to hand back), so every word there
was there at the entry.  The scheduling point at the executing core reads that
core's queue and current thread; the teardown only takes threads off them
(`schedulingPointShrink`), so what it reads stays hidden.

Both arms are capability-only: their target is the capability's thread, run
through no flow gate, so each theorem takes the target hidden (D81).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency

/-! ### The lenders frame of the suspend's cancel -/

namespace LendersFrame

/-- **The IPC teardown with no donation to hand back is a lenders frame**: each
arm dequeues, cuts or restores, and the reply arm's donation return is the
identity. -/
theorem cancelIpcBlockingOfNoDonation (st : SystemState) (t : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt)
    (hD : Lifecycle.Suspend.cancelledCallerDonation? st t tcb = none) :
    LendersFrame st (Lifecycle.Suspend.cancelIpcBlocking st t tcb) := by
  cases hB : tcb.ipcState with
  | ready => unfold Lifecycle.Suspend.cancelIpcBlocking; rw [hB]; exact refl hInv
  | blockedOnSend e | blockedOnReceive e | blockedOnCall e =>
    unfold Lifecycle.Suspend.cancelIpcBlocking; rw [hB]
    exact (removeFromBlockingEndpoint st t e hInv).andThen fun h => restoreToReadyCancelled _ t h
  | blockedOnReply ep rt =>
    rw [cancelIpcBlocking_replyArm_unfold st t tcb hB]
    have hR : Lifecycle.Suspend.returnDonationToCancelledCaller st t tcb = st := by
      unfold Lifecycle.Suspend.returnDonationToCancelledCaller; rw [hD]
    rw [hR]
    exact ((cutThreadReplyFrameOut st tcb hInv).andThen fun h =>
      restoreToReadyCancelled _ t h).andThen fun h =>
        (consumeReplyLink _ t tcb h).andThen fun h => unlinkReplyWaiterOpt _ t _ h
  | blockedOnNotification n =>
    unfold Lifecycle.Suspend.cancelIpcBlocking; rw [hB]
    exact (removeFromNotificationWaitQueue st t hInv).andThen fun h => restoreToReadyCancelled _ t h

/-- **seL4-MCS's `cancelIPC` as the suspend runs it is a lenders frame**: the
head cut, after which the frame heads nothing, so the teardown hands nothing
back. -/
theorem cancelIpcKeepingContexts (st : SystemState) (t : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : st.objects.invExt) :
    LendersFrame st (Lifecycle.Suspend.cancelIpcKeepingContexts st t tcb) :=
  (cutCancelledCallerHead st tcb hInv).andThen fun h =>
    cancelIpcBlockingOfNoDonation _ t tcb h
      (Lifecycle.Suspend.cancelledCallerDonation?_cutCancelledCallerHead st t tcb hInv)

/-- **The thread suspend is a lenders frame**: its cancel hands nothing back
(`cancelIpcKeepingContexts`), and every later step is a frame. -/
theorem suspendThreadOnCore {st st' : SystemState} {vtid : SeLe4n.ValidThreadId}
    {executingCore : CoreId} {sgi? : Option (CoreId × SgiKind)} (hInv : st.objects.invExt)
    (hStep : Lifecycle.Suspend.suspendThreadOnCore st vtid executingCore = .ok (st', sgi?)) :
    LendersFrame st st' := by
  simp only [Lifecycle.Suspend.suspendThreadOnCore] at hStep
  split at hStep
  case h_2 => exact absurd hStep (by simp)
  case h_1 tcb hT =>
    split at hStep
    case isTrue => cases hStep; exact refl hInv
    case isFalse hA =>
      have S1 := cancelIpcKeepingContexts st vtid.val tcb hInv
      have S2 : LendersFrame st
          (match PriorityInheritance.blockingServer st vtid.val with
           | some serverId => (PriorityInheritance.propagatePipChainCrossCore
               (Lifecycle.Suspend.cancelIpcKeepingContexts st vtid.val tcb) serverId executingCore).1
           | none => Lifecycle.Suspend.cancelIpcKeepingContexts st vtid.val tcb) := by
        cases PriorityInheritance.blockingServer st vtid.val with
        | none => exact S1
        | some serverId => exact S1.andThen fun h => propagatePipChainCrossCore _ _ _ _ h
      have S3 := S2.andThen fun h => descheduleAt _ vtid.val (placedCoreOf? st vtid.val) h
      have S4 := S3.andThen fun h =>
        (show LendersFrame _ (Lifecycle.Suspend.clearPendingStateValid _ vtid) by
          unfold Lifecycle.Suspend.clearPendingStateValid Lifecycle.Suspend.clearPendingState
          exact updateTcb _ _ _ h)
      have S5 := S4.andThen fun h => updateTcb _ vtid.val (fun t => { t with threadState := .Inactive }) h
      have S6 := S5.andThen fun h => releaseRemoveThread _ vtid.val h
      have S7 := S6.andThen fun h => cancelYieldTo _ vtid.val h
      exact S7.andThen fun h => suspendRescheduleOnCore h hStep

end LendersFrame

/-! ### The executing core's scheduling point across the teardown -/

/-- **Core `c`'s scheduling point shrinks**: every thread on its queue after the
step was on it before, and its current thread after the step was its current
thread before. -/
structure schedulingPointShrink (c : CoreId) (st st' : SystemState) : Prop where
  queue : ∀ x, x ∈ st'.scheduler.runQueueOnCore c → x ∈ st.scheduler.runQueueOnCore c
  current : ∀ t, st'.scheduler.currentOnCore c = some t → st.scheduler.currentOnCore c = some t

namespace schedulingPointShrink

theorem refl (c : CoreId) (st : SystemState) : schedulingPointShrink c st st :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem trans {c : CoreId} {a b d : SystemState} (h1 : schedulingPointShrink c a b)
    (h2 : schedulingPointShrink c b d) : schedulingPointShrink c a d :=
  ⟨fun x h => h1.queue x (h2.queue x h), fun t h => h1.current t (h2.current t h)⟩

theorem of_eq {c : CoreId} {st st' : SystemState}
    (hQ : st'.scheduler.runQueueOnCore c = st.scheduler.runQueueOnCore c)
    (hC : st'.scheduler.currentOnCore c = st.scheduler.currentOnCore c) :
    schedulingPointShrink c st st' :=
  ⟨fun _ h => hQ ▸ h, fun _ h => hC ▸ h⟩

theorem of_scheduler_eq {c : CoreId} {st st' : SystemState} (h : st'.scheduler = st.scheduler) :
    schedulingPointShrink c st st' :=
  of_eq (by rw [h]) (by rw [h])

/-- The head cut writes no run queue. -/
theorem cutCancelledCallerHead (c : CoreId) (st : SystemState) (tcb : TCB) :
    schedulingPointShrink c st (Lifecycle.Suspend.cutCancelledCallerHead st tcb) := by
  refine of_eq ?_ (cutCancelledCallerHead_currentOnCore st tcb c)
  exact Lifecycle.Suspend.cutCancelledCallerHead_closed
    (fun s => s.scheduler.runQueueOnCore c = st.scheduler.runQueueOnCore c)
    (fun s s1 _ _ _ h _ _ hS => by
      show (SystemState.updateSchedContext s1 _ _).scheduler.runQueueOnCore c = _
      rw [SystemState.updateSchedContext_scheduler, storeObject_scheduler_eq s s1 _ _ hS]
      exact h)
    (fun s _ _ _ _ h _ _ _ => by
      dsimp only
      rw [markKeyChangeFrom_runQueueOnCore, SystemState.updateTcb_scheduler]; exact h)
    st tcb rfl

/-- The suspend's cancel: the head cut, then the teardown, which writes objects
alone. -/
theorem cancelIpcKeepingContexts (c : CoreId) (st : SystemState) (t : SeLe4n.ThreadId)
    (tcb : TCB) :
    schedulingPointShrink c st (Lifecycle.Suspend.cancelIpcKeepingContexts st t tcb) :=
  (cutCancelledCallerHead c st tcb).trans (of_eq
    (by unfold Lifecycle.Suspend.cancelIpcKeepingContexts
        rw [Lifecycle.Suspend.cancelIpcBlocking_scheduler_eq]; rfl)
    (by unfold Lifecycle.Suspend.cancelIpcKeepingContexts
        rw [Lifecycle.Suspend.cancelIpcBlocking_scheduler_eq]; rfl))

/-- The inheritance walk re-buckets threads inside the queues that hold them. -/
theorem propagatePipChainCrossCore (c : CoreId) (st : SystemState) (t : SeLe4n.ThreadId)
    (ec : CoreId) (fuel : Nat) :
    schedulingPointShrink c st (PriorityInheritance.propagatePipChainCrossCore st t ec fuel).1 :=
  ⟨fun x h => (PriorityInheritance.propagatePipChainCrossCore_mem_runQueueOnCore _ _ _ _ _ _).mp h,
   fun _ h => by rwa [PriorityInheritance.propagatePipChainCrossCore_currentOnCore] at h⟩

/-- The deschedule takes the thread off one queue and one current slot. -/
theorem descheduleAt (c : CoreId) (st : SystemState) (t : SeLe4n.ThreadId)
    (p : Option CoreId) : schedulingPointShrink c st (Kernel.descheduleAt st t p) := by
  unfold Kernel.descheduleAt
  split
  · rename_i d
    by_cases hd : d = c
    · subst hd
      refine ⟨fun x h => ?_, fun u h => ?_⟩
      · rw [removeRunnableOnCore_runQueueOnCore_self] at h
        exact ((RunQueue.mem_remove _ _ _).mp h).1
      · rw [removeRunnableOnCore_currentOnCore_self] at h
        split at h
        · cases h
        · exact h
    · exact of_eq (removeRunnableOnCore_runQueueOnCore_ne st t d c hd)
        (removeRunnableOnCore_currentOnCore_ne st t d c hd)
  · exact refl c st

/-- A thread record rewrite writes no scheduler state. -/
theorem updateTcb (c : CoreId) (st : SystemState) (t : SeLe4n.ThreadId) (f : TCB → TCB) :
    schedulingPointShrink c st (st.updateTcb t f) :=
  of_scheduler_eq (SystemState.updateTcb_scheduler st t f)

/-- The release removal edits release state alone. -/
theorem releaseRemoveThread (c : CoreId) (st : SystemState) (t : SeLe4n.ThreadId) :
    schedulingPointShrink c st (Lifecycle.Suspend.releaseRemoveThread st t) := by
  rcases Lifecycle.Suspend.releaseRemoveThread_cases st t with e | ⟨s, -, e⟩ <;> rw [e]
  · exact refl c st
  · exact of_eq (SchedContextOps.purgeReplenishment_runQueueOnCore st s c)
      (SchedContextOps.purgeReplenishment_currentOnCore st s c)

/-- The yield-link cancel writes objects alone. -/
theorem cancelYieldTo (c : CoreId) (st : SystemState) (t : SeLe4n.ThreadId) :
    schedulingPointShrink c st (Kernel.cancelYieldTo st t) :=
  of_scheduler_eq (SystemState.cancelYieldTo_scheduler st t)

end schedulingPointShrink

/-- **A scheduling point stays hidden across a shrink**, with the store's table
invariant and the queue's agreement with the links at the state it reaches. -/
theorem schedulingPointHidden.of_shrink {ctx : LabelingContext} {observer : IfObserver}
    {c : CoreId} {st st' : SystemState} (h : schedulingPointHidden ctx observer st c)
    (hS : schedulingPointShrink c st st') (hInv : st'.objects.invExt)
    (hRef : st'.runQueueRefinedOnCore c) : schedulingPointHidden ctx observer st' c :=
  ⟨hInv, hRef, fun t ht => h.queue t (hS.queue t ht), fun t ht => h.current t (hS.current t ht),
    h.idle⟩

section SuspendResumeProjection

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **The yield-link cancel of a hidden thread is invisible**: it clears the
context's yield-from word and the thread's yield-to word, both of which the
projection strips, and the thread is hidden besides. -/
theorem cancelYieldTo_preserves_projection_of_hidden (st : SystemState) (t : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (hT : objectObservable ctx observer t.toObjId = false) :
    projectState ctx observer (cancelYieldTo st t) = projectState ctx observer st := by
  unfold cancelYieldTo
  split
  · split
    · rfl
    · rename_i k _
      have hW := projectedObjectsWrite.updateSchedContext (ctx := ctx) (observer := observer) st
        ⟨k⟩ SchedContext.yieldCleared hInv
        (fun x => by simp [projectKernelObject, SchedContext.yieldCleared])
      exact (updateTcb_high_preserves_projection ctx observer _ t _ hT
        (SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hInv)).trans hW.projection
  · rfl

/-- A core whose queue holds only hidden threads is seen with an empty queue, so
a step invisible on that core keeps its queue hidden. -/
theorem queueHiddenOn_of_lowEquivalent {st st' : SystemState} {c : CoreId}
    (hL : lowEquivalentOnCore ctx observer st' st c) (h : queueHiddenOn ctx observer st c) :
    queueHiddenOn ctx observer st' c := by
  intro x hx
  have e : projectRunnableOnCore ctx observer st' c = projectRunnableOnCore ctx observer st c :=
    congrArg ObservableState.runnable hL
  have h0 : projectRunnableOnCore ctx observer st c = [] := by
    unfold projectRunnableOnCore
    refine List.filter_eq_nil_iff.mpr fun y hy => ?_
    rw [h y ((RunQueue.mem_toList_iff_mem _ _).mp hy)]
    exact Bool.false_ne_true
  cases hO : threadObservable ctx observer x
  · rfl
  · have hm : x ∈ projectRunnableOnCore ctx observer st' c :=
      List.mem_filter.mpr ⟨(RunQueue.mem_toList_iff_mem _ _).mpr hx, hO⟩
    rw [e, h0] at hm
    cases hm

/-- **The suspend's tail is invisible** once its cancel and revert are: the
deschedule and the two writes to the hidden victim, the release removal of the
context its thread word names (labelled as the victim, read from the entry's
binding labels across the frame), the yield-link cancel (two words the
projection strips) and the executing core's scheduling point, which reads
only what it read at the entry, less what the teardown took off. -/
theorem suspendTail_projection_schedulingPoint {st S2 st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {p : Option CoreId} {rc ec : CoreId} {wc ld : Bool}
    {sgi : Option (CoreId × SgiKind)}
    (hValid : LabelingContextValid ctx)
    (hVictimHigh : threadObservable ctx observer vtid.val = false)
    (hBind : bindingLabelsEqual ctx st) (hSched : schedulingPointHidden ctx observer st ec)
    (hP : projectState ctx observer S2 = projectState ctx observer st)
    (hInv : S2.objects.invExt) (hRef : S2.runQueueRefined)
    (hK : schedulingPointShrink ec st S2) (hB : bindingViewsShrink st S2)
    (hStep : Lifecycle.Suspend.suspendRescheduleOnCore
      (cancelYieldTo (Lifecycle.Suspend.releaseRemoveThread
        ((Lifecycle.Suspend.clearPendingStateValid (descheduleAt S2 vtid.val p) vtid).updateTcb
          vtid.val (fun t => { t with threadState := .Inactive })) vtid.val) vtid.val)
      rc ec wc ld = .ok (st', sgi)) :
    projectState ctx observer st' = projectState ctx observer st ∧
      schedulingPointHidden ctx observer st' ec ∧ st'.runQueueRefined := by
  have hObjHigh := hValid.coherenceImpliesObjectHigh observer vtid.val hVictimHigh
  -- the deschedule
  have hP3 : projectState ctx observer (descheduleAt S2 vtid.val p) = projectState ctx observer S2 := by
    unfold descheduleAt
    split
    · exact removeRunnableOnCore_preserves_projection ctx observer S2 vtid.val _ hVictimHigh
    · rfl
  have hL3 := (descheduleAt_runQueueStage S2 vtid.val p).1.links hInv hRef
  have hF3 := LendersFrame.descheduleAt S2 vtid.val p hInv
  have hK3 := schedulingPointShrink.descheduleAt ec S2 vtid.val p
  generalize descheduleAt S2 vtid.val p = S3 at hStep hP3 hL3 hF3 hK3
  unfold Lifecycle.Suspend.clearPendingStateValid Lifecycle.Suspend.clearPendingState at hStep
  generalize hS4 : S3.updateTcb vtid.val (fun tcb => { tcb with
      pendingMessage := none
      timeoutBudget := none
      queuePrevCode := 0
      queueNextCode := 0
      queuePPrevCode := 0 }) = S4 at hStep
  have hI4 : S4.objects.invExt := hS4 ▸ SystemState.updateTcb_preserves_objects_invExt S3 vtid.val _ hL3.1
  have hP4 : projectState ctx observer S4 = projectState ctx observer S2 :=
    hS4 ▸ (updateTcb_high_preserves_projection ctx observer S3 vtid.val _ hObjHigh hL3.1).trans hP3
  have hL4 : S4.objects.invExt ∧ S4.runQueueRefined :=
    hS4 ▸ (SystemState.RunQueueLinkStage.updateTcb S3 vtid.val (f := fun tcb => { tcb with
      pendingMessage := none
      timeoutBudget := none
      queuePrevCode := 0
      queueNextCode := 0
      queuePPrevCode := 0 }) (fun _ _ => rfl)).links hL3.1 hL3.2
  have hF4 : LendersFrame S2 S4 := hS4 ▸ hF3.andThen fun h => LendersFrame.updateTcb S3 vtid.val _ h
  have hK4 : schedulingPointShrink ec S2 S4 := hS4 ▸ hK3.trans (schedulingPointShrink.updateTcb ec S3 _ _)
  clear hS4 hP3 hL3 hF3 hK3
  have hI5 := SystemState.updateTcb_preserves_objects_invExt S4 vtid.val
    (fun t => { t with threadState := .Inactive }) hI4
  have hP5 := (updateTcb_high_preserves_projection ctx observer S4 vtid.val
    (fun t => { t with threadState := .Inactive }) hObjHigh hI4).trans hP4
  have hL5 := (SystemState.RunQueueLinkStage.updateTcb S4 vtid.val
    (f := fun t => { t with threadState := .Inactive }) (fun _ _ => rfl)).links hL4.1 hL4.2
  have hF5 := hF4.andThen fun h =>
    LendersFrame.updateTcb S4 vtid.val (fun t => { t with threadState := .Inactive }) h
  have hK5 := hK4.trans (schedulingPointShrink.updateTcb ec S4 vtid.val
    (fun t => { t with threadState := .Inactive }))
  have hInact : ∀ t, (S4.updateTcb vtid.val
      (fun t => { t with threadState := .Inactive })).getTcb? vtid.val = some t →
      t.threadState = .Inactive := by
    intro t ht
    rw [SystemState.updateTcb_getTcb?_self _ _ _ hI4] at ht
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ht
    rfl
  generalize S4.updateTcb vtid.val (fun t => { t with threadState := .Inactive }) = S5
    at hStep hI5 hP5 hL5 hF5 hK5 hInact
  -- the release removal: the context whose thread word names the victim
  have hP6 : projectState ctx observer (Lifecycle.Suspend.releaseRemoveThread S5 vtid.val) =
      projectState ctx observer S5 := by
    rcases Lifecycle.Suspend.releaseRemoveThread_cases S5 vtid.val with e | ⟨s, hs, e⟩ <;> rw [e]
    obtain ⟨sc, hsc, hb⟩ := Lifecycle.Suspend.releaseEntryOf?_some hs
    have hV : contextThreadView S5 s = vtid.val.val + 1 := by
      unfold contextThreadView
      rw [hsc]
      exact (SeLe4n.ThreadId.ofOptCode_eq_some_iff _ _).mp hb
    have hL := (bindingLabelsEqual_iff_views.mp hBind).2.1 s vtid.val
      ((hB.trans hF5.links.binding).context s _ hV)
    refine purgeReplenishment_preserves_projection ctx observer S5 s ?_
    unfold objectObservable; rw [← hL]; exact hVictimHigh
  have hL6 := (releaseRemoveThread_runQueueStage S5 vtid.val hInact).1.links hL5.1 hL5.2
  have hK6 := hK5.trans (schedulingPointShrink.releaseRemoveThread ec S5 vtid.val)
  generalize Lifecycle.Suspend.releaseRemoveThread S5 vtid.val = S6 at hStep hP6 hL6 hK6
  -- the yield-link cancel
  have hP7 := (cancelYieldTo_preserves_projection_of_hidden S6 vtid.val hL6.1 hObjHigh).trans hP6
  have hL7 := (SystemState.cancelYieldTo_runQueueStage S6 vtid.val).1.links hL6.1 hL6.2
  have hK7 := hK6.trans (schedulingPointShrink.cancelYieldTo ec S6 vtid.val)
  generalize cancelYieldTo S6 vtid.val = S7 at hStep hP7 hL7 hK7
  -- the executing core's scheduling point
  have hSP := hSched.of_shrink (hK.trans hK7) hL7.1 (hL7.2 ec)
  obtain ⟨g, e⟩ := Lifecycle.Suspend.suspendRescheduleOnCore_eq_state S7 rc ec wc ld
  rw [e, Except.ok.injEq, Prod.mk.injEq] at hStep
  rw [← hStep.1]
  have hP0 := hP7.trans (hP5.trans hP)
  have hRes : projectState ctx observer (handleRescheduleOnCoreState S7 ec) =
        projectState ctx observer st ∧
      schedulingPointHidden ctx observer (handleRescheduleOnCoreState S7 ec) ec ∧
      (handleRescheduleOnCoreState S7 ec).runQueueRefined := by
    have hLE := handleRescheduleOnCoreState_lowEquivalent S7 ec hSP
    have hLR := (handleRescheduleSgiOnCore_runQueueEntryStage
      (handleRescheduleSgiOnCore_eq_state S7 ec)).1.links hL7.1 hL7.2
    exact ⟨(hLE bootCoreId).trans hP0, ⟨hLR.1, hLR.2 ec, queueHiddenOn_of_lowEquivalent (hLE ec)
      hSP.queue, currentHiddenOn_of_lowEquivalent hLE hSP.current, hSP.idle⟩, hLR.2⟩
  unfold Lifecycle.Suspend.suspendRescheduleState
  repeat' split
  all_goals first
    | exact hRes
    | exact ⟨hP0, hSP, hL7.2⟩

/-- **seL4-MCS's `cancelIPC` as the suspend runs it is invisible** when the
victim and the context its reply frame heads are hidden: the head cut
(`cutCancelledCallerHead_hidden`), then the teardown of a hidden victim
(`cancelIpcBlocking_preserves_projection_high`), which owes nothing once the
frame heads no context.  The queue labels and the object index carry across the
cut. -/
theorem cancelIpcKeepingContexts_preserves_projection_of_hidden {st : SystemState}
    {t : SeLe4n.ThreadId} {tcb : TCB} (hValid : LabelingContextValid ctx)
    (hHigh : threadObservable ctx observer t = false) (hInv : st.objects.invExt)
    (hQ : endpointQueueLabelsAgree ctx st) (hN : notificationLabelsAgree ctx st)
    (hIdx : objectIndexSetComplete st) (hSet : st.objectIndexSet.table.invExt)
    (hRh : replyHeadContextHidden ctx observer st tcb) :
    projectState ctx observer (Lifecycle.Suspend.cancelIpcKeepingContexts st t tcb) =
      projectState ctx observer st := by
  unfold Lifecycle.Suspend.cancelIpcKeepingContexts
  have hC := cutCancelledCallerHead_hidden ctx observer st tcb hInv hRh.frameHead
  obtain ⟨hIC, hCC, hSC⟩ := cutCancelledCallerHead_objectIndexFacts st tcb hInv hIdx hSet
  have F := QueueLabelsFrame.of_frame (RecordsFrame.cutCancelledCallerHead st tcb hInv)
  refine (cancelIpcBlocking_preserves_projection_high ctx observer _ t tcb hValid hHigh hIC
    (F.endpointQueue ctx hQ) (F.ntfn ctx hN) hCC hSC
    (cancelledDonationContextHigh_of_no_donation ctx observer _ t tcb
      (Lifecycle.Suspend.cancelledCallerDonation?_cutCancelledCallerHead st t tcb hInv))
    ?_).trans hC
  intro ep rt hB rid hRo
  have e : Lifecycle.Suspend.cutCancelledCallerHead st tcb =
      Lifecycle.Suspend.cutHeadFrameKeepingContext st rid := by
    unfold Lifecycle.Suspend.cutCancelledCallerHead Lifecycle.Suspend.cutThreadHeadFrameKeepingContext
    rw [hB, hRo]
  rw [e]
  exact replyFrameHeadHolderDonation_of_no_head _ _ _ (replyFrameHeadHolder?_of_no_head _ _
    (Lifecycle.Suspend.replyFrameHeadContext?_cutHeadFrameKeepingContext st rid hInv))

/-- **The suspend (`suspendThreadOnCore`) is invisible**, and it leaves the
executing core's scheduling point hidden and the run queues refined: an
`Inactive` victim is left as it is; otherwise the IPC cancel
(`cancelIpcKeepingContexts_preserves_projection_of_hidden`), the inheritance
revert from the hidden server (`propagatePipChainCrossCore_preserves_projection`),
then the tail (`suspendTail_projection_schedulingPoint`). -/
theorem suspendThreadOnCore_projection_schedulingPoint {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {executingCore : CoreId} {sgi : Option (CoreId × SgiKind)}
    (hValid : LabelingContextValid ctx)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
      threadObservable ctx observer t = false →
      PriorityInheritance.blockingServer s t = some server →
      threadObservable ctx observer server = false)
    (hVictimHigh : threadObservable ctx observer vtid.val = false)
    (hRh : ∀ tcb, st.getTcb? vtid.val = some tcb → replyHeadContextHidden ctx observer st tcb)
    (hQ : endpointQueueLabelsAgree ctx st) (hN : notificationLabelsAgree ctx st)
    (hBind : bindingLabelsEqual ctx st)
    (hSched : schedulingPointHidden ctx observer st executingCore)
    (hRefined : st.runQueueRefined)
    (hIdx : objectIndexSetComplete st) (hSet : st.objectIndexSet.table.invExt)
    (hStep : Lifecycle.Suspend.suspendThreadOnCore st vtid executingCore = .ok (st', sgi)) :
    projectState ctx observer st' = projectState ctx observer st ∧
      schedulingPointHidden ctx observer st' executingCore ∧ st'.runQueueRefined := by
  have hInv := hSched.objects
  unfold Lifecycle.Suspend.suspendThreadOnCore at hStep
  dsimp only at hStep
  split at hStep
  · rename_i tcb hT
    split at hStep
    · rw [Except.ok.injEq, Prod.mk.injEq] at hStep; rw [← hStep.1]
      exact ⟨rfl, hSched, hRefined⟩
    have hP1 := cancelIpcKeepingContexts_preserves_projection_of_hidden (t := vtid.val) hValid
      hVictimHigh hInv hQ hN hIdx hSet (hRh tcb hT)
    have hL1 := (cancelIpcKeepingContexts_runQueueStage st vtid.val tcb).1.links hInv hRefined
    have hF1 := LendersFrame.cancelIpcKeepingContexts st vtid.val tcb hInv
    have hK1 := schedulingPointShrink.cancelIpcKeepingContexts executingCore st vtid.val tcb
    cases hBS : PriorityInheritance.blockingServer st vtid.val with
    | none =>
      rw [hBS] at hStep
      dsimp only at hStep
      exact suspendTail_projection_schedulingPoint hValid hVictimHigh hBind hSched hP1 hL1.1 hL1.2 hK1
        hF1.links.binding hStep
    | some srv =>
      rw [hBS] at hStep
      dsimp only at hStep
      generalize hS2 : (PriorityInheritance.propagatePipChainCrossCore
        (Lifecycle.Suspend.cancelIpcKeepingContexts st vtid.val tcb) srv executingCore).1 = S2
        at hStep
      have hP2 : projectState ctx observer S2 = projectState ctx observer st := by
        rw [← hS2]
        exact (propagatePipChainCrossCore_preserves_projection ctx observer
          (hValid.coherenceImpliesObjectHigh observer) hBlockingChainHigh _ srv executingCore _
          (hBlockingChainHigh st _ srv hVictimHigh hBS) hL1.1).trans hP1
      have hL2 : S2.objects.invExt ∧ S2.runQueueRefined := by
        rw [← hS2]
        exact (PriorityInheritance.propagatePipChainCrossCore_runQueueStage _ srv executingCore
          _).1.links hL1.1 hL1.2
      have hF2 : LendersFrame st S2 := by
        rw [← hS2]
        exact hF1.andThen fun h => LendersFrame.propagatePipChainCrossCore _ srv executingCore _ h
      have hK2 : schedulingPointShrink executingCore st S2 := by
        rw [← hS2]
        exact hK1.trans (schedulingPointShrink.propagatePipChainCrossCore executingCore _ srv
          executingCore _)
      exact suspendTail_projection_schedulingPoint hValid hVictimHigh hBind hSched hP2 hL2.1 hL2.2 hK2
        hF2.links.binding hStep
  · cases hStep

/-- **The live `.tcbSuspend` arm (`suspendThreadOnCore`) preserves the
projection** when the victim is hidden, with the context its reply frame heads
and the executing core's scheduling point; the blocking graph never leads from a
hidden thread to a visible one, and the entry's labels agree (the queue links,
the notification links, the binding pairs).  An `Inactive` victim is left as it
is.  Otherwise: the IPC cancel
(`cancelIpcKeepingContexts_preserves_projection_of_hidden`), the inheritance
revert from the hidden server (`propagatePipChainCrossCore_preserves_projection`),
then the tail (`suspendTail_projection_schedulingPoint`). -/
theorem suspendThreadOnCore_preserves_projection {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {executingCore : CoreId} {sgi : Option (CoreId × SgiKind)}
    (hValid : LabelingContextValid ctx)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
      threadObservable ctx observer t = false →
      PriorityInheritance.blockingServer s t = some server →
      threadObservable ctx observer server = false)
    (hVictimHigh : threadObservable ctx observer vtid.val = false)
    (hRh : ∀ tcb, st.getTcb? vtid.val = some tcb → replyHeadContextHidden ctx observer st tcb)
    (hQ : endpointQueueLabelsAgree ctx st) (hN : notificationLabelsAgree ctx st)
    (hBind : bindingLabelsEqual ctx st)
    (hSched : schedulingPointHidden ctx observer st executingCore)
    (hRefined : st.runQueueRefined)
    (hIdx : objectIndexSetComplete st) (hSet : st.objectIndexSet.table.invExt)
    (hStep : Lifecycle.Suspend.suspendThreadOnCore st vtid executingCore = .ok (st', sgi)) :
    projectState ctx observer st' = projectState ctx observer st :=
  (suspendThreadOnCore_projection_schedulingPoint hValid hBlockingChainHigh hVictimHigh hRh hQ hN
    hBind hSched hRefined hIdx hSet hStep).1

/-- The retired closure form `suspendThread_preserves_projection` (its
projection premise for every result the suspend reaches) follows from the step
form, over the operation the `.tcbSuspend` arm calls. -/
example {st : SystemState} {vtid : SeLe4n.ValidThreadId} {executingCore : CoreId}
    (hValid : LabelingContextValid ctx)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
      threadObservable ctx observer t = false →
      PriorityInheritance.blockingServer s t = some server →
      threadObservable ctx observer server = false)
    (hVictimHigh : threadObservable ctx observer vtid.val = false)
    (hRh : ∀ tcb, st.getTcb? vtid.val = some tcb → replyHeadContextHidden ctx observer st tcb)
    (hQ : endpointQueueLabelsAgree ctx st) (hN : notificationLabelsAgree ctx st)
    (hBind : bindingLabelsEqual ctx st)
    (hSched : schedulingPointHidden ctx observer st executingCore)
    (hRefined : st.runQueueRefined)
    (hIdx : objectIndexSetComplete st) (hSet : st.objectIndexSet.table.invExt) :
    ∀ stFinal sgi, Lifecycle.Suspend.suspendThreadOnCore st vtid executingCore = .ok (stFinal, sgi) →
      projectState ctx observer stFinal = projectState ctx observer st :=
  fun _ _ hStep => suspendThreadOnCore_preserves_projection hValid hBlockingChainHigh hVictimHigh
    hRh hQ hN hBind hSched hRefined hIdx hSet hStep

/-- **The resume's ready mark is invisible** for a hidden thread: the IPC clear,
then the state and boost write, both in the thread's hidden slot. -/
theorem resumeReadyMidState_preserves_projection_of_hidden (st : SystemState)
    (t : SeLe4n.ThreadId) (hInv : st.objects.invExt)
    (hT : objectObservable ctx observer t.toObjId = false) :
    projectState ctx observer (Lifecycle.Suspend.resumeReadyMidState st t) =
      projectState ctx observer st := by
  unfold Lifecycle.Suspend.resumeReadyMidState
  dsimp only
  exact (updateTcb_high_preserves_projection ctx observer _ t _ hT
    (Lifecycle.Suspend.restoreToReady_invExt st t hInv)).trans
    (restoreToReady_preserves_projection_high ctx observer st t hT hInv)

/-- **The resume's context step is invisible** when the context the thread runs
on is hidden: the refill-unblock check rewrites that context in its slot, and
the settle edits only its release state. -/
theorem resumeContext_preserves_projection_of_hidden (st : SystemState) (t : SeLe4n.ThreadId)
    (home : CoreId) (hInv : st.objects.invExt)
    (hS : ∀ tcb s, st.getTcb? t = some tcb → tcb.schedContextBinding.scId? = some s →
      objectObservable ctx observer s.toObjId = false) :
    projectState ctx observer (Lifecycle.Suspend.resumeContext st t home) =
      projectState ctx observer st := by
  unfold Lifecycle.Suspend.resumeContext
  split
  · rfl
  · rename_i tcb hT
    split
    · rfl
    · rename_i s hs
      split
      · rfl
      · have hH := hS tcb s hT hs
        exact (settleReturnedContext_preserves_projectionOnCore ctx observer _ home s bootCoreId
          hH).trans (hiddenObjectsWrite.updateSchedContext st s _ hInv hH).projection

/-- **The live resume (`resumeThreadOnCore`) preserves the projection** when
the thread is hidden, with the executing core's scheduling point, and the
entry's binding labels agree: the ready mark
(`resumeReadyMidState_preserves_projection_of_hidden`) and the key hook, which
writes flags no view shows; the context step on the context the thread's binding
names, labelled as the thread across the mark
(`resumeContext_preserves_projection_of_hidden`); the wake of the hidden thread
on its home core; and, when that core is the executing core, its scheduling
point, which reads its queue with the hidden thread added. -/
theorem resumeThreadOnCore_preserves_projection {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {executingCore : CoreId} {sgi : Option (CoreId × SgiKind)}
    (hValid : LabelingContextValid ctx)
    (hHigh : threadObservable ctx observer vtid.val = false)
    (hBind : bindingLabelsEqual ctx st)
    (hSched : schedulingPointHidden ctx observer st executingCore)
    (hRefined : st.runQueueRefined) (hH : holdersNameTheirContexts st)
    (hStep : Lifecycle.Suspend.resumeThreadOnCore st vtid executingCore = .ok (st', sgi)) :
    projectState ctx observer st' = projectState ctx observer st := by
  have hInv := hSched.objects
  have hObjHigh := hValid.coherenceImpliesObjectHigh observer vtid.val hHigh
  unfold Lifecycle.Suspend.resumeThreadOnCore at hStep
  dsimp only at hStep
  split at hStep
  · rename_i tcb hT
    split at hStep
    · cases hStep
    -- the ready mark and the key hook
    have hIA : (markKeyChangeFrom st (Lifecycle.Suspend.resumeReadyMidState st vtid.val)
        vtid.val).objects.invExt := by
      rw [markKeyChangeFrom_objects]; exact resumeReadyMidState_objects_invExt st _ hInv
    have hPA : projectState ctx observer (markKeyChangeFrom st
        (Lifecycle.Suspend.resumeReadyMidState st vtid.val) vtid.val) =
        projectState ctx observer st :=
      (markKeyChangeFrom_extract_frame (projectState ctx observer) _ _ vtid.val
        (fun _ _ => rfl)).trans
        (resumeReadyMidState_preserves_projection_of_hidden st vtid.val hInv hObjHigh)
    have hFA := (LendersFrame.resumeReadyMidState st vtid.val hInv).andThen fun h =>
      LendersFrame.markKeyChangeFrom st _ vtid.val h
    have hBindA := bindingLabelsEqual_of_shrink hBind hFA.links.binding
    have hKA : schedulingPointShrink executingCore st (markKeyChangeFrom st
        (Lifecycle.Suspend.resumeReadyMidState st vtid.val) vtid.val) :=
      schedulingPointShrink.of_eq
        (by rw [markKeyChangeFrom_runQueueOnCore, PriorityInheritance.resumeReadyMidState_scheduler_eq])
        (by rw [markKeyChangeFrom_currentOnCore, PriorityInheritance.resumeReadyMidState_scheduler_eq])
    -- the context step
    have hPB := (resumeContext_preserves_projection_of_hidden (ctx := ctx) (observer := observer)
      _ vtid.val (determineTargetCore st vtid.val) hIA (fun t s hT' hs => by
        have hL := hBindA.bound ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT') hs
        unfold objectObservable; rw [← hL]; exact hHigh)).trans hPA
    have hIB := Lifecycle.Suspend.resumeContext_objects_invExt _ vtid.val
      (determineTargetCore st vtid.val) hIA
    have hKB := hKA.trans (schedulingPointShrink.of_eq
      ((Lifecycle.Suspend.resumeContext_releaseOnlyWrite _ vtid.val
        (determineTargetCore st vtid.val)).runQueueOnCore executingCore)
      (Lifecycle.Suspend.resumeContext_currentOnCore _ vtid.val _ executingCore))
    have hFA' : SystemState.RunQueueFrameStage (SystemState.HeldBy st vtid.val) st
        (markKeyChangeFrom st (Lifecycle.Suspend.resumeReadyMidState st vtid.val) vtid.val) :=
      (resumeReadyMidState_runQueueFrameStage st vtid.val).trans
        ((markKeyChangeFrom_runQueueStage _ _ _).toFrame _)
    have hSB := resumeContext_runQueueStage (determineTargetCore st vtid.val) hFA' hH hT
      (fun _ => hIA)
      (fun hInv => by
        rw [markKeyChangeFrom_getTcb?, Lifecycle.Suspend.resumeReadyMidState_binding st _ hInv, hT]
        rfl)
      (fun hInv s => by
        rw [markKeyChangeFrom_getSchedContext?,
          Lifecycle.Suspend.resumeReadyMidState_getSchedContext? st _ hInv])
    split at hStep
    · -- the wake on the home core
      have hPC := (enqueueRunnableOnCore_preserves_projection ctx observer _
        (determineTargetCore st vtid.val) vtid.val hHigh hObjHigh hIB).trans hPB
      split at hStep
      · split at hStep
        · rename_i st4 hR
          rw [Except.ok.injEq, Prod.mk.injEq] at hStep
          rw [← hStep.1]
          rw [handleRescheduleSgiOnCore_eq_state, Except.ok.injEq] at hR
          rw [← hR]
          have hLC := (hSB.1.trans (enqueueRunnableOnCore_runQueueLinkStage _
            (determineTargetCore st vtid.val) vtid.val)).links hInv hRefined
          have hSP : schedulingPointHidden ctx observer (enqueueRunnableOnCore
              (Lifecycle.Suspend.resumeContext (markKeyChangeFrom st
                (Lifecycle.Suspend.resumeReadyMidState st vtid.val) vtid.val) vtid.val
                (determineTargetCore st vtid.val))
              (determineTargetCore st vtid.val) vtid.val) executingCore :=
            ⟨hLC.1, hLC.2 executingCore,
              queueHiddenOn_enqueueRunnableOnCore hHigh
                (fun x hx => hSched.queue x (hKB.queue x hx)),
              fun t ht => hSched.current t (hKB.current t (by
                rwa [enqueueRunnableOnCore_currentOnCore] at ht)),
              hSched.idle⟩
          have hR' := handleRescheduleOnCoreState_lowEquivalent _ executingCore hSP bootCoreId
          unfold lowEquivalentOnCore at hR'
          rw [projectStateOnCore_bootCore, projectStateOnCore_bootCore] at hR'
          exact hR'.trans hPC
        · cases hStep
      · rw [Except.ok.injEq, Prod.mk.injEq] at hStep; rw [← hStep.1]; exact hPC
    · rw [Except.ok.injEq, Prod.mk.injEq] at hStep; rw [← hStep.1]; exact hPB
  · cases hStep

/-- **The resume after the fault retire is invisible**: the retire rewrites the
hidden thread's record alone (`retirePendingFaultForResume`, a restart frame or
the fault's discard), keeping the scheduler, the binding words and the context
holders, so the resume's premises carry
(`resumeThreadOnCore_preserves_projection`). -/
theorem retireThenResume_preserves_projection {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {executingCore : CoreId} {sgi : Option (CoreId × SgiKind)}
    (hValid : LabelingContextValid ctx)
    (hHigh : threadObservable ctx observer vtid.val = false)
    (hBind : bindingLabelsEqual ctx st)
    (hSched : schedulingPointHidden ctx observer st executingCore)
    (hRefined : st.runQueueRefined) (hH : holdersNameTheirContexts st)
    (hStep : Lifecycle.Suspend.resumeThreadOnCore (retirePendingFaultForResume st vtid.val) vtid
      executingCore = .ok (st', sgi)) :
    projectState ctx observer st' = projectState ctx observer st := by
  have hInv := hSched.objects
  have hObjHigh := hValid.coherenceImpliesObjectHigh observer vtid.val hHigh
  have hP : projectState ctx observer (retirePendingFaultForResume st vtid.val) =
      projectState ctx observer st := by
    unfold retirePendingFaultForResume
    split
    · split
      · split
        · unfold discardPendingFault
          exact updateTcb_high_preserves_projection ctx observer st vtid.val _ hObjHigh hInv
        · unfold applyFaultRestart
          exact updateTcb_high_preserves_projection ctx observer st vtid.val _ hObjHigh hInv
      · rfl
    · rfl
  have hF := LendersFrame.retirePendingFaultForResume st vtid.val hInv
  have hL := (retirePendingFaultForResume_runQueueStage st vtid.val).1.links hInv hRefined
  have hE := retirePendingFaultForResume_scheduler_eq st vtid.val
  refine (resumeThreadOnCore_preserves_projection hValid hHigh
    (bindingLabelsEqual_of_shrink hBind hF.links.binding)
    (hSched.of_shrink (schedulingPointShrink.of_scheduler_eq hE) hL.1 (hL.2 executingCore)) hL.2
    (hH.retirePendingFaultForResume vtid.val hInv) hStep).trans hP

/-- **The live `.tcbResume` arm (`restartThreadOnCore`, seL4's `restart`)
preserves the projection** when the thread is hidden, under the suspend's
premises and the context holders' agreement with the bindings: a thread that is
not stopped is left as it is; an `Inactive` one is resumed after its fault is
retired (`retireThenResume_preserves_projection`); one blocked in an IPC is
suspended first (`suspendThreadOnCore_projection_schedulingPoint`), which keeps
the executing core's scheduling point hidden, the run queues refined, the
binding words (`LendersFrame.suspendThreadOnCore`) and the holders
(`suspendThreadOnCore_holdersNameTheirContexts`). -/
theorem restartThreadOnCore_preserves_projection {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {executingCore : CoreId} {sgi : Option (CoreId × SgiKind)}
    (hValid : LabelingContextValid ctx)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
      threadObservable ctx observer t = false →
      PriorityInheritance.blockingServer s t = some server →
      threadObservable ctx observer server = false)
    (hHigh : threadObservable ctx observer vtid.val = false)
    (hRh : ∀ tcb, st.getTcb? vtid.val = some tcb → replyHeadContextHidden ctx observer st tcb)
    (hQ : endpointQueueLabelsAgree ctx st) (hN : notificationLabelsAgree ctx st)
    (hBind : bindingLabelsEqual ctx st)
    (hSched : schedulingPointHidden ctx observer st executingCore)
    (hRefined : st.runQueueRefined) (hH : holdersNameTheirContexts st)
    (hIdx : objectIndexSetComplete st) (hSet : st.objectIndexSet.table.invExt)
    (hStep : Lifecycle.Suspend.restartThreadOnCore st vtid executingCore = .ok (st', sgi)) :
    projectState ctx observer st' = projectState ctx observer st := by
  have hInv := hSched.objects
  rcases Lifecycle.Suspend.restartThreadOnCore_cases hStep with hRes | ⟨st1, sgi1, hSus, hRes⟩ |
    ⟨rfl, -⟩
  · exact retireThenResume_preserves_projection hValid hHigh hBind hSched hRefined hH hRes
  · obtain ⟨hP1, hSP1, hR1⟩ := suspendThreadOnCore_projection_schedulingPoint hValid
      hBlockingChainHigh hHigh hRh hQ hN hBind hSched hRefined hIdx hSet hSus
    exact (retireThenResume_preserves_projection hValid hHigh
      (bindingLabelsEqual_of_shrink hBind (LendersFrame.suspendThreadOnCore hInv hSus).links.binding)
      hSP1 hR1 (suspendThreadOnCore_holdersNameTheirContexts hInv hH hSus) hRes).trans hP1
  · rfl

/-- The retired closure form `resumeThread_preserves_projection` (its
projection premise for every result the resume reaches) follows from the step
form, over the operation the `.tcbResume` arm calls. -/
example {st : SystemState} {vtid : SeLe4n.ValidThreadId} {executingCore : CoreId}
    (hValid : LabelingContextValid ctx)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
      threadObservable ctx observer t = false →
      PriorityInheritance.blockingServer s t = some server →
      threadObservable ctx observer server = false)
    (hHigh : threadObservable ctx observer vtid.val = false)
    (hRh : ∀ tcb, st.getTcb? vtid.val = some tcb → replyHeadContextHidden ctx observer st tcb)
    (hQ : endpointQueueLabelsAgree ctx st) (hN : notificationLabelsAgree ctx st)
    (hBind : bindingLabelsEqual ctx st)
    (hSched : schedulingPointHidden ctx observer st executingCore)
    (hRefined : st.runQueueRefined) (hH : holdersNameTheirContexts st)
    (hIdx : objectIndexSetComplete st) (hSet : st.objectIndexSet.table.invExt) :
    ∀ stFinal sgi, Lifecycle.Suspend.restartThreadOnCore st vtid executingCore = .ok (stFinal, sgi) →
      projectState ctx observer stFinal = projectState ctx observer st :=
  fun _ _ hStep => restartThreadOnCore_preserves_projection hValid hBlockingChainHigh hHigh hRh hQ
    hN hBind hSched hRefined hH hIdx hSet hStep

end SuspendResumeProjection

end SeLe4n.Kernel
