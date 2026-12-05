/-
Copyright (c) 2026 seLe4n contributors. All rights reserved.
Released under GPL-3.0-or-later license as described in the file LICENSE.
-/
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.BlockedNotResident
import SeLe4n.Kernel.IPC.Invariant.ReplySignalFrame
import SeLe4n.Kernel.SchedContext.Invariant.NotificationLinkStages
import SeLe4n.Kernel.ReplyRecvRefusalErrors

/-!
# The syscall arms' readiness frames, and the syscall entry's carry

WS-ZA ZA6.20.  A syscall arm blocks the caller and no other thread: each arm is
`readyKeptStage` off the caller (`BlockedNotResident.lean`), composed over the
link stages its run-queue proof (`RunQueueEntryStage`) already names.  The
blocking arms block the caller with their one IPC-state store
(`storeTcbIpcStateAndMessage_readyKeptStage`); every other step is a run-queue,
switch or dispatch stage, which keeps `StateMono`, or a TCB write that keeps
the IPC state.  The frames are a family beside the arms' entry-stage proofs,
not a field of `RunQueueEntryStage`: a thread dispatched mid-step and blocked
later in the same step would break a field composed stage by stage.  The
routed dispatch, the checked entry and the ABI dispatch keep every thread but
the executing core's current thread ready
(`syscallDispatchFromAbi_readyKeptStage`), and
`syscallDispatchEntryState_preserves_blockedNotResident` closes the entry with
`settleThenActivateOnCore_blockedNotResident`.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)
open SeLe4n.Kernel.Lifecycle.Suspend
open Architecture.RegisterDecode
open Architecture.SyscallArgDecode

/-- **A reply holder's cancel blocks no thread** (WS-SX SX4): every other
thread keeps its IPC state, and the holder was blocked before it. -/
theorem cancelReplyHolder_readyKeptStage {S : SeLe4n.ThreadId → Prop} (st : SystemState)
    (holder : SeLe4n.ThreadId) (ec : CoreId) :
    readyKeptStage S st (cancelReplyHolder st holder ec) := fun hI _ t _ hRA x hx => by
  by_cases hth : t = holder
  · subst hth
    rcases cancelReplyHolder_cases st t ec with e | ⟨tcb, hL, hB, -⟩
    · rw [e] at hx; exact hRA x hx
    · exact absurd (hRA tcb ((SystemState.getTcb?_eq_some_iff _ _ _).mpr
        (lookupTcb_some_objects st t tcb hL))) hB
  · have e := cancelReplyHolder_ipcStateKeptExcept st holder ec hI t hth
    rw [hx] at e
    cases h0 : st.getTcb? t with
    | none => rw [h0] at e; cases e
    | some y =>
      rw [h0] at e
      have e' : x.ipcState = y.ipcState := Option.some.inj e
      rw [e']; exact hRA y h0

namespace readyKeptStage

variable {S : SeLe4n.ThreadId → Prop}

theorem of_eq {st st' : SystemState} (h : st' = st) : readyKeptStage S st st' := by
  subst h; exact refl _

end readyKeptStage

/-! ### Writes to one thread -/

/-- **A TCB store at a thread's own key keeps every other thread's readiness.** -/
theorem storeObject_tcb_readyKeptStage {st st' : SystemState} {tid : SeLe4n.ThreadId}
    {o : KernelObject} (hS : storeObject tid.toObjId o st = .ok ((), st')) :
    readyKeptStage (· = tid) st st' := fun hI _ t hn hr x hx => by
  rw [storeObject_getTcb?_ne st st' _ _ t
    (fun h' => hn (ThreadId.toObjId_injective _ _ h')) hI hS] at hx
  exact hr x hx

theorem readyKeptStage.updateTcb {S : SeLe4n.ThreadId → Prop} (st : SystemState)
    (tid : SeLe4n.ThreadId) (f : TCB → TCB)
    (hf : ∀ x, x.ipcState = .ready → (f x).ipcState = .ready) :
    readyKeptStage S st (st.updateTcb tid f) :=
  fun hI _ => readyKeptExcept_updateTcb st tid f hI hf

/-- A deschedule, then an off-queue write that keeps a ready thread ready. -/
theorem removeRunnableThenWrite_readyKeptStage {S : SeLe4n.ThreadId → Prop} (st : SystemState)
    (tid : SeLe4n.ThreadId) (c : CoreId) (f : TCB → TCB)
    (hf : ∀ x, x.ipcState = .ready → (f x).ipcState = .ready) :
    readyKeptStage S st ((removeRunnableOnCore st tid c).updateTcb tid f) :=
  have hS := SystemState.RunQueueStage.runDescheduleOnCore st c tid
  (readyKeptStage.of_stage hS).trans hS.1 (.updateTcb _ tid f hf)

theorem descheduleAtThenWrite_readyKeptStage {S : SeLe4n.ThreadId → Prop} (st : SystemState)
    (tid : SeLe4n.ThreadId) (c? : Option CoreId) (f : TCB → TCB)
    (hf : ∀ x, x.ipcState = .ready → (f x).ipcState = .ready) :
    readyKeptStage S st ((descheduleAt st tid c?).updateTcb tid f) :=
  have hS := descheduleAt_runQueueStage st tid c?
  (readyKeptStage.of_stage hS).trans hS.1 (.updateTcb _ tid f hf)

/-! ### The notification wait and the replies -/

theorem notificationWait_block_readyKeptStage {st st1 st2 st3 : SystemState}
    {notificationId : SeLe4n.ObjId} {ntfn n' : Notification} {waiter : SeLe4n.ThreadId}
    {tcb : TCB} {s : ThreadIpcState} {m : Option IpcMessage} {tail : Option SeLe4n.ThreadId}
    {c : CoreId}
    (hN : st.getNotification? notificationId = some ntfn)
    (hT : lookupTcb st waiter = some tcb)
    (hS1 : storeObject notificationId (.notification n') st = .ok ((), st1))
    (hCode : n'.schedContextCode = ntfn.schedContextCode)
    (hS2 : storeTcbIpcStateAndMessage_fromTcb st1 waiter tcb s m = .ok st2)
    (hL : linkNtfnWaiter st2 waiter tail = .ok st3)
    (hCur : st.scheduler.currentOnCore c = some waiter) (hNI : isIdleThreadId waiter = false) :
    readyKeptStage (· = waiter) st (removeRunnableOnCore st3 waiter c) := by
  have hC1 : st1.scheduler.currentOnCore c = some waiter :=
    currentOnCore_of_scheduler_eq (storeObject_scheduler_eq _ _ _ _ hS1) hCur
  have hC3 : st3.scheduler.currentOnCore c = some waiter :=
    currentOnCore_of_scheduler_eq (linkNtfnWaiter_scheduler_eq hL)
      (currentOnCore_of_scheduler_eq (storeTcbIpcStateAndMessage_fromTcb_scheduler_eq hS2) hC1)
  have hNs := storeObject_notificationOver_runQueueStage hN hS1 hCode
  have w : SystemState.RunQueueWindowStage (.block c) st st2 :=
    SystemState.RunQueueWindowStage.of_invExt fun hInv => by
      have hNo := (SystemState.getNotification?_eq_some_iff st notificationId ntfn).mp hN
      have hTo := lookupTcb_some_objects st waiter tcb hT
      have hNe : waiter.toObjId ≠ notificationId := by
        intro hEq; rw [hEq, hNo] at hTo; cases hTo
      have hT1 : st1.objects[waiter.toObjId]? = some (.tcb tcb) := by
        rw [storeObject_objects_ne _ _ _ _ _ hNe hInv hS1, hTo]
      unfold storeTcbIpcStateAndMessage_fromTcb at hS2
      split at hS2
      · cases hS2
      · rename_i hS; cases hS2
        exact (hNs.window _).trans
          (SystemState.RunQueueWindowStage.storeObject_block hS
            ((SystemState.getTcb?_eq_some_iff st1 waiter tcb).mpr hT1) (fun _ => rfl) rfl hC1 hNI)
  have r2 : readyKeptStage (· = waiter) st st2 := by
    refine (readyKeptStage.of_stage hNs).trans hNs.1 ?_
    unfold storeTcbIpcStateAndMessage_fromTcb at hS2
    split at hS2
    · cases hS2
    · rename_i hS; cases hS2; exact storeObject_tcb_readyKeptStage hS
  have hL3 := linkNtfnWaiter_runQueueStage hL
  exact r2.trans w.1 ((readyKeptStage.of_stage hL3).trans hL3.1
    (.of_dispatch (SystemState.RunQueueDispatchStage.descheduleCurrent st3 c waiter hC3)))

theorem notificationWaitOnCore_readyKeptStage (notificationId : SeLe4n.ObjId)
    (waiter : SeLe4n.ThreadId) (c : CoreId) (st : SystemState)
    (hCur : st.scheduler.currentOnCore c = some waiter) (hNI : isIdleThreadId waiter = false) :
    readyKeptStage (· = waiter) st (notificationWaitOnCore notificationId waiter c st).1 := by
  unfold notificationWaitOnCore
  repeat' (first | split | dsimp only)
  all_goals first
    | exact .refl _
    | exact .of_stage ((storeObject_notificationOver_runQueueStage (by assumption)
         (by assumption)).trans (storeTcbIpcState_runQueueStage (by assumption) rfl))
    | exact notificationWait_block_readyKeptStage (by assumption) (by assumption)
         (by assumption) (by first | rfl | simp_all) (by assumption) (by assumption) hCur hNI

/-- The fault reply's outcome blocks no thread: a restart frame, or the abandon's
deschedule and `.Inactive` mark. -/
theorem faultReplyApplyOnCore_readyKeptStage {S : SeLe4n.ThreadId → Prop} (st : SystemState)
    (faulted : SeLe4n.ThreadId) (outcome : Architecture.FaultReplyOutcome) :
    readyKeptStage S st (faultReplyApplyOnCore st faulted outcome) := by
  unfold faultReplyApplyOnCore
  split
  · exact .of_stage (SystemState.RunQueueStage.updateTcb
      (f := fun tcb => ((tcb.withRestartFrame _).setPendingFault none)) _ _ (fun _ _ => rfl))
  · unfold faultAbandonOnCore faultAbandonCore
    exact removeRunnableThenWrite_readyKeptStage _ _ _ _ fun _ h => h

/-- The reply leg's answer to its caller links the run queues for any start:
the ordinary staging and the restart are stages, the abandon a deschedule then
an off-queue write. -/
theorem replyRecvAnswerCaller_runQueueLinkStage (answer : Option Architecture.FaultReplyOutcome)
    (st : SystemState) (prevCaller : SeLe4n.ThreadId) (capInfo : Nat) :
    SystemState.RunQueueLinkStage st (replyRecvAnswerCaller answer st prevCaller capInfo) := by
  cases answer with
  | none => exact (stageDeliveredMessage_runQueueStage _ _ _).1
  | some o =>
    show SystemState.RunQueueLinkStage st (faultReplyApplyOnCore st prevCaller o)
    unfold faultReplyApplyOnCore
    split
    · exact (SystemState.RunQueueStage.updateTcb
        (f := fun tcb => ((tcb.withRestartFrame _).setPendingFault none)) _ _ (fun _ _ => rfl)).1
    · unfold faultAbandonOnCore faultAbandonCore
      exact (SystemState.RunQueueStage.runDescheduleOnCore _ _ _).1.trans
        (SystemState.RunQueueLinkStage.updateTcb _ _ (fun _ _ => rfl))

/-- The reply leg's answer blocks no thread. -/
theorem replyRecvAnswerCaller_readyKeptStage {S : SeLe4n.ThreadId → Prop}
    (answer : Option Architecture.FaultReplyOutcome) (st : SystemState)
    (prevCaller : SeLe4n.ThreadId) (capInfo : Nat) :
    readyKeptStage S st (replyRecvAnswerCaller answer st prevCaller capInfo) := by
  cases answer with
  | none => exact .of_stage (stageDeliveredMessage_runQueueStage _ _ _)
  | some o => exact faultReplyApplyOnCore_readyKeptStage st prevCaller o

theorem faultReplyOnCore_readyKeptStage {S : SeLe4n.ThreadId → Prop}
    (replier faulted : SeLe4n.ThreadId) (mi : MessageInfo)
    (regs : Array SeLe4n.RegValue) (c : CoreId) (st : SystemState)
    (hD : st.currentDequeuedUnique) (keep : Bool := false) :
    readyKeptStage S st (faultReplyOnCore replier faulted mi regs c st keep).1 := by
  have hE := endpointReplyCrossCoreDispatch_runQueueStage replier faulted IpcMessage.empty c st
    (blockedCurrentNowhere_of_currentDequeuedUnique hD) keep
  unfold faultReplyOnCore
  split
  · exact .refl _
  split
  · exact .refl _
  dsimp only
  split
  · exact .refl _
  · rename_i stR sgi hR
    rw [hR] at hE
    exact (readyKeptStage.of_stage hE).trans hE.1 (faultReplyApplyOnCore_readyKeptStage _ _ _)

theorem replyTransferOnCoreChecked_readyKeptStage {S : SeLe4n.ThreadId → Prop}
    {ctx : LabelingContext} {replier callerTid : SeLe4n.ThreadId} {mi : MessageInfo}
    {regs : Array SeLe4n.RegValue} {msg : IpcMessage} {grant : Bool} {c : CoreId}
    {st st' : SystemState} (hD : st.currentDequeuedUnique) {keep : Bool}
    (h : replyTransferOnCoreChecked ctx replier callerTid mi regs msg grant c st keep = .ok ((), st')) :
    readyKeptStage S st st' := by
  unfold replyTransferOnCoreChecked at h
  split at h
  · have hF := faultReplyOnCore_readyKeptStage (S := S) replier callerTid mi regs c st hD keep
    revert h hF
    generalize faultReplyOnCore replier callerTid mi regs c st keep = r
    obtain ⟨s, res⟩ := r
    cases res with
    | error _ => intro h _; cases h
    | ok _ => intro h hF; cases h; exact hF
  · have hE := endpointReplyCrossCoreDispatchChecked_runQueueStage ctx replier callerTid msg c st
      (blockedCurrentNowhere_of_currentDequeuedUnique hD) keep
    revert h hE
    generalize endpointReplyCrossCoreDispatchChecked ctx replier callerTid msg c st keep = r
    obtain ⟨s, res⟩ := r
    cases res with
    | error _ => intro h _; cases h
    | ok _ =>
      intro h hE
      simp only [] at h
      cases hX : replyTransferCaps st replier callerTid grant s with
      | error _ => rw [hX] at h; cases h
      | ok p =>
        obtain ⟨summary, sX⟩ := p
        rw [hX] at h
        cases h
        exact .of_stage ((hE.trans (receiveTransferCaps_runQueueStage hX)).trans
          (stageDeliveredMessage_runQueueStage _ _ _))

/-- **The reply step blocks no thread** (WS-SX SX32, the state a refused
receive reports, WS-SX SX33): the reply leg, the pop and the transfer are
stages, and the caller's answer blocks no thread. -/
theorem replyRecvReplyStep_readyKeptStage {S : SeLe4n.ThreadId → Prop}
    {answer : Option Architecture.FaultReplyOutcome}
    {tid : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId}
    {msg : IpcMessage} {grant : Bool} {c : CoreId} {st st1 : SystemState}
    {sgi : Option (CoreId × Concurrency.SgiKind)}
    {r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)} {st1q : SystemState}
    (hD : st.currentDequeuedUnique)
    (hR : endpointReplyOnCore tid prevCaller msg c st = (st1, .ok sgi))
    (hPop : replyRecvPopDonation rid prevCaller st1 = .ok (r, st1q)) :
    readyKeptStage S st (replyRecvReplyStepState answer st tid grant rid prevCaller st1) := by
  have hE := endpointReplyOnCore_runQueueStage tid prevCaller msg c st
    (blockedCurrentNowhere_of_currentDequeuedUnique hD)
  rw [hR] at hE
  obtain ⟨⟨xs, st1p⟩, hX⟩ := replyRecvReplyTransfer_ok answer st tid prevCaller grant st1q
  rw [replyRecvReplyStepState_eq_of_ok hPop hX]
  rw [replyRecvReplyTransfer_eq_receiveTransferCaps] at hX
  have P := hE.trans ((replyRecvPopDonation_runQueueStage hPop).trans
    (receiveTransferCaps_runQueueStage hX))
  exact (readyKeptStage.of_stage P).trans P.1 (replyRecvAnswerCaller_readyKeptStage answer _ prevCaller _)

/-- `ReplyRecv` blocks only its caller: the reply, the donation pop and the reply
leg's capability transfer are stages, and the receive half blocks the caller. -/
theorem endpointReplyRecvOnCore_readyKeptStage {answer : Option Architecture.FaultReplyOutcome}
    {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {msg : IpcMessage} {grant : Bool}
    {c : CoreId}
    {st st' : SystemState} {s : CapTransferSummary}
    (hInv : st.objects.invExt) (hRf : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hQ : queueHeadBlockedConsistent st)
    (hCur : st.scheduler.currentOnCore c = some tid) (hNI : isIdleThreadId tid = false)
    (h : endpointReplyRecvAnsweringOnCore answer epId tid rid prevCaller msg grant c st =
      .ok (s, st')) :
    readyKeptStage (· = tid) st st' := by
  have hPrev : ∀ sgi?, (endpointReplyOnCore tid prevCaller msg c st).2 = .ok sgi? →
      (endpointReplyOnCore tid prevCaller msg c st).1.readyOrAbsent prevCaller ∧
      prevCaller ≠ tid ∧ isIdleThreadId prevCaller = false := by
    intro sgi hOk
    obtain ⟨-, tcb', ep, ex, -, hL, hS, -⟩ := endpointReplyOnCore_ok_decompose _ _ _ _ _ hOk
    have hT := getTcb?_of_lookupTcb _ _ _ hL
    refine ⟨fun x hx => endpointReplyOnCore_ok_target_ready _ _ _ _ _ hInv hOk hx, ?_,
      notIdle_of_blocked hD hT (by rw [hS]; exact fun h => by cases h)⟩
    rintro rfl
    obtain ⟨tcb, hT0, hRun, -⟩ := hD.runnable hCur
    rw [hT] at hT0
    cases hT0
    rw [hS] at hRun
    cases hRun
  have hE := endpointReplyOnCore_runQueueStage tid prevCaller msg c st
    (blockedCurrentNowhere_of_currentDequeuedUnique hD)
  have hC1 : (endpointReplyOnCore tid prevCaller msg c st).1.scheduler.currentOnCore c = some tid :=
    (endpointReplyOnCore_currentOnCore tid prevCaller msg c st c).trans hCur
  have hInv1 := endpointReplyOnCore_preserves_objects_invExt tid prevCaller msg c st hInv
  have hEB := endpointReplyOnCore_endpoint_backward tid prevCaller msg c st hInv
  have hCB := endpointReplyOnCore_currentOnCore tid prevCaller msg c st
  have hQ1 : ∀ sgi?, (endpointReplyOnCore tid prevCaller msg c st).2 = .ok sgi? →
      queueHeadBlockedConsistent (endpointReplyOnCore tid prevCaller msg c st).1 := fun _ hOk =>
    endpointReplyOnCore_preserves_queueHeadBlockedConsistent tid prevCaller msg c st hInv hQ hOk
  unfold endpointReplyRecvAnsweringOnCore at h
  dsimp only at h
  generalize endpointReplyOnCore tid prevCaller msg c st = p at hE h hC1 hInv1 hEB hCB hQ1 hPrev
  obtain ⟨st1, r⟩ := p
  dsimp only at hE hC1 hInv1 hEB hCB hQ1 hPrev
  cases r with
  | error => cases h
  | ok sgi =>
  dsimp only at h
  obtain ⟨hRdy1, hNe, hNIp⟩ := hPrev _ rfl
  have hH1 := (endpointHeadsWakeable_of hD hQ).of_frame hEB hCB (hQ1 _ rfl)
  split at h
  · cases h
  rename_i ret st1q hPop
  -- The reply leg's capability transfer, between the pop and the receive leg.
  obtain ⟨⟨xs, st1p⟩, hX⟩ := replyRecvReplyTransfer_ok answer st tid prevCaller grant st1q
  rw [hX] at h
  dsimp only at h
  have hXU := hX
  rw [replyRecvReplyTransfer_eq_receiveTransferCaps] at hXU
  have hPopS := (replyRecvPopDonation_runQueueStage hPop).trans (receiveTransferCaps_runQueueStage hXU)
  obtain ⟨hQE, hQC, hQT⟩ := replyRecvPopDonation_frame hInv1 hPop
  obtain ⟨hXE, hXC, hXT⟩ := receiveTransferCaps_ipcFrame
    (replyRecvPopDonation_preserves_objects_invExt _ _ _ _ _ hInv1 hPop) hXU
  have hPE : ∀ (oid : SeLe4n.ObjId) (ep : Endpoint), st1p.objects[oid]? = some (.endpoint ep) →
      st1.objects[oid]? = some (.endpoint ep) := fun e ep h => hQE e ep (hXE e ep h)
  have hPC : ∀ c, st1p.scheduler.currentOnCore c = st1.scheduler.currentOnCore c :=
    fun c => (hXC c).trans (hQC c)
  have hPT : ∀ (y : SeLe4n.ThreadId) (tcb' : TCB), st1p.objects[y.toObjId]? = some (.tcb tcb') →
      ∃ tcb, st1.objects[y.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState :=
    fun y t h => by
      obtain ⟨u, hu, hU⟩ := hXT y t h
      obtain ⟨v, hv, hV⟩ := hQT y u hu
      exact ⟨v, hv, hV.trans hU⟩
  have hH2 := hH1.of_frame hPE hPC (queueHeadBlockedConsistent_of_endpoint_tcb_backward _ _ hPE hPT
      (hQ1 _ rfl))
  -- The replier is current, so active; the reply and the pop suspend no thread.
  have hA1 : st1.activeAt tid :=
    activeKeptStage.of_stage hE hInv hRf tid (hD.runnable hCur).activeAt
  have hAp : st1p.activeAt tid :=
    let ⟨hI1, hR1⟩ := hE.1.links hInv hRf
    activeKeptStage.of_stage hPopS hI1 hR1 tid hA1
  -- The caller is answered in the reply step (WS-SX SX32, seL4's
  -- `doReplyTransfer` before `handleRecv`): it was woken ready and is not the
  -- replier, so the answer keeps what the receive asks of its state.
  obtain ⟨hI1, hR1⟩ := hE.1.links hInv hRf
  obtain ⟨hIp, hRp⟩ := hPopS.1.links hI1 hR1
  have AS := replyRecvAnswerCaller_runQueueEntryStage answer st1p prevCaller xs.capInfo
    ((hPopS.2.2 hI1 hR1).readyOrAbsent hRdy1) hNIp
  have AK : readyKeptStage (· = tid) st1p (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo) :=
    replyRecvAnswerCaller_readyKeptStage answer _ prevCaller _
  obtain ⟨hHa, hCura, hActa⟩ := replyRecvAnswerCaller_receiveEntryFacts answer xs.capInfo hIp hH2
    ((hPC c).trans hC1) hAp hNe
  obtain ⟨hIa, hRa⟩ := AS.1.links hIp hRp
  generalize replyRecvAnswerCaller answer st1p prevCaller xs.capInfo = st1a at AS AK hHa hCura hActa hIa hRa h
  -- seL4-MCS `receiveIPC`'s `maybeReturnSchedContext`, before the receive leg.
  have RR := receiveReturnSchedContext_runQueueStage true st1a tid
  obtain ⟨hHR, hCurR, hActR⟩ := receiveReturnSchedContext_receiveEntryFacts true hIa hHa hCura hActa
  have hR := endpointReceiveDualWithCapsOnCore_runQueueEntryStage epId tid (some rid) c
    (receiveReturnSchedContext true st1a tid) hHR hCurR hNI hActR
  have rR := endpointReceiveDualWithCapsOnCore_readyKeptStage epId tid (some rid) c
    (receiveReturnSchedContext true st1a tid) hHR hCurR hNI hActR
  generalize endpointReceiveDualWithCapsOnCore epId tid (some rid) c
    (receiveReturnSchedContext true st1a tid) = q at hR rR h
  obtain ⟨st2, r2⟩ := q
  dsimp only at hR rR
  rcases r2 with _ | ⟨nt, sm, _⟩ <;> dsimp only at h
  · cases h
  split at h
  · cases h
  rename_i st3 hPost
  cases h
  have P := hE.trans hPopS
  -- The post-receive donor is blocked on its reply and every thread stays
  -- coherent, so it is not suspended.
  have hAll := ((P.entry.trans AS).trans RR.entry).trans hR
  obtain ⟨hI2, hR2⟩ := hAll.1.links hInv hRf
  have hD2 := hAll.2 hInv hRf hR2 hD
  have hPH := (replyRecvPostReceiveDonation_runQueueStage hI2 hR2 (hD2.coherent nt) hPost).trans
    (applyReceiveLegPipHandoff_runQueueStage st3 tid nt
      ((recordedReplyServer? st prevCaller).getD tid) c)
  exact (readyKeptStage.of_stage P).trans P.1 (AK.trans AS.1 ((readyKeptStage.of_stage RR).trans
    RR.1 (rR.trans hR.1 (readyKeptStage.of_stage hPH))))

/-- **A refused reply-receive blocks no thread but its caller** (WS-SX SX34): the
legs the transition ran before it stopped are the success path's prefix -- the
reply leg, the pop and the transfer are stages, the caller's answer blocks no
thread, the context return is a stage and the receive leg blocks only the
caller on either outcome -- and the nothing-received outcome is a stage. -/
theorem replyRecvTransferStoppedState_readyKeptStage {epId : SeLe4n.ObjId}
    {tid : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {label : Nat}
    {msg : IpcMessage} {grant : Bool} {c : CoreId} {st : SystemState}
    (hInv : st.objects.invExt) (hRf : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hQ : queueHeadBlockedConsistent st)
    (hCur : st.scheduler.currentOnCore c = some tid) (hNI : isIdleThreadId tid = false) :
    readyKeptStage (· = tid) st
      (replyRecvTransferStoppedState epId tid rid prevCaller label msg grant c st) := by
  rcases replyRecvTransferStoppedState_cases epId tid rid prevCaller label msg grant c st with
    hE | ⟨hA, e, hB⟩
  · rw [hE]; exact .refl _
  generalize replyRecvTransferStoppedState epId tid rid prevCaller label msg grant c st = s at hB ⊢
  revert hB
  generalize replyRecvCallerFaultAnswer? st prevCaller label msg = answer
  generalize replyRecvLegMessage answer msg = m
  generalize (if answer.isSome = true then none else replyCapRequest st tid grant) = req
  generalize receiverCapTarget? st prevCaller = target
  generalize (recordedReplyServer? st prevCaller).getD tid = rs
  intro hB
  rcases endpointReplyRecvAnsweringBodyR_stopped hInv hA hB with
    ⟨-, hS⟩ | ⟨sgi, ret?, popped, hR1, hPop1, hInvP, hTail⟩
  · rw [hS]; exact .refl _
  have hPrev : ∀ sgi?, (endpointReplyOnCore tid prevCaller m c st).2 = .ok sgi? →
      (endpointReplyOnCore tid prevCaller m c st).1.readyOrAbsent prevCaller ∧
      prevCaller ≠ tid ∧ isIdleThreadId prevCaller = false := by
    intro sgi hOk
    obtain ⟨-, tcb', ep, ex, -, hL, hS, -⟩ := endpointReplyOnCore_ok_decompose _ _ _ _ _ hOk
    have hT := getTcb?_of_lookupTcb _ _ _ hL
    refine ⟨fun x hx => endpointReplyOnCore_ok_target_ready _ _ _ _ _ hInv hOk hx, ?_,
      notIdle_of_blocked hD hT (by rw [hS]; exact fun h => by cases h)⟩
    rintro rfl
    obtain ⟨tcb, hT0, hRun, -⟩ := hD.runnable hCur
    rw [hT] at hT0
    cases hT0
    rw [hS] at hRun
    cases hRun
  have hE := endpointReplyOnCore_runQueueStage tid prevCaller m c st
    (blockedCurrentNowhere_of_currentDequeuedUnique hD)
  have hC1 : (endpointReplyOnCore tid prevCaller m c st).1.scheduler.currentOnCore c = some tid :=
    (endpointReplyOnCore_currentOnCore tid prevCaller m c st c).trans hCur
  have hInv1 := endpointReplyOnCore_preserves_objects_invExt tid prevCaller m c st hInv
  have hEB := endpointReplyOnCore_endpoint_backward tid prevCaller m c st hInv
  have hCB := endpointReplyOnCore_currentOnCore tid prevCaller m c st
  have hQ1 : ∀ sgi?, (endpointReplyOnCore tid prevCaller m c st).2 = .ok sgi? →
      queueHeadBlockedConsistent (endpointReplyOnCore tid prevCaller m c st).1 := fun _ hOk =>
    endpointReplyOnCore_preserves_queueHeadBlockedConsistent tid prevCaller m c st hInv hQ hOk
  generalize endpointReplyOnCore tid prevCaller m c st = p
    at hE hC1 hInv1 hEB hCB hQ1 hPrev hR1 hPop1 hTail
  obtain ⟨st1, r⟩ := p
  dsimp only at hE hC1 hInv1 hEB hCB hQ1 hPrev hR1 hPop1 hTail
  subst hR1
  obtain ⟨hRdy1, hNe, hNIp⟩ := hPrev _ rfl
  have hH1 := (endpointHeadsWakeable_of hD hQ).of_frame hEB hCB (hQ1 _ rfl)
  have hPop := hPop1
  have hX := receiveTransferCaps_eq_done req none target popped
  generalize receiveTransferCapsDone req none target popped = Dn at hX hTail
  obtain ⟨xs, st1p⟩ := Dn
  dsimp only at hTail
  have hPopS := (replyRecvPopDonation_runQueueStage hPop).trans (receiveTransferCaps_runQueueStage hX)
  have hIq : popped.objects.invExt :=
    let ⟨hI1, hR1⟩ := hE.1.links hInv hRf
    ((replyRecvPopDonation_runQueueStage hPop).1.links hI1 hR1).1
  have hPE : ∀ (oid : SeLe4n.ObjId) (ep : Endpoint), st1p.objects[oid]? = some (.endpoint ep) →
      st1.objects[oid]? = some (.endpoint ep) := by
    obtain ⟨hQE, -, -⟩ := replyRecvPopDonation_frame hInv1 hPop
    obtain ⟨hXE, -, -⟩ := receiveTransferCaps_ipcFrame hIq hX
    exact fun oid ep hE => hQE oid ep (hXE oid ep hE)
  have hPC : ∀ c, st1p.scheduler.currentOnCore c = st1.scheduler.currentOnCore c := by
    obtain ⟨-, hQC, -⟩ := replyRecvPopDonation_frame hInv1 hPop
    intro c
    rw [← hQC c, receiveTransferCaps_scheduler_eq hX]
  have hPT : ∀ (y : SeLe4n.ThreadId) (tcb' : TCB), st1p.objects[y.toObjId]? = some (.tcb tcb') →
      ∃ tcb, st1.objects[y.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState := by
    obtain ⟨-, -, hQT⟩ := replyRecvPopDonation_frame hInv1 hPop
    obtain ⟨-, -, hXT⟩ := receiveTransferCaps_ipcFrame hIq hX
    intro y tcb' hT
    obtain ⟨t1, h1, e1⟩ := hXT y tcb' hT
    obtain ⟨t0, h0, e0⟩ := hQT y t1 h1
    exact ⟨t0, h0, e0.trans e1⟩
  have hA1 : st1.activeAt tid :=
    activeKeptStage.of_stage hE hInv hRf tid (hD.runnable hCur).activeAt
  have hAp : st1p.activeAt tid :=
    let ⟨hI1, hR1⟩ := hE.1.links hInv hRf
    activeKeptStage.of_stage hPopS hI1 hR1 tid hA1
  have hHp := hH1.of_frame hPE hPC (queueHeadBlockedConsistent_of_endpoint_tcb_backward _ _ hPE hPT
      (hQ1 _ rfl))
  obtain ⟨hI1, hR1⟩ := hE.1.links hInv hRf
  obtain ⟨hIp, hRp⟩ := hPopS.1.links hI1 hR1
  have AS := replyRecvAnswerCaller_runQueueEntryStage answer st1p prevCaller xs.capInfo
    ((hPopS.2.2 hI1 hR1).readyOrAbsent hRdy1) hNIp
  have AK : readyKeptStage (· = tid) st1p (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo) :=
    replyRecvAnswerCaller_readyKeptStage answer _ prevCaller _
  obtain ⟨hHa, hCura, hActa⟩ := replyRecvAnswerCaller_receiveEntryFacts answer xs.capInfo hIp hHp
    ((hPC c).trans hC1) hAp hNe
  obtain ⟨hIa, hRa⟩ := AS.1.links hIp hRp
  generalize replyRecvAnswerCaller answer st1p prevCaller xs.capInfo = st1a
    at AS AK hHa hCura hActa hIa hRa hTail
  have RR := receiveReturnSchedContext_runQueueStage true st1a tid
  obtain ⟨hHR, hCurR, hActR⟩ := receiveReturnSchedContext_receiveEntryFacts true hIa hHa hCura hActa
  have hR := endpointReceiveDualWithCapsOnCore_runQueueEntryStage epId tid (some rid) c
    (receiveReturnSchedContext true st1a tid) hHR hCurR hNI hActR
  have rR := endpointReceiveDualWithCapsOnCore_readyKeptStage epId tid (some rid) c
    (receiveReturnSchedContext true st1a tid) hHR hCurR hNI hActR
  have P := hE.trans hPopS
  have K := (readyKeptStage.of_stage P).trans P.1 (AK.trans AS.1 ((readyKeptStage.of_stage RR).trans
    RR.1 rR))
  have hAll := (((hE.trans hPopS).entry.trans AS).trans RR.entry).trans hR
  generalize endpointReceiveDualWithCapsOnCore epId tid (some rid) c
    (receiveReturnSchedContext true st1a tid) = q at hAll K hTail
  rcases hTail with hS | ⟨st2, next, summary, sgi', hV, hS⟩
  · rw [hS]; exact K.trans hAll.1 (.of_stage (replyRecvNothingReceived_runQueueStage _ _ _ _))
  subst hV
  rcases hS with hS | ⟨sc, holder, -, hS⟩
  · rw [hS]; exact K.trans hAll.1 (.of_stage (replyRecvNothingReceived_runQueueStage _ _ _ _))
  rw [hS]
  exact K.trans hAll.1 (.of_stage ((replyRecvHolderDeschedule_runQueueStage tid holder st2).trans
    (replyRecvNothingReceived_runQueueStage _ _ _ _)))

/-- **The after-reply composite's stop blocks no thread but the receiver**
(WS-SX SX36.1): `replyRecvTransferStoppedState_readyKeptStage` for the composite
whose receive capability is read after the reply, with its one further stop --
the receive's endpoint refused on the answered state -- the nothing-received
outcome there. -/
theorem replyRecvTransferThenStoppedState_readyKeptStage
    {recvEp : SystemState → Except KernelError SeLe4n.ObjId}
    {tid : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {label : Nat}
    {msg : IpcMessage} {grant : Bool} {c : CoreId} {st : SystemState}
    (hInv : st.objects.invExt) (hRf : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hQ : queueHeadBlockedConsistent st)
    (hCur : st.scheduler.currentOnCore c = some tid) (hNI : isIdleThreadId tid = false) :
    readyKeptStage (· = tid) st
      (_root_.SeLe4n.Kernel.RefusalCarrying.stoppedState
        (replyRecvTransferThenR recvEp tid rid prevCaller label msg grant c) st) := by
  rcases replyRecvTransferThenR_stoppedState_cases recvEp tid rid prevCaller label msg grant c st
    with hE | ⟨hA, e, hB⟩
  · rw [hE]; exact .refl _
  generalize _root_.SeLe4n.Kernel.RefusalCarrying.stoppedState
    (replyRecvTransferThenR recvEp tid rid prevCaller label msg grant c) st = s at hB ⊢
  revert hB
  generalize replyRecvCallerFaultAnswer? st prevCaller label msg = answer
  generalize replyRecvLegMessage answer msg = m
  generalize (if answer.isSome = true then none else replyCapRequest st tid grant) = req
  generalize receiverCapTarget? st prevCaller = target
  generalize (recordedReplyServer? st prevCaller).getD tid = rs
  intro hB
  rcases endpointReplyRecvAnsweringBodyThenR_stopped hInv hA hB with
    ⟨-, hS⟩ | ⟨sgi, ret?, popped, hR1, hPop1, hInvP, hTail⟩
  · rw [hS]; exact .refl _
  have hPrev : ∀ sgi?, (endpointReplyOnCore tid prevCaller m c st).2 = .ok sgi? →
      (endpointReplyOnCore tid prevCaller m c st).1.readyOrAbsent prevCaller ∧
      prevCaller ≠ tid ∧ isIdleThreadId prevCaller = false := by
    intro sgi hOk
    obtain ⟨-, tcb', ep, ex, -, hL, hS, -⟩ := endpointReplyOnCore_ok_decompose _ _ _ _ _ hOk
    have hT := getTcb?_of_lookupTcb _ _ _ hL
    refine ⟨fun x hx => endpointReplyOnCore_ok_target_ready _ _ _ _ _ hInv hOk hx, ?_,
      notIdle_of_blocked hD hT (by rw [hS]; exact fun h => by cases h)⟩
    rintro rfl
    obtain ⟨tcb, hT0, hRun, -⟩ := hD.runnable hCur
    rw [hT] at hT0
    cases hT0
    rw [hS] at hRun
    cases hRun
  have hE := endpointReplyOnCore_runQueueStage tid prevCaller m c st
    (blockedCurrentNowhere_of_currentDequeuedUnique hD)
  have hC1 : (endpointReplyOnCore tid prevCaller m c st).1.scheduler.currentOnCore c = some tid :=
    (endpointReplyOnCore_currentOnCore tid prevCaller m c st c).trans hCur
  have hInv1 := endpointReplyOnCore_preserves_objects_invExt tid prevCaller m c st hInv
  have hEB := endpointReplyOnCore_endpoint_backward tid prevCaller m c st hInv
  have hCB := endpointReplyOnCore_currentOnCore tid prevCaller m c st
  have hQ1 : ∀ sgi?, (endpointReplyOnCore tid prevCaller m c st).2 = .ok sgi? →
      queueHeadBlockedConsistent (endpointReplyOnCore tid prevCaller m c st).1 := fun _ hOk =>
    endpointReplyOnCore_preserves_queueHeadBlockedConsistent tid prevCaller m c st hInv hQ hOk
  generalize endpointReplyOnCore tid prevCaller m c st = p
    at hE hC1 hInv1 hEB hCB hQ1 hPrev hR1 hPop1 hTail
  obtain ⟨st1, r⟩ := p
  dsimp only at hE hC1 hInv1 hEB hCB hQ1 hPrev hR1 hPop1 hTail
  subst hR1
  obtain ⟨hRdy1, hNe, hNIp⟩ := hPrev _ rfl
  have hH1 := (endpointHeadsWakeable_of hD hQ).of_frame hEB hCB (hQ1 _ rfl)
  have hPop := hPop1
  have hX := receiveTransferCaps_eq_done req none target popped
  generalize receiveTransferCapsDone req none target popped = Dn at hX hTail
  obtain ⟨xs, st1p⟩ := Dn
  dsimp only at hTail
  have hPopS := (replyRecvPopDonation_runQueueStage hPop).trans (receiveTransferCaps_runQueueStage hX)
  have hIq : popped.objects.invExt :=
    let ⟨hI1, hR1⟩ := hE.1.links hInv hRf
    ((replyRecvPopDonation_runQueueStage hPop).1.links hI1 hR1).1
  have hPE : ∀ (oid : SeLe4n.ObjId) (ep : Endpoint), st1p.objects[oid]? = some (.endpoint ep) →
      st1.objects[oid]? = some (.endpoint ep) := by
    obtain ⟨hQE, -, -⟩ := replyRecvPopDonation_frame hInv1 hPop
    obtain ⟨hXE, -, -⟩ := receiveTransferCaps_ipcFrame hIq hX
    exact fun oid ep hE => hQE oid ep (hXE oid ep hE)
  have hPC : ∀ c, st1p.scheduler.currentOnCore c = st1.scheduler.currentOnCore c := by
    obtain ⟨-, hQC, -⟩ := replyRecvPopDonation_frame hInv1 hPop
    intro c
    rw [← hQC c, receiveTransferCaps_scheduler_eq hX]
  have hPT : ∀ (y : SeLe4n.ThreadId) (tcb' : TCB), st1p.objects[y.toObjId]? = some (.tcb tcb') →
      ∃ tcb, st1.objects[y.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState := by
    obtain ⟨-, -, hQT⟩ := replyRecvPopDonation_frame hInv1 hPop
    obtain ⟨-, -, hXT⟩ := receiveTransferCaps_ipcFrame hIq hX
    intro y tcb' hT
    obtain ⟨t1, h1, e1⟩ := hXT y tcb' hT
    obtain ⟨t0, h0, e0⟩ := hQT y t1 h1
    exact ⟨t0, h0, e0.trans e1⟩
  have hA1 : st1.activeAt tid :=
    activeKeptStage.of_stage hE hInv hRf tid (hD.runnable hCur).activeAt
  have hAp : st1p.activeAt tid :=
    let ⟨hI1, hR1⟩ := hE.1.links hInv hRf
    activeKeptStage.of_stage hPopS hI1 hR1 tid hA1
  have hHp := hH1.of_frame hPE hPC (queueHeadBlockedConsistent_of_endpoint_tcb_backward _ _ hPE hPT
      (hQ1 _ rfl))
  obtain ⟨hI1, hR1⟩ := hE.1.links hInv hRf
  obtain ⟨hIp, hRp⟩ := hPopS.1.links hI1 hR1
  have AS := replyRecvAnswerCaller_runQueueEntryStage answer st1p prevCaller xs.capInfo
    ((hPopS.2.2 hI1 hR1).readyOrAbsent hRdy1) hNIp
  have AK : readyKeptStage (· = tid) st1p (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo) :=
    replyRecvAnswerCaller_readyKeptStage answer _ prevCaller _
  obtain ⟨hHa, hCura, hActa⟩ := replyRecvAnswerCaller_receiveEntryFacts answer xs.capInfo hIp hHp
    ((hPC c).trans hC1) hAp hNe
  obtain ⟨hIa, hRa⟩ := AS.1.links hIp hRp
  generalize replyRecvAnswerCaller answer st1p prevCaller xs.capInfo = st1a
    at AS AK hHa hCura hActa hIa hRa hTail
  rcases hTail with ⟨-, -, hS⟩ | ⟨epId, -, hTail⟩
  · -- the receive's endpoint, read on the answered state, refused
    rw [hS]
    have P0 := hE.trans hPopS
    have E0 := P0.entry.trans AS
    exact ((readyKeptStage.of_stage P0).trans P0.1 AK).trans E0.1
      (.of_stage (replyRecvNothingReceived_runQueueStage _ _ _ _))
  have RR := receiveReturnSchedContext_runQueueStage true st1a tid
  obtain ⟨hHR, hCurR, hActR⟩ := receiveReturnSchedContext_receiveEntryFacts true hIa hHa hCura hActa
  have hR := endpointReceiveDualWithCapsOnCore_runQueueEntryStage epId tid (some rid) c
    (receiveReturnSchedContext true st1a tid) hHR hCurR hNI hActR
  have rR := endpointReceiveDualWithCapsOnCore_readyKeptStage epId tid (some rid) c
    (receiveReturnSchedContext true st1a tid) hHR hCurR hNI hActR
  have P := hE.trans hPopS
  have K := (readyKeptStage.of_stage P).trans P.1 (AK.trans AS.1 ((readyKeptStage.of_stage RR).trans
    RR.1 rR))
  have hAll := (((hE.trans hPopS).entry.trans AS).trans RR.entry).trans hR
  generalize endpointReceiveDualWithCapsOnCore epId tid (some rid) c
    (receiveReturnSchedContext true st1a tid) = q at hAll K hTail
  rcases hTail with hS | ⟨st2, next, summary, sgi', hV, hS⟩
  · rw [hS]; exact K.trans hAll.1 (.of_stage (replyRecvNothingReceived_runQueueStage _ _ _ _))
  subst hV
  rcases hS with hS | ⟨sc, holder, -, hS⟩
  · rw [hS]; exact K.trans hAll.1 (.of_stage (replyRecvNothingReceived_runQueueStage _ _ _ _))
  rw [hS]
  exact K.trans hAll.1 (.of_stage ((replyRecvHolderDeschedule_runQueueStage tid holder st2).trans
    (replyRecvNothingReceived_runQueueStage _ _ _ _)))

/-! ### The scheduling arms -/

theorem handleRescheduleSgiOnCore_readyKeptStage {S : SeLe4n.ThreadId → Prop} {st st' : SystemState}
    {c : CoreId} (h : handleRescheduleSgiOnCore st c = .ok st') : readyKeptStage S st st' :=
  fun hI hR => .of_stateMono (handleRescheduleSgiOnCore_stateMono h hI hR)

theorem suspendRescheduleOnCore_readyKeptStage {S : SeLe4n.ThreadId → Prop} {st st' : SystemState}
    {runningCore executingCore : CoreId} {wasCurrent localDeboosted : Bool}
    {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (h : suspendRescheduleOnCore st runningCore executingCore wasCurrent localDeboosted =
      .ok (st', sgi?)) : readyKeptStage S st st' := by
  unfold suspendRescheduleOnCore at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (rename_i hH; rw [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1];
        exact handleRescheduleSgiOnCore_readyKeptStage hH)
    | (rw [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact .refl _)

theorem priorityRescheduleOnCore_readyKeptStage {S : SeLe4n.ThreadId → Prop} {st st' : SystemState}
    {running? : Option CoreId} {ec : CoreId} {sp : Bool}
    {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (h : SchedContext.PriorityManagement.priorityRescheduleOnCore st running? ec sp =
      .ok (st', sgi?)) : readyKeptStage S st st' := by
  rcases SchedContext.PriorityManagement.priorityRescheduleOnCore_state_cases _ _ _ _ _ _ h
    with hEq | hH
  · exact .of_eq hEq
  · exact handleRescheduleSgiOnCore_readyKeptStage hH

theorem applyPriorityChangeOnCore_readyKeptStage {S : SeLe4n.ThreadId → Prop}
    {st st' : SystemState} {tid : SeLe4n.ThreadId} {tcb : TCB} {p : SeLe4n.Priority} {ec : CoreId}
    {b : Bool} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (h : SchedContext.PriorityManagement.applyPriorityChangeOnCore st tid tcb p ec b =
      .ok (st', sgi?)) : readyKeptStage S st st' := by
  unfold SchedContext.PriorityManagement.applyPriorityChangeOnCore at h
  have A := (((SchedContext.PriorityManagement.updatePrioritySource_runQueueStage st tid tcb p).trans
    (SchedContext.PriorityManagement.migrateRunQueueBucketOnCore_runQueueStage _ tid p
      (determineTargetCore st tid))).trans
    ((markKeyChangeFor_runQueueStage _ tid (effectiveSchedParams st tcb)).trans
      (PriorityInheritance.repropagateFromWaiter_runQueueStage _ tid ec
        st.objects.size)))
  exact (readyKeptStage.of_stage A).trans A.1 (priorityRescheduleOnCore_readyKeptStage h)

theorem setPriorityOnCore_readyKeptStage {S : SeLe4n.ThreadId → Prop} {st st' : SystemState}
    {vCallerTid vTargetTid : SeLe4n.ValidThreadId} {p : SeLe4n.Priority} {ec : CoreId}
    {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (h : SchedContext.PriorityManagement.setPriorityOnCore st vCallerTid vTargetTid p ec =
      .ok (st', sgi?)) : readyKeptStage S st st' := by
  unfold SchedContext.PriorityManagement.setPriorityOnCore at h
  split at h
  · split at h
    · cases h
    · split at h
      · exact applyPriorityChangeOnCore_readyKeptStage h
      · cases h
  · cases h

theorem setMCPriorityOnCore_readyKeptStage {S : SeLe4n.ThreadId → Prop} {st st' : SystemState}
    {vCallerTid vTargetTid : SeLe4n.ValidThreadId} {p : SeLe4n.Priority} {ec : CoreId}
    {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (h : SchedContext.PriorityManagement.setMCPriorityOnCore st vCallerTid vTargetTid p ec =
      .ok (st', sgi?)) : readyKeptStage S st st' := by
  unfold SchedContext.PriorityManagement.setMCPriorityOnCore at h
  split at h
  · split at h
    · cases h
    · split at h
      · rename_i targetTcb hTarget _
        dsimp only at h
        have hS := SystemState.RunQueueStage.rewriteObject_tcb
          (t' := { targetTcb with maxControlledPriority := p })
          hTarget (fun _ => by rfl) (SystemState.rewriteAdmissible_tcb hTarget _)
        split at h
        · exact (readyKeptStage.of_stage hS).trans hS.1 (applyPriorityChangeOnCore_readyKeptStage h)
        · rw [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact .of_stage hS
      · cases h
  · cases h

/-- The affinity change keeps every thread's IPC state: it rewrites the moved
thread's affinity and run links, and no other thread's TCB but its links. -/
theorem setThreadCpuAffinityWithMigration_readyKeptStage {S : SeLe4n.ThreadId → Prop}
    {st st' : SystemState} {tid : SeLe4n.ThreadId} {affinity : Option CoreId}
    {ec : CoreId} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (h : setThreadCpuAffinityWithMigration st tid affinity ec = .ok (st', sgi?)) :
    readyKeptStage S st st' := fun hInv _ u _ hr x' hx' => by
  obtain ⟨tcb, hT, -, -, -, hNe, hTv, -, -, -⟩ := setThreadCpuAffinityWithMigration_placement hInv h
  have hTv' : (st'.getTcb? tid).map TCB.withoutRunLinks =
      (some { tcb with cpuAffinity := affinity }).map TCB.withoutRunLinks := hTv
  have hPair : (st'.getTcb? u).map TCB.ipcState = (st.getTcb? u).map TCB.ipcState := by
    by_cases hu : u = tid
    · rw [hu, TCB.map_proj_eq_of_map_withoutRunLinks_eq TCB.ipcState hTv', hT]; rfl
    · exact TCB.map_proj_eq_of_map_withoutRunLinks_eq _ (hNe u hu)
  rw [hx'] at hPair
  cases hx : st.getTcb? u with
  | none => rw [hx] at hPair; cases hPair
  | some x =>
    rw [hx] at hPair
    simp only [Option.map_some, Option.some.injEq] at hPair
    rw [hPair]; exact hr x hx

theorem schedControlConfigure_readyKeptStage {S : SeLe4n.ThreadId → Prop} {core : CoreId}
    {vScId : SeLe4n.ValidObjId} {budget period : Nat} {extraRefills badge flags : UInt64}
    {st st' : SystemState}
    (h : SchedContextOps.schedControlConfigure core vScId budget period extraRefills badge flags st =
      .ok ((), st')) : readyKeptStage S st st' := by
  rcases SchedContextOps.schedControlConfigure_ok_cases h with h | ⟨_, _, _, _, -, -, -, hM, h⟩
  · exact .of_stage (schedContextConfigure_runQueueStage h)
  · exact (setThreadCpuAffinityWithMigration_readyKeptStage hM).trans
      (setThreadCpuAffinityWithMigration_runQueueEntryStage hM).1
      (.of_stage (schedContextConfigure_runQueueStage h))

theorem schedContextConsumedOnCore_readyKeptStage {S : SeLe4n.ThreadId → Prop}
    {s : SeLe4n.SchedContextId} {c : CoreId} {st st' : SystemState}
    (h : schedContextConsumedOnCore s c st = .ok st') : readyKeptStage S st st' := by
  obtain ⟨caller, -, rfl⟩ := schedContextConsumedOnCore_ok h
  exact .of_stage (SystemState.setConsumed_runQueueStage st s caller)

/-- WS-ZA ZA6.29: two readiness frames compose over a step that keeps the link
invariants. -/
theorem readyKeptStage.trans_links {S : SeLe4n.ThreadId → Prop} {a b c : SystemState}
    (L : a.objects.invExt → a.runQueueRefined → b.objects.invExt ∧ b.runQueueRefined)
    (h1 : readyKeptStage S a b) (h2 : readyKeptStage S b c) : readyKeptStage S a c :=
  fun hI hR => let ⟨hI', hR'⟩ := L hI hR; (h1 hI hR).trans (h2 hI' hR')

/-- WS-ZA ZA6.29: **the yieldTo blocks no thread**: the completion, the resume's
re-placement, the consumed time, the requeue and the link's writes keep every
thread's state fields, and the link's scheduling point keeps them too. -/
theorem schedContextYieldToOnCore_readyKeptStage {S : SeLe4n.ThreadId → Prop}
    {s : SeLe4n.SchedContextId} {c : CoreId} {st st' : SystemState}
    (h : SchedContextOps.schedContextYieldToOnCore s c st = .ok st') : readyKeptStage S st st' := by
  obtain ⟨caller, -, t, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ :=
    SchedContextOps.schedContextYieldToOnCore_ok h
  have h1 := SystemState.completeYieldFrom_runQueueStage st s
  have h2 := SchedContextOps.releasePlace_runQueueFrameStage' (completeYieldFrom st s)
    (determineTargetCore (completeYieldFrom st s) t) s
  have hK : readyKeptStage S st ((completeYieldFrom st s).releasePlace
      (determineTargetCore (completeYieldFrom st s) t) s) :=
    (readyKeptStage.of_stage h1).trans h1.1 (fun hI hR => .of_stateMono (h2.2.2 hI hR))
  have hL : st.objects.invExt → st.runQueueRefined →
      ((completeYieldFrom st s).releasePlace
        (determineTargetCore (completeYieldFrom st s) t) s).objects.invExt ∧
      ((completeYieldFrom st s).releasePlace
        (determineTargetCore (completeYieldFrom st s) t) s).runQueueRefined := fun hI hR =>
    let ⟨a, b⟩ := h1.1.links hI hR; h2.1.links a b
  refine readyKeptStage.trans_links hL hK ?_
  unfold SchedContextOps.yieldToBound
  dsimp only
  generalize (completeYieldFrom st s).releasePlace (determineTargetCore (completeYieldFrom st s) t) s
    = st2
  have hSet : ∀ X : SystemState, readyKeptStage S X (setConsumed X s caller true) := fun X =>
    .of_stage (SystemState.setConsumed_runQueueStage X s caller)
  have hLink : ∀ pC pT,
      readyKeptStage S st2 (SchedContextOps.yieldToLink st2 c s caller t pC pT) := fun pC pT =>
    readyKeptStage.trans_links (fun hI hR => (yieldToLinkPrefix_links st2 c s caller t pC pT hI hR).1)
      (fun hI hR => .of_stateMono (yieldToLinkPrefix_links st2 c s caller t pC pT hI hR).2)
      (handleRescheduleSgiOnCore_readyKeptStage (SchedContextOps.yieldToLink_sgi st2 c s caller t pC pT))
  have hReq : ∀ home pT,
      readyKeptStage S st2 (setConsumed (SchedContextOps.yieldToRequeue st2 home t pT) s caller true) :=
    fun home pT => readyKeptStage.trans_links (yieldToRequeue_links st2 home t pT)
      (fun _ _ => .of_stateMono (yieldToRequeue_stateMono st2 home t pT)) (hSet _)
  split
  · exact hSet _
  · split
    · exact hSet _
    · split
      · exact hSet _
      · split
        · split
          · exact hReq _ _
          · exact hLink _ _
        · exact hSet _

/-- The yield blocks no thread: its charge is a preemption window, closed by the
reschedule. -/
theorem yieldOnCore_readyKeptStage {S : SeLe4n.ThreadId → Prop} {st st' : SystemState}
    {c : CoreId} (h : yieldOnCore st c = .ok st') (hH : st.currentContextPlaceableOnCore c) :
    readyKeptStage S st st' := by
  unfold yieldOnCore at h
  split at h
  · cases h
  · rename_i tid hCur
    split at h
    · cases h
    · rename_i hC
      exact fun hI hR => .of_stateMono (windowDispatch_stateMono
        (yieldChargeOnCore_runQueueWindowStage hC hCur hH)
        (scheduleEffectiveOnCore_runQueueDispatchStage h) hI hR)

theorem resumeThreadOnCore_readyKeptStage {S : SeLe4n.ThreadId → Prop} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {executingCore : CoreId}
    {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (h : resumeThreadOnCore st vtid executingCore = .ok (st', sgi?)) :
    readyKeptStage S st st' := by
  unfold resumeThreadOnCore at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · have hFB := (((resumeReadyMidState_runQueueFrameStage st vtid.val).trans
        ((markKeyChangeFrom_runQueueStage st (resumeReadyMidState st vtid.val)
          vtid.val).toFrame _)).mono (P' := fun _ => True)
          fun _ _ => trivial).trans
        (resumeContext_runQueueFrameStage _ vtid.val (determineTargetCore st vtid.val))
      have r : readyKeptStage S st (enqueueRunnableOnCore
          (resumeContext (markKeyChangeFrom st (resumeReadyMidState st vtid.val) vtid.val)
            vtid.val (determineTargetCore st vtid.val))
          (determineTargetCore st vtid.val) vtid.val) :=
        (readyKeptStage.of_frame hFB).transFrame hFB
          fun hI _ => .of_stateMono (enqueueRunnableOnCore_stateMono _ _ _ hI)
      split at h
      · split at h
        · split at h
          · rename_i hH
            rw [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
            exact readyKeptStage.trans_links (fun hI hR => (hFB.1.links hI hR).elim
              (enqueueRunnableOnCore_runQueueLinkStage _ _ _).links) r
              (handleRescheduleSgiOnCore_readyKeptStage hH)
          · cases h
        · rw [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact r
      · rw [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact .of_frame hFB
  · cases h

/-- **The suspend blocks no thread**: seL4-MCS's `cancelIPC` makes its victim
ready, the chain revert is a stage, the removal's two off-queue writes keep the
IPC state, and `tcbReleaseRemove` writes release links alone. -/
theorem suspendThreadOnCore_readyKeptStage {S : SeLe4n.ThreadId → Prop} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {executingCore : CoreId}
    {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hStep : suspendThreadOnCore st vtid executingCore = .ok (st', sgi?)) :
    readyKeptStage S st st' := by
  simp only [suspendThreadOnCore] at hStep
  split at hStep
  case h_2 => exact absurd hStep (by simp)
  case h_1 tcb hT =>
    have hS1 := cancelIpcKeepingContexts_runQueueStage st vtid.val tcb
    split at hStep
    case isTrue => cases hStep; exact readyKeptStage.refl st
    case isFalse hA =>
      have hS12 : SystemState.RunQueueStage (cancelIpcKeepingContexts st vtid.val tcb)
          (match PriorityInheritance.blockingServer st vtid.val with
           | some serverId => (PriorityInheritance.propagatePipChainCrossCore
               (cancelIpcKeepingContexts st vtid.val tcb) serverId executingCore).1
           | none => cancelIpcKeepingContexts st vtid.val tcb) := by
        cases PriorityInheritance.blockingServer st vtid.val with
        | none => exact SystemState.RunQueueStage.refl _
        | some serverId => exact PriorityInheritance.propagatePipChainCrossCore_runQueueStage _ _ _ _
      have hS3 := hS1.trans hS12
      have hD3 := descheduleAt_runQueueStage
        (match PriorityInheritance.blockingServer st vtid.val with
         | some serverId => (PriorityInheritance.propagatePipChainCrossCore
             (cancelIpcKeepingContexts st vtid.val tcb) serverId executingCore).1
         | none => cancelIpcKeepingContexts st vtid.val tcb) vtid.val (placedCoreOf? st vtid.val)
      have L := (hS3.1.trans hD3.1).trans
        ((SystemState.RunQueueLinkStage.updateTcb _ vtid.val
          (f := fun tcb => { tcb with
            pendingMessage := none
            timeoutBudget := none
            queuePrevCode := 0
            queueNextCode := 0
            queuePPrevCode := 0 })
          (fun _ _ => rfl)).trans
          (SystemState.RunQueueLinkStage.updateTcb _ vtid.val
            (f := fun t => { t with threadState := .Inactive }) (fun _ _ => rfl)))
      have r := (readyKeptStage.of_stage (S := S) hS3).trans hS3.1
        ((readyKeptStage.of_stage hD3).trans hD3.1 fun hI _ =>
          (readyKeptExcept_updateTcb _ vtid.val (fun tcb => { tcb with
                pendingMessage := none
                timeoutBudget := none
                queuePrevCode := 0
                queueNextCode := 0
                queuePPrevCode := 0 }) hI fun _ h => h).trans
            (readyKeptExcept_updateTcb _ vtid.val (fun t => { t with threadState := .Inactive })
              (SystemState.updateTcb_preserves_objects_invExt _ _ _ hI) fun _ h => h))
      have hRR := releaseRemoveThread_runQueueFrameStage
        (((descheduleAt (match PriorityInheritance.blockingServer st vtid.val with
           | some serverId => (PriorityInheritance.propagatePipChainCrossCore
               (cancelIpcKeepingContexts st vtid.val tcb) serverId executingCore).1
           | none => cancelIpcKeepingContexts st vtid.val tcb) vtid.val
            (placedCoreOf? st vtid.val)).updateTcb vtid.val fun tcb => { tcb with
              pendingMessage := none
              timeoutBudget := none
              queuePrevCode := 0
              queueNextCode := 0
              queuePPrevCode := 0 }).updateTcb vtid.val
          fun t => { t with threadState := .Inactive }) vtid.val
      have hY := SystemState.cancelYieldTo_runQueueStage (releaseRemoveThread
        (((descheduleAt (match PriorityInheritance.blockingServer st vtid.val with
           | some serverId => (PriorityInheritance.propagatePipChainCrossCore
               (cancelIpcKeepingContexts st vtid.val tcb) serverId executingCore).1
           | none => cancelIpcKeepingContexts st vtid.val tcb) vtid.val
            (placedCoreOf? st vtid.val)).updateTcb vtid.val fun tcb => { tcb with
              pendingMessage := none
              timeoutBudget := none
              queuePrevCode := 0
              queueNextCode := 0
              queuePPrevCode := 0 }).updateTcb vtid.val
          fun t => { t with threadState := .Inactive }) vtid.val) vtid.val
      unfold clearPendingStateValid clearPendingState at hStep
      exact r.trans L ((readyKeptStage.of_frame hRR).transFrame hRR
        ((readyKeptStage.of_stage hY).trans hY.1 (suspendRescheduleOnCore_readyKeptStage hStep)))

/-! ### The finalising deletes -/

/-- A kernel entry from `st` that keeps readiness off `S`, extended by a stage. -/
theorem readyEntry_stage {S : SeLe4n.ThreadId → Prop} {st s s' : SystemState}
    (h : SystemState.RunQueueEntryStage st s ∧ readyKeptStage S st s)
    (X : SystemState.RunQueueStage s s') :
    SystemState.RunQueueEntryStage st s' ∧ readyKeptStage S st s' :=
  ⟨h.1.trans X.entry, h.2.trans h.1.1 (.of_stage X)⟩

/-- **An endpoint waiter's cancel blocks no thread**: the restart and wake of a
waiter with no fault, a stage, or the faulted waiter's head pop, a stage, then
its `.ready` and `Inactive` write, which keeps every ready thread ready. -/
theorem storeEndpointWaiterCancelled_readyEntry {S : SeLe4n.ThreadId → Prop}
    {st s : SystemState} {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool} {ep : Endpoint}
    {t : SeLe4n.ThreadId} {tcb : TCB}
    (h : SystemState.RunQueueEntryStage st s ∧ readyKeptStage S st s)
    (hE : s.getEndpoint? endpointId = some ep)
    (hH : (endpointWaitQueue ep isReceiveQ).head = some t) (hT : s.getTcb? t = some tcb)
    (hC : endpointWaiterCancellable s endpointId t tcb = true) (faulted : Bool) :
    SystemState.RunQueueEntryStage st
        (storeEndpointWaiterCancelled s endpointId isReceiveQ t tcb.queueNext faulted) ∧
      readyKeptStage S st
        (storeEndpointWaiterCancelled s endpointId isReceiveQ t tcb.queueNext faulted) := by
  have hX := storeEndpointWaiterCancelled_runQueueEntryStage s endpointId isReceiveQ ep t tcb
    hE hH hT hC faulted
  refine ⟨h.1.trans hX, h.2.trans h.1.1 ?_⟩
  unfold storeEndpointWaiterCancelled
  split
  · have P := storePopHead_runQueueStage_of_cancellable s endpointId isReceiveQ ep t tcb hE hH hT hC
    unfold storeEndpointWaiterFaulted
    exact (readyKeptStage.of_stage P).trans P.1
      (.updateTcb _ t faultedEndpointWaiterTcb (fun x _ => faultedEndpointWaiterTcb_ipcState x))
  · exact .of_stage (storeEndpointWaiterRestarted_runQueueStage s endpointId isReceiveQ ep t tcb
      hE hH hT hC)

/-- **A finalisation blocks no thread**: every cancel makes its thread ready or
keeps it, and every other step is a stage or the suspend's deschedule and
off-queue `.Inactive` mark, which keeps the IPC state. -/
theorem finaliseFinalObject_readyEntry {S : SeLe4n.ThreadId → Prop} (target : Nat)
    {st s : SystemState} (h : SystemState.RunQueueEntryStage st s ∧ readyKeptStage S st s) :
    SystemState.RunQueueEntryStage st (finaliseFinalObject target s) ∧
      readyKeptStage S st (finaliseFinalObject target s) :=
  finaliseFinalObject_closed (fun s => SystemState.RunQueueEntryStage st s ∧ readyKeptStage S st s)
    (fun e q s ep t tcb h hE hH hT hC =>
      storeEndpointWaiterCancelled_readyEntry h hE hH hT hC _)
    (fun n s _ t tcb h _ _ hT hC =>
      readyEntry_stage h (notificationWaiterCancel_runQueueStage s n t tcb hT hC))
    (fun n s _ t h _ _ hCode hIn => by
      have hSpec := unbindNotification_of_inPlace s t hIn
      rw [hCode, Nat.add_sub_cancel] at hSpec
      exact readyEntry_stage h (unbindNotification_runQueueStage hSpec))
    (fun s t _ h _ _ _ _ => readyEntry_stage h (descheduleAt_runQueueStage s t _))
    (fun _ _ _ _ _ _ h _ _ _ _ hOk => readyEntry_stage h (cancelBoundDonationOnCore_runQueueStage hOk))
    (fun s _ t tcb _ h _ hB _ _ => readyEntry_stage h (cancelIpcBlocking_runQueueStage s t tcb
      (by unfold Lifecycle.Suspend.cancelledCallerDonation?; rw [hB])))
    (fun s e q t ep tcb h hT hE hC =>
      readyEntry_stage h (storeEndpointBlockedCancelled_runQueueStage s e q t ep tcb hT hE hC))
    (fun s t tcb h hT hS hO _ hId =>
      ⟨h.1.trans (finaliseSuspend_runQueueEntryStage s t tcb hT hS hO hId),
        h.2.trans h.1.1 (descheduleAtThenWrite_readyKeptStage s t _ finalisedSuspendMark
          fun _ h => h)⟩)
    (fun s t h => readyEntry_stage h (SystemState.RunQueueStage.of_frameLive
      (st' := finaliseThreadReleaseCores s t)
      (finaliseThreadReleaseCores_objects s t)
      (by rw [finaliseThreadReleaseCores_scheduler]) (by rw [finaliseThreadReleaseCores_scheduler])
      (fun c u hU => by
        rw [finaliseThreadReleaseCores_machine] at hU
        unfold MachineState.releaseThread at hU
        rw [MachineState.releaseThreadOnCores_residentOnCore] at hU
        split at hU
        · cases hU
        · exact Or.inl hU)
      (by rw [finaliseThreadReleaseCores_scheduler])
      (by rw [finaliseThreadReleaseCores_scheduler])))
    (fun _ s1 x _ _ _ h _ _ hR _ hS _ _ _ _ =>
      readyEntry_stage h ((storeObject_replyOver_runQueueStage hR hS).trans
        (updateSchedContext_runQueueStage s1 ⟨x.val⟩ _)))
    (fun s _ _ c t h _ _ _ _ => readyEntry_stage h ((cancelIpcBlockingReclaimed_runQueueStage s c t).trans
      (finaliseReplyRevert_runQueueStage _ _)))
    (fun s _ _ tid _ h _ _ e => e ▸ readyEntry_stage h
      (SystemState.RunQueueStage.updateTcb s tid (f := TCB.stashCleared) (fun _ _ => rfl)))
    ⟨fun s t h => readyEntry_stage h (SystemState.cancelYieldTo_runQueueStage s t),
     fun s c h => readyEntry_stage h (SystemState.completeYieldFrom_runQueueStage s c)⟩
    (fun _ _ _ _ h hT _ hS => readyEntry_stage h (orphanReplyWaiter_runQueueStage hT hS))
    (fun s _ r c _ h _ _ _ _ => readyEntry_stage h (finaliseReplyUnheldPop_runQueueStage s r c))
    (fun s _ _ _ t h _ _ _ _ => readyEntry_stage h (cutCancelledCallerHead_runQueueStage s t))
    (fun s c h => readyEntry_stage h (unbindSchedContextNotification_runQueueStage s c))
    target s h

theorem cspaceDeleteSlotFinalising_readyEntry {S : SeLe4n.ThreadId → Prop} {ec : CoreId}
    {addr : CSpaceAddr} {st s s' : SystemState}
    (hQ : SystemState.RunQueueEntryStage st s ∧ readyKeptStage S st s)
    (h : cspaceDeleteSlotFinalising ec addr s = .ok ((), s')) :
    SystemState.RunQueueEntryStage st s' ∧ readyKeptStage S st s' := by
  obtain ⟨st1, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr s s' h
  rcases retireFinalisedObject_cases ec (slotRetireTarget s addr.cnode addr.slot)
    (slotRetireRecorder s addr.cnode addr.slot) st2 with ⟨-, hE⟩ | ⟨-, hE⟩
  · rw [hE]
    exact readyEntry_stage (readyEntry_stage hQ ((cspaceDeleteSlot_runQueueStage hD).trans
      (finaliseDestroyedCapabilities_runQueueStage hF))) (retireIrqNode_runQueueStage st2 _)
  · rw [hE]
    exact readyEntry_stage (finaliseFinalObject_readyEntry _ (readyEntry_stage hQ
      (((cspaceDeleteSlot_runQueueStage hD).trans (finaliseDestroyedCapabilities_runQueueStage hF)).trans
        (releaseFinalRegistration_runQueueStage _ st2))))
      (retireFinalObject_runQueueStage ec _ _ _)

/-- The start of a kernel entry: nothing yet. -/
theorem readyEntry_refl {S : SeLe4n.ThreadId → Prop} (st : SystemState) :
    SystemState.RunQueueEntryStage st st ∧ readyKeptStage S st st :=
  ⟨⟨SystemState.RunQueueLinkStage.refl st, fun _ _ _ d => d⟩, .refl _⟩

theorem cspaceRevokeCdtFinalising_readyKeptStage {S : SeLe4n.ThreadId → Prop} {ec : CoreId}
    {addr : CSpaceAddr} {st st' : SystemState}
    (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) : readyKeptStage S st st' :=
  (cspaceRevokeCdtFinalising_closed (fun s => SystemState.RunQueueEntryStage st s ∧
      readyKeptStage S st s)
    (fun _ _ _ hQ hD => cspaceDeleteSlotFinalising_readyEntry hQ hD)
    (fun _ _ hQ => finaliseFinalObject_readyEntry _ hQ) (readyEntry_refl st) h).2

theorem copyThreadSpacesZombie_readyKeptStage {S : SeLe4n.ThreadId → Prop} {ec : CoreId}
    {st st' : SystemState} {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr}
    (h : copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') : readyKeptStage S st st' :=
  (copyThreadSpacesZombie_closed (fun s => SystemState.RunQueueEntryStage st s ∧
      readyKeptStage S st s)
    (fun _ _ _ hQ hD => cspaceDeleteSlotFinalising_readyEntry hQ hD)
    (fun _ _ hQ => finaliseFinalObject_readyEntry _ hQ)
    (fun _ _ hQ hS => readyEntry_stage hQ (copyThreadSpaces_runQueueStage hS))
    (readyEntry_refl st) h).2

/-- The zombie delete as a stage pair, for a step that continues after it. -/
theorem cspaceDeleteSlotZombie_readyEntry {S : SeLe4n.ThreadId → Prop} {ec : CoreId}
    {addr : CSpaceAddr} {st st' : SystemState}
    (h : cspaceDeleteSlotZombie ec addr st = .ok ((), st')) :
    SystemState.RunQueueEntryStage st st' ∧ readyKeptStage S st st' :=
  cspaceDeleteSlotZombie_closed (fun s => SystemState.RunQueueEntryStage st s ∧
      readyKeptStage S st s)
    (fun _ _ _ hQ hD => cspaceDeleteSlotFinalising_readyEntry hQ hD)
    (fun _ _ hQ => finaliseFinalObject_readyEntry _ hQ) (readyEntry_refl st) h

theorem cspaceDeleteSlotZombie_readyKeptStage {S : SeLe4n.ThreadId → Prop} {ec : CoreId}
    {addr : CSpaceAddr} {st st' : SystemState}
    (h : cspaceDeleteSlotZombie ec addr st = .ok ((), st')) : readyKeptStage S st st' :=
  (cspaceDeleteSlotZombie_closed (fun s => SystemState.RunQueueEntryStage st s ∧
      readyKeptStage S st s)
    (fun _ _ _ hQ hD => cspaceDeleteSlotFinalising_readyEntry hQ hD)
    (fun _ _ hQ => finaliseFinalObject_readyEntry _ hQ) (readyEntry_refl st) h).2

/-! ### The dispatch -/

/-- **The capability-only dispatch blocks no thread** on any arm: a finalising
delete's cancels make their threads ready, the suspend's mark keeps the IPC
state, and every other arm is a stage or a reschedule. -/
theorem dispatchCapabilityOnly_readyKeptStage {S : SeLe4n.ThreadId → Prop}
    (decoded : SyscallDecodeResult) (cap : Capability) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (k : Kernel Unit) (st st' : SystemState)
    (hArm : dispatchCapabilityOnly decoded cap tid executingCore = some k)
    (hD : st.currentDequeuedUnique) (hReady : st.retypeReady) (hStep : k st = .ok ((), st')) :
    readyKeptStage S st st' := by
  unfold dispatchCapabilityOnly at hArm
  cases hSy : decoded.syscallId <;> simp only [hSy] at hArm <;> try cases hArm
  case irqHandlerAck =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case irqHandler line => exact readyKeptStage.of_stage (irqHandlerAck_runQueueStage hStep)
    all_goals try cases hStep
  case asidPoolAssign =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case asidPool slot =>
      obtain ⟨_, _, _, _, _, hA⟩ := asidPoolAssignFromCap_ok hStep
      exact readyKeptStage.of_stage (asidPoolAssign_runQueueStage hA)
    all_goals try cases hStep
  case asidControlMakePool =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case asidControl =>
      obtain ⟨_, _, _, _, _, -, -, -, -, hA⟩ := asidControlMakePoolFromCap_ok hStep
      exact readyKeptStage.of_stage (asidControlMakePool_runQueueStage hReady hA)
    all_goals try cases hStep
  case irqControlGet =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case irqControl =>
      obtain ⟨_, _, _, -, -, -, hG⟩ := irqControlGetFromCap_ok _ _ _ _ _ _ hStep
      exact readyKeptStage.of_stage (irqControlGet_runQueueStage hG)
    all_goals try cases hStep
  case irqHandlerSetNotification =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case irqHandler line =>
      obtain ⟨_, _, -, hN⟩ := irqHandlerSetNotificationFromCap_ok _ _ _ _ _ _ hStep
      obtain ⟨-, st1, -, -, -, hZ, hC | rfl⟩ := irqHandlerSetNotification_ok_cases hN
      · exact (readyEntry_stage (cspaceDeleteSlotZombie_readyEntry hZ)
          (cspaceCopy_runQueueStage hC)).2
      · exact (readyEntry_stage (cspaceDeleteSlotZombie_readyEntry hZ)
          (cspaceCopyPerform_runQueueStage _ _ _ _)).2
    all_goals try cases hStep
  case irqHandlerClear =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case irqHandler line =>
      exact cspaceDeleteSlotZombie_readyKeptStage (irqHandlerClear_ok hStep).2
    all_goals try cases hStep
  case cspaceDelete =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object cnodeId =>
      try dsimp only [] at hStep
      cases hDec : decodeCSpaceDeleteArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          split at hStep
          · cases hStep
          exact cspaceDeleteSlotZombie_readyKeptStage hStep
    all_goals try cases hStep
  case cspaceRevoke =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object cnodeId =>
      try dsimp only [] at hStep
      cases hDec : decodeCSpaceDeleteArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          split at hStep
          · cases hStep
          exact cspaceRevokeCdtFinalising_readyKeptStage hStep
    all_goals try cases hStep
  case mintReplyCap =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object cnodeId =>
      try dsimp only [] at hStep
      cases hDec : decodeMintReplyCapArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          split at hStep
          · cases hStep
          refine readyKeptStage.of_stage ?_
          exact mintReplyCapWithCdt_runQueueStage hStep
    all_goals try cases hStep
  case untypedRetype =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object _ =>
      refine readyKeptStage.of_stage ?_
      exact untypedRetypeFromCap_runQueueStage hReady hStep
    all_goals try cases hStep
  case vspaceMap =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object oid =>
      try dsimp only [] at hStep
      cases hDec : decodePageMapArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok words =>
          simp only [hDec] at hStep
          cases hX : callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0 with
          | none => simp only [hX] at hStep; cases hStep
          | some rootCPtr =>
            simp only [hX] at hStep
            cases hOps : resolvePageMapOperands tid decoded.capAddr rootCPtr cap words st with
            | error e => simp only [hOps] at hStep; cases hStep
            | ok p =>
              obtain ⟨_, args⟩ := p
              simp only [hOps] at hStep
              refine readyKeptStage.of_stage ?_
              exact vspaceMapOrRemapFromFrameCap_runQueueStage hStep
    all_goals try cases hStep
  case vspaceUnmap =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object oid =>
      try dsimp only [] at hStep
      cases hR : resolveCallerCapSlot tid decoded.capAddr (syscallRequiredRight .vspaceUnmap) st with
      | error e => simp only [hR] at hStep; cases hStep
      | ok r =>
          obtain ⟨slot, _, _⟩ := r
          simp only [hR] at hStep
          refine readyKeptStage.of_stage ?_
          exact vspaceUnmapFrameCap_runQueueStage hStep
    all_goals try cases hStep
  case vspaceUnifyInstruction =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object oid =>
      try dsimp only [] at hStep
      cases hDec : decodeVSpaceUnifyInstructionArgs decoded st.machine.maxASID with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          split at hStep
          · cases hStep
          · refine readyKeptStage.of_stage ?_
            exact vspaceUnifyInstructionPage_runQueueStage hStep
    all_goals try cases hStep
  case serviceRevoke =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case serviceRegistry _ =>
      replace hStep := serviceEndpointArm_ok hStep
      obtain ⟨_, oid, -, hStep⟩ := hStep
      try dsimp only [] at hStep
      obtain ⟨_, hRev⟩ := revokeServiceByRecordedRegistration_revokeService hStep
      refine readyKeptStage.of_stage ?_
      exact revokeService_runQueueStage hRev
    all_goals try cases hStep
  case serviceQuery =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case serviceRegistry _ =>
      replace hStep := serviceEndpointArm_ok hStep
      obtain ⟨_, epId, -, hStep⟩ := hStep
      try dsimp only [] at hStep
      cases hLkS : lookupServiceByRecordedRegistration epId st with
      | error e => simp only [hLkS] at hStep; cases hStep
      | ok pair =>
          obtain ⟨reg, st1⟩ := pair
          simp only [hLkS] at hStep
          have hStEq : st1 = st := lookupServiceByRecordedRegistration_preserves_state epId st reg st1 hLkS
          subst hStEq
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
          subst hStep
          refine readyKeptStage.of_stage ?_
          exact writeCallReturnWord_runQueueStage _ _ _
    all_goals try cases hStep
  case schedContextConfigure =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case schedControl core =>
      try dsimp only [] at hStep
      rcases hXc : callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0 with _ | scCPtr
      · simp only [hXc] at hStep; cases hStep
      simp only [hXc] at hStep
      cases hVal : resolveSchedControlConfigureTarget tid core scCPtr decoded.msgInfo.length st with
      | error e => simp only [hVal] at hStep; cases hStep
      | ok vScId =>
          simp only [hVal] at hStep
          cases hDec : decodeSchedContextConfigureArgsChecked decoded with
          | error e => simp only [hDec] at hStep; cases hStep
          | ok args =>
              simp only [hDec] at hStep
              split at hStep
              · exact schedControlConfigure_readyKeptStage hStep
              · cases hStep
    all_goals try cases hStep
  case schedContextBind =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object scId =>
      try dsimp only [] at hStep
      cases hN : resolveSchedContextBindNotificationCode tid
          (schedContextBindArgsOf st tid decoded.msgInfo.extraCaps) st with
      | succ k =>
          simp only [hN] at hStep
          cases hVal : validateObjIdArg scId with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vScId =>
              simp only [hVal] at hStep
              refine readyKeptStage.of_stage ?_
              exact schedContextBindNotification_runQueueStage hStep
      | zero =>
          simp only [hN] at hStep
          cases hRes : resolveSchedContextBindThread tid (schedContextBindArgsOf st tid decoded.msgInfo.extraCaps) st with
          | error e => simp only [hRes] at hStep; cases hStep
          | ok vThreadId =>
              simp only [hRes] at hStep
              cases hVal : validateObjIdArg scId with
              | error e => simp only [hVal] at hStep; cases hStep
              | ok vScId =>
                  simp only [hVal] at hStep
                  refine readyKeptStage.of_stage ?_
                  exact schedContextBind_runQueueStage hStep
    all_goals try cases hStep
  case schedContextUnbind =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object scId =>
      try dsimp only [] at hStep
      cases hDec : decodeSchedContextUnbindArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hVal : validateObjIdArg scId with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vScId =>
              simp only [hVal] at hStep
              cases hUn : SchedContextOps.schedContextUnbindAllOnCore vScId
                  executingCore st with
              | error e => simp only [hUn] at hStep; cases hStep
              | ok pair =>
                  obtain ⟨stU, sgiU⟩ := pair
                  simp only [hUn] at hStep
                  cases hStep
                  exact schedContextUnbindAllOnCore_readyKeptStage hD hUn
    all_goals try cases hStep
  case schedContextUnbindObject =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object scId =>
      try dsimp only [] at hStep
      cases hN : resolveSchedContextBindNotificationCode tid
          (schedContextBindArgsOf st tid decoded.msgInfo.extraCaps) st with
      | succ k =>
          simp only [hN] at hStep
          cases hVal : validateObjIdArg scId with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vScId =>
              simp only [hVal] at hStep
              obtain ⟨-, rfl⟩ := SchedContextOps.schedContextUnbindNotificationObject_ok hStep
              exact .of_stage (unbindSchedContextNotification_runQueueStage _ _)
      | zero =>
          simp only [hN] at hStep
          cases hRes : resolveSchedContextBindThread tid (schedContextBindArgsOf st tid decoded.msgInfo.extraCaps) st with
          | error e => simp only [hRes] at hStep; cases hStep
          | ok vThreadId =>
              simp only [hRes] at hStep
              cases hVal : validateObjIdArg scId with
              | error e => simp only [hVal] at hStep; cases hStep
              | ok vScId =>
                  simp only [hVal] at hStep
                  cases hUn : SchedContextOps.schedContextUnbindThreadObjectOnCore vScId
                      vThreadId.val executingCore st with
                  | error e => simp only [hUn] at hStep; cases hStep
                  | ok pair =>
                      obtain ⟨stU, sgiU⟩ := pair
                      simp only [hUn] at hStep
                      cases hStep
                      exact readyKeptStage.of_stage
                        (SchedContextOps.schedContextUnbind_runQueueStage_of_dequeued vScId st _ hD
                          (SchedContextOps.schedContextUnbindOnCore_ok
                            (SchedContextOps.schedContextUnbindThreadObjectOnCore_ok hUn)).2.1)
    all_goals try cases hStep
  case schedContextConsumed =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object scId =>
      try dsimp only [] at hStep
      cases hVal : validateObjIdArg scId with
      | error e => simp only [hVal] at hStep; cases hStep
      | ok vScId =>
          simp only [hVal] at hStep
          cases hC : schedContextConsumedOnCore (SeLe4n.SchedContextId.ofObjId vScId.val)
              executingCore st with
          | error e => simp only [hC] at hStep; cases hStep
          | ok stC =>
              simp only [hC] at hStep
              cases hStep
              exact schedContextConsumedOnCore_readyKeptStage hC
    all_goals try cases hStep
  case schedContextYieldTo =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object scId =>
      try dsimp only [] at hStep
      cases hVal : validateObjIdArg scId with
      | error e => simp only [hVal] at hStep; cases hStep
      | ok vScId =>
          simp only [hVal] at hStep
          cases hC : SchedContextOps.schedContextYieldToOnCore
              (SeLe4n.SchedContextId.ofObjId vScId.val) executingCore st with
          | error e => simp only [hC] at hStep; cases hStep
          | ok stC =>
              simp only [hC] at hStep
              cases hStep
              exact schedContextYieldToOnCore_readyKeptStage hC
    all_goals try cases hStep
  case tcbBindNotification =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object tcbObjId =>
      simp only [tcbBindNotificationArm] at hStep
      try dsimp only [] at hStep
      cases hDec : tcbBindNotificationArgsOf st tid decoded.msgInfo.extraCaps with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hCaller : st.getTcb? tid with
          | none => simp only [hCaller] at hStep; cases hStep
          | some callerTcb =>
              simp only [hCaller] at hStep
              try dsimp only [] at hStep
              cases hCap2 : resolveBindNotificationCap { callerId := tid, cspaceRootCap := callerTcb.spaceCells[0], capAddr := args.notificationCPtr, requiredRight := some .read } st with
              | error e => simp only [hCap2] at hStep; cases hStep
              | ok notifId =>
                  simp only [hCap2] at hStep
                  refine readyKeptStage.of_stage ?_
                  exact bindNotification_runQueueStage hStep
    all_goals try cases hStep
  case tcbUnbindNotification =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object tcbObjId =>
      try dsimp only [] at hStep
      cases hUn : unbindNotification (SeLe4n.ThreadId.ofNat tcbObjId.toNat) st with
      | error e => simp only [hUn] at hStep; cases hStep
      | ok pair =>
          obtain ⟨u, stU⟩ := pair; cases u
          simp only [hUn] at hStep
          cases hStep
          refine readyKeptStage.of_stage ?_
          exact unbindNotification_runQueueStage hUn
    all_goals try cases hStep
  case tcbSuspend =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : decodeSuspendArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hVal : validateThreadIdArg (ThreadId.ofNat objId.toNat) with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vtid =>
              simp only [hVal] at hStep
              cases hSus : Lifecycle.Suspend.suspendThreadOnCore st vtid
                  executingCore with
              | error e => simp only [hSus] at hStep; cases hStep
              | ok pair =>
                  obtain ⟨stU, sgiU⟩ := pair
                  simp only [hSus] at hStep
                  cases hStep
                  exact suspendThreadOnCore_readyKeptStage hSus
    all_goals try cases hStep
  case tcbResume =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : decodeResumeArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hVal : validateThreadIdArg (ThreadId.ofNat objId.toNat) with
      | error e => simp only [hVal] at hStep; cases hStep
      | ok vtid =>
          simp only [hVal] at hStep
          cases hRes : Lifecycle.Suspend.restartThreadOnCore st vtid executingCore with
          | error e => simp only [hRes] at hStep; cases hStep
          | ok pair =>
              obtain ⟨stU, sgiU⟩ := pair
              simp only [hRes] at hStep
              cases hStep
              rcases Lifecycle.Suspend.restartThreadOnCore_cases hRes with
                hRes | ⟨st1, _, hSus, hRes⟩ | ⟨rfl, _⟩
              · exact readyKeptStage.trans (retirePendingFaultForResume_runQueueStage st vtid.val).1
                  (readyKeptStage.of_stage (retirePendingFaultForResume_runQueueStage st vtid.val))
                  (resumeThreadOnCore_readyKeptStage hRes)
              · exact readyKeptStage.trans
                  (suspendThreadOnCore_runQueueEntryStage (validateThreadIdArg_ok_val_not_idle hVal) hSus).1
                  (suspendThreadOnCore_readyKeptStage hSus)
                  (readyKeptStage.trans (retirePendingFaultForResume_runQueueStage st1 vtid.val).1
                    (readyKeptStage.of_stage (retirePendingFaultForResume_runQueueStage st1 vtid.val))
                    (resumeThreadOnCore_readyKeptStage hRes))
              · exact readyKeptStage.refl _
    all_goals try cases hStep
  case tcbSetPriority =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : decodeSetPriorityArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hValC : resolvePriorityAuthority st tid
              (callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0) with
          | error e => simp only [hValC] at hStep; cases hStep
          | ok vCallerTid =>
              simp only [hValC] at hStep
              cases hValT : validateThreadIdArg (ThreadId.ofNat objId.toNat) with
              | error e => simp only [hValT] at hStep; cases hStep
              | ok vTargetTid =>
                  simp only [hValT] at hStep
                  cases hSet : SchedContext.PriorityManagement.setPriorityOnCore st
                      vCallerTid vTargetTid (Priority.ofNat args.newPriority)
                      executingCore with
                  | error e => simp only [hSet] at hStep; cases hStep
                  | ok pair =>
                      obtain ⟨stU, sgiU⟩ := pair
                      simp only [hSet] at hStep
                      cases hStep
                      exact setPriorityOnCore_readyKeptStage hSet
    all_goals try cases hStep
  case tcbSetMCPriority =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : decodeSetMCPriorityArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hValC : resolvePriorityAuthority st tid
              (callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0) with
          | error e => simp only [hValC] at hStep; cases hStep
          | ok vCallerTid =>
              simp only [hValC] at hStep
              cases hValT : validateThreadIdArg (ThreadId.ofNat objId.toNat) with
              | error e => simp only [hValT] at hStep; cases hStep
              | ok vTargetTid =>
                  simp only [hValT] at hStep
                  cases hSet : SchedContext.PriorityManagement.setMCPriorityOnCore st
                      vCallerTid vTargetTid (Priority.ofNat args.newMCP)
                      executingCore with
                  | error e => simp only [hSet] at hStep; cases hStep
                  | ok pair =>
                      obtain ⟨stU, sgiU⟩ := pair
                      simp only [hSet] at hStep
                      cases hStep
                      exact setMCPriorityOnCore_readyKeptStage hSet
    all_goals try cases hStep
  case tcbSetIPCBuffer =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : decodeSetIPCBufferArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hVal : validateThreadIdArg (ThreadId.ofNat objId.toNat) with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vtid =>
              simp only [hVal] at hStep
              cases hSet : Architecture.IpcBufferValidation.setIPCBufferOp executingCore st
                  vtid tid (callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0)
                  args.bufferAddr with
              | error e => simp only [hSet] at hStep; cases hStep
              | ok stU =>
                  simp only [hSet] at hStep
                  cases hStep
                  refine readyKeptStage.of_stage ?_
                  exact setIPCBufferOp_runQueueStage hSet
    all_goals try cases hStep
  case tcbSetAffinity =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : Architecture.SyscallArgDecode.decodeSetAffinityArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hVal : validateThreadIdArg (ThreadId.ofNat objId.toNat) with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vtid =>
              simp only [hVal] at hStep
              cases hAff : decodeAffinity args.affinityRaw with
              | error e => simp only [hAff] at hStep; cases hStep
              | ok affinity =>
                  simp only [hAff] at hStep
                  cases hSet : setThreadCpuAffinityOnCore st vtid affinity
                      executingCore with
                  | error e => simp only [hSet] at hStep; cases hStep
                  | ok pair =>
                      obtain ⟨stU, sgiU⟩ := pair
                      simp only [hSet] at hStep
                      cases hStep
                      exact setThreadCpuAffinityWithMigration_readyKeptStage hSet
    all_goals try cases hStep
  case tcbSetSpace =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : Architecture.SyscallArgDecode.decodeSetSpaceArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hVal : validateThreadIdArg (ThreadId.ofNat objId.toNat) with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vtid =>
              simp only [hVal] at hStep
              cases hR : resolveSetSpace tid decoded.msgInfo.extraCaps args st with
              | error e => simp only [hR] at hStep; cases hStep
              | ok p =>
                  obtain ⟨cn, vr, fh⟩ := p
                  simp only [hR] at hStep
                  cases hSet : copyThreadSpacesZombie executingCore st vtid cn vr args.cspaceRootData fh with
                  | error e => simp only [hSet] at hStep; cases hStep
                  | ok stU =>
                      simp only [hSet] at hStep
                      cases hStep
                      exact copyThreadSpacesZombie_readyKeptStage hSet
    all_goals try cases hStep
  case pageTableMap =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : Architecture.SyscallArgDecode.decodePageTableMapArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hX : callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0 with
          | none => simp only [hX] at hStep; cases hStep
          | some rootCPtr =>
            simp only [hX] at hStep
            cases hR : resolveCallerCapObject tid rootCPtr (some .write) st with
            | error e => simp only [hR] at hStep; cases hStep
            | ok p =>
                obtain ⟨_, rootId⟩ := p
                simp only [hR] at hStep
                refine readyKeptStage.of_stage ?_
                exact pageTableMap_runQueueStage hStep
    all_goals try cases hStep
  case pageTableUnmap =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      refine readyKeptStage.of_stage ?_
      exact pageTableUnmap_runQueueStage hStep
    all_goals try cases hStep

theorem clearStashStage_readyKeptStage {S : SeLe4n.ThreadId → Prop} {st s st' : SystemState}
    {woken? : Option SeLe4n.ThreadId} {stage : SystemState → SystemState}
    (hS : SystemState.RunQueueEntryStage st s) (r : readyKeptStage S st s)
    (hStage : ∀ x, SystemState.RunQueueStage x (stage x))
    (h : (match clearWokenReceiverStash woken? s with
      | .error e => .error e
      | .ok ((), s') => .ok ((), stage s')) =
        (.ok ((), st') : Except KernelError (Unit × SystemState))) :
    readyKeptStage S st st' := by
  split at h
  · cases h
  · rename_i s3 hClr
    cases h
    exact r.trans hS.1 (.of_stage ((clearWokenReceiverStash_runQueueStage woken? hClr).trans
      (hStage _)))

theorem endpointSendCrossCoreDispatchChecked_readyKeptStage (ctx : LabelingContext)
    (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (c : CoreId)
    (st : SystemState) (P : SyscallArmPremises st c sender) :
    readyKeptStage (· = sender) st
      (endpointSendCrossCoreDispatchChecked ctx endpointId sender payload c st).1 := by
  unfold endpointSendCrossCoreDispatchChecked
  repeat' split
  all_goals first
    | exact .refl _
    | exact endpointSendDualWithCapsOnCore_readyKeptStage _ _ _ _ _ P.endpointHeads
        P.current P.notIdle

theorem endpointCallCrossCoreDispatchChecked_readyKeptStage (ctx : LabelingContext)
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (c : CoreId)
    (st : SystemState) (P : SyscallArmPremises st c caller) :
    readyKeptStage (· = caller) st
      (endpointCallCrossCoreDispatchChecked ctx endpointId caller payload c st).1 := by
  unfold endpointCallCrossCoreDispatchChecked
  split
  · exact endpointCallCrossCoreDispatch_readyKeptStage _ _ _ _ _ P.endpointHeads
      P.current P.notIdle
  · exact .refl _

theorem notificationWaitCrossCoreDispatchChecked_readyKeptStage (ctx : LabelingContext)
    (notificationId : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId) (c : CoreId)
    (st : SystemState) (P : SyscallArmPremises st c waiter) :
    readyKeptStage (· = waiter) st
      (notificationWaitCrossCoreDispatchChecked ctx notificationId waiter c st).1 := by
  unfold notificationWaitCrossCoreDispatchChecked
  split
  · split
    · exact .refl _
    · exact notificationWaitOnCore_readyKeptStage _ _ _ _ P.current P.notIdle
  · exact .refl _

/-- A receive run on its busy-reply-cancelled state keeps every ready thread
but the receiver ready: the `.receive` arm, and the `.replyRecv` arm whose
reply is skipped. -/
theorem receiveResolvedArm_readyKeptStage (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (epId : SeLe4n.ObjId)
    (st st' : SystemState)
    (P : SyscallArmPremises st executingCore tid)
    (h : receiveResolvedArm ctx decoded gate tid epId executingCore
      (cancelRecvBusyReply ctx tid gate decoded executingCore st) = .ok ((), st')) :
    readyKeptStage (· = tid) st st' := by
  unfold receiveResolvedArm at h
  -- WS-SX SX4: the busy reply's holder cancelled first, which blocks no
  -- thread; the receive then runs from the cancelled state.
  have hSC : SystemState.RunQueueEntryStage st
        (cancelRecvBusyReply ctx tid gate decoded executingCore st) ∧
      readyKeptStage (· = tid) st (cancelRecvBusyReply ctx tid gate decoded executingCore st) ∧
      endpointHeadsWakeable (cancelRecvBusyReply ctx tid gate decoded executingCore st) ∧
      (cancelRecvBusyReply ctx tid gate decoded executingCore st).scheduler.currentOnCore
        executingCore = some tid ∧
      (cancelRecvBusyReply ctx tid gate decoded executingCore st).activeAt tid := by
    rcases cancelRecvBusyReply_cases ctx tid gate decoded executingCore st with e | ⟨hd, hne, e⟩ <;>
      rw [e]
    · exact ⟨(SystemState.RunQueueStage.refl _).entry, .refl _, P.endpointHeads, P.current,
        P.currentActive⟩
    · exact ⟨cancelReplyHolder_runQueueEntryStage st hd executingCore,
        cancelReplyHolder_readyKeptStage st hd executingCore,
        cancelReplyHolder_endpointHeadsWakeable P.objInv P.dequeued
          P.toEntryPremises.queueHeadCancelFacts,
        by rw [cancelReplyHolder_currentOnCore]; exact P.current,
        cancelReplyHolder_activeAt P.objInv P.refined (Ne.symm hne) P.currentActive⟩
  obtain ⟨hS, hK, hHC, hCurC, hActC⟩ := hSC
  obtain ⟨hIC, hRC⟩ := hS.1.links P.objInv P.refined
  have hDC := hS.2 P.objInv P.refined hRC P.dequeued
  generalize cancelRecvBusyReply ctx tid gate decoded executingCore st = stC
    at h hS hK hHC hCurC hActC hIC hRC hDC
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
    have hI := notificationWaitCrossCoreDispatchChecked_ok_inner hW
    exact readyKeptStage.trans hS.1 hK
      ((runQueueStage_of_pair_eq
        (notificationWaitOnCore_readyKeptStage _ tid executingCore stC hCurC P.notIdle) hI).trans
        (runQueueStage_of_pair_eq
          (notificationWaitOnCore_runQueueEntryStage _ tid executingCore stC hCurC P.notIdle) hI).1
        (.of_stage ((writeReturnFrameToTcb_runQueueStage _ _ _).trans
          (maybeDonateSchedContext_runQueueStage _ _ _))))
  simp only [Bool.not_eq_true] at hSig
  by_cases hNb : receiveFindsNothing (Syscall.wordReceiveBlocks (callerSyscallWord stC tid)) stC epId = true
  · -- WS-SX SX7.2: `NBRecv` with no sender waiting writes the badge register.
    cases hRes : resolveRecvReplyId gate decoded stC with
    | error _ => rw [hRes] at h; cases h
    | ok r =>
    rw [hRes] at h
    simp only [hSig, Bool.false_eq_true, hNb, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq,
      true_and] at h
    subst h
    exact readyKeptStage.trans hS.1 hK (.of_stage (writeReturnFrameToTcb_runQueueStage _ _ _))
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
    -- **WS-SX SX8.2**: seL4-MCS `receiveIPC`'s `maybeReturnSchedContext` first.
    have R := receiveReturnSchedContext_runQueueStage
      (Syscall.wordReceiveBlocks (callerSyscallWord stC tid)) stC tid
    obtain ⟨hIR, hRR⟩ := R.1.links hIC hRC
    have hDR := R.entry.2 hIC hRC hRR hDC
    obtain ⟨hHR, hCurR, hActR⟩ := receiveReturnSchedContext_receiveEntryFacts
      (Syscall.wordReceiveBlocks (callerSyscallWord stC tid)) hIC hHC hCurC hActC
    have E := runQueueStage_of_pair_eq
      (endpointReceiveDualWithCapsOnCore_runQueueEntryStage _ _ _ _ _ hHR
        hCurR P.notIdle hActR) hRecv
    obtain ⟨_, hR2⟩ := E.1.links hIR hRR
    exact readyKeptStage.trans hS.1 hK (readyKeptStage.trans R.1 (.of_stage R)
      ((runQueueStage_of_pair_eq
      (endpointReceiveDualWithCapsOnCore_readyKeptStage _ _ _ _ _ hHR
        hCurR P.notIdle hActR) hRecv).trans E.1
      (.of_stage ((applyReceiveRendezvousHandoff_runQueueStage
          ((E.2 hIR hRR hR2 hDR).coherent _) hHand).trans
        (stageDeliveredMessage_runQueueStage _ _ _)))))
  · cases h

/-- A reply-receive whose receive completes its bound notification blocks no
thread: the reply leg, the wait's consumption (a `.ready` mark), then the badge
register written. -/
theorem replyRecvCompletesSignalArm_readyKeptStage {S : SeLe4n.ThreadId → Prop}
    {ctx : LabelingContext} {tid prevCaller : SeLe4n.ThreadId} {label : Nat}
    {msg : IpcMessage} {grant : Bool} {c : CoreId} {st st' : SystemState}
    (hInv : st.objects.invExt) (hD : st.currentDequeuedUnique)
    (h : replyRecvCompletesSignalArm ctx tid prevCaller label msg grant c st = .ok ((), st')) :
    readyKeptStage S st st' := by
  obtain ⟨st1, hR, hOr⟩ := replyRecvCompletesSignalArm_cases h
  have hE := replyTransferOnCoreChecked_runQueueEntryStage hInv hD hR
  have hK := replyTransferOnCoreChecked_readyKeptStage (S := S) hD hR
  rcases hOr with rfl | ⟨st2, badge, _, _, hW, _, rfl⟩
  · exact hK
  · have hQ := notificationWaitOnCore_consumed_runQueueStage
      (notificationWaitCrossCoreDispatchChecked_ok_inner hW)
    exact hK.trans hE.1 ((readyKeptStage.of_stage hQ).trans hQ.entry.1
      (.of_stage ((writeReturnFrameToTcb_runQueueStage _ _ _).trans
          (maybeDonateSchedContext_runQueueStage _ _ _))))

/-- **The reply keeps the receive's test**: a reply that leaves the replier's
bound notification active and the replier ready in IPC on the entry state
leaves both so on the state it returns, naming the same notification.  The
reply writes no notification and no binding code
(`notificationsAndBindingsKept.of_replyTransferOnCoreChecked`) and blocks no
thread (`replyTransferOnCoreChecked_readyKeptStage`). -/
theorem replyTransferOnCoreChecked_keeps_receiveCompletesSignal {ctx : LabelingContext}
    {tid prevCaller : SeLe4n.ThreadId} {mi : MessageInfo} {regs : Array SeLe4n.RegValue}
    {msg : IpcMessage} {grant : Bool} {c : CoreId} {st st1 : SystemState}
    (hInv : st.objects.invExt) (hRf : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hSig : receiveCompletesSignal ctx st tid = true) (hRdy : receiverIpcReady st tid = true)
    {keep : Bool}
    (hR : replyTransferOnCoreChecked ctx tid prevCaller mi regs msg grant c st keep = .ok ((), st1)) :
    receiveCompletesSignal ctx st1 tid = true ∧ receiverIpcReady st1 tid = true ∧
      receiverBoundNotification st1 tid = receiverBoundNotification st tid := by
  have K := notificationsAndBindingsKept.of_replyTransferOnCoreChecked hInv hR
  have hKeep := replyTransferOnCoreChecked_readyKeptStage (S := fun _ => False) hD hR hInv hRf
  obtain ⟨t, hT, hReady⟩ := (receiverIpcReady_iff st tid).mp hRdy
  have hTo := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
  -- the replier's TCB survives with its bound-notification code
  have hB := K.2.1 tid.toObjId
  rw [hTo] at hB
  unfold receiveCompletesSignal at hSig
  rw [hT] at hSig
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hSig
  obtain ⟨⟨hC, hN⟩, hF⟩ := hSig
  obtain ⟨t', hO, hCode⟩ : ∃ t', st1.objects[tid.toObjId]? = some (.tcb t') ∧
      t'.boundNotificationCode = t.boundNotificationCode := by
    cases hO : st1.objects[tid.toObjId]? with
    | none =>
      rw [hO] at hB
      simp only [notificationBindingCodes, KernelObject.bindingCodes, Prod.mk.injEq] at hB
      exact absurd hB.1.symm hC
    | some o =>
      rw [hO] at hB
      cases o <;> simp only [notificationBindingCodes, KernelObject.bindingCodes,
        Prod.mk.injEq] at hB
      all_goals first
        | exact absurd hB.1.symm hC
        | exact ⟨_, rfl, hB.1⟩
  have hT1 : st1.getTcb? tid = some t' := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hO
  have hReady1 : t'.ipcState = .ready :=
    hKeep tid (fun h => h) (fun x hx => by rw [hT] at hx; cases hx; exact hReady) t' hT1
  -- the notification survives unchanged
  have hNt : st1.getNotification? ⟨t.boundNotificationCode - 1⟩ =
      st.getNotification? ⟨t.boundNotificationCode - 1⟩ := by
    cases hn : st.getNotification? ⟨t.boundNotificationCode - 1⟩ with
    | none => rw [hn] at hN; simp at hN
    | some n =>
      exact (SystemState.getNotification?_eq_some_iff _ _ _).mpr
        (K.1 _ n ((SystemState.getNotification?_eq_some_iff _ _ _).mp hn))
  refine ⟨?_, (receiverIpcReady_iff st1 tid).mpr ⟨t', hT1, hReady1⟩, ?_⟩
  · unfold receiveCompletesSignal
    rw [hT1]
    dsimp only
    rw [hCode, hNt]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨hC, hN⟩, hF⟩
  · unfold receiverBoundNotification
    rw [hT1, hT]
    dsimp only
    rw [hCode]

/-- **seL4's `handleReplyRecv` by construction**: on a reply-receive that chose
the completion path (its receive's test holds on the entry state, the replier
ready), the arm is the reply and then the completion of the notification the
entry state named — the last branch, returning with nothing received, is never
taken. -/
theorem replyRecvCompletesSignalArm_completes {ctx : LabelingContext}
    {tid prevCaller : SeLe4n.ThreadId} {label : Nat} {msg : IpcMessage} {grant : Bool}
    {c : CoreId} {st : SystemState}
    (hInv : st.objects.invExt) (hRf : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hSig : receiveCompletesSignal ctx st tid = true) (hRdy : receiverIpcReady st tid = true) :
    replyRecvCompletesSignalArm ctx tid prevCaller label msg grant c st =
      match replyTransferOnCoreChecked ctx tid prevCaller (replyRecvReplyMessageInfo label msg)
          msg.registers msg grant c st true with
      | .error e => .error e
      | .ok ((), st1) =>
          completeSignalArm ctx tid (receiverBoundNotification st tid) c st1 := by
  unfold replyRecvCompletesSignalArm
  generalize hR : replyTransferOnCoreChecked ctx tid prevCaller
    (replyRecvReplyMessageInfo label msg) msg.registers msg grant c st true = r
  cases r with
  | error e => rfl
  | ok v =>
    obtain ⟨⟨⟩, st1⟩ := v
    obtain ⟨h1, h2, h3⟩ := replyTransferOnCoreChecked_keeps_receiveCompletesSignal
      hInv hRf hD hSig hRdy hR
    simp only [h1, h2, Bool.and_self, ↓reduceIte, h3]

/-- **seL4's `maybeReturnSchedContext` blocks no thread**: the identity's frame,
or seL4's writes and the purge (`schedContextReturnPerform_runQueueStage`). -/
theorem maybeReturnSchedContext_readyKeptStage {S : SeLe4n.ThreadId → Prop} {st : SystemState}
    (n : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) :
    readyKeptStage S st (maybeReturnSchedContext st n tid) :=
  maybeReturnSchedContext_induct (fun a b => readyKeptStage S a b) st n tid
    (readyKeptStage.refl _)
    (fun vS vT hT hA => .of_stage (schedContextReturnPerform_runQueueStage st vS tid vT hT hA))

/-- **Every arm `dispatchWithCapChecked` routes blocks only the caller**: the
send, receive, call, notification-wait and reply-receive arms block it, and no
other arm blocks a thread. -/
theorem dispatchWithCapChecked_readyKeptStage (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (cap : Capability)
    (st st' : SystemState)
    (P : SyscallArmPremises st executingCore tid)
    (h : dispatchWithCapChecked ctx decoded tid executingCore gate cap st = .ok ((), st')) :
    readyKeptStage (· = tid) st st' := by
  unfold dispatchWithCapChecked at h
  cases hC : dispatchCapabilityOnly decoded cap tid executingCore with
  | some k =>
    rw [hC] at h
    exact dispatchCapabilityOnly_readyKeptStage decoded cap tid executingCore k st st' hC
      P.dequeued P.ready (dispatchCapabilityOnlyChecked_ok hC h)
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
    refine readyKeptStage.of_stage ?_
    exact writeCallReturnWord_runQueueStage _ _ _
  case none.auditDrain =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    rename_i hA
    cases h
    unfold auditDrainVisiblePrefix at hA
    split at hA
    · cases hA
      refine readyKeptStage.of_stage ?_
      refine SystemState.RunQueueStage.trans ?_ (writeCallReturnWord_runQueueStage _ _ _)
      exact SystemState.RunQueueStage.of_frame rfl rfl rfl
    · cases hA
  all_goals
    cases hT : cap.target <;> rw [hT] at h <;> dsimp only at h
  all_goals first | (cases h; done) | skip
  case none.send.object epId =>
    split at h
    · cases h; exact .refl _
    split at h
    · cases h
    rename_i hSend
    exact clearStashStage_readyKeptStage
      ((runQueueStage_of_pair_eq
        (endpointSendCrossCoreDispatchChecked_runQueueEntryStage _ _ _ _ _ _ P) hSend))
      ((runQueueStage_of_pair_eq
        (endpointSendCrossCoreDispatchChecked_readyKeptStage _ _ _ _ _ _ P) hSend))
      (fun x => stageWokenDelivery_runQueueStage x _ _) h
  case none.receive.object epId =>
    split at h
    · cases h
    exact receiveResolvedArm_readyKeptStage ctx decoded tid executingCore gate epId st st' P h
  case none.call.object epId =>
    split at h
    · rename_i hCall
      cases h
      exact (runQueueStage_of_pair_eq
        (endpointCallCrossCoreDispatchChecked_readyKeptStage _ _ _ _ _ _ P) hCall).trans
        (runQueueStage_of_pair_eq
          (endpointCallCrossCoreDispatchChecked_runQueueEntryStage _ _ _ _ _ _ P) hCall).1
        (.of_stage (stageWokenDelivery_runQueueStage _ _ _))
    · cases h
  case none.reply.replyCap rid =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    exact replyTransferOnCoreChecked_readyKeptStage P.dequeued h
  case none.cspaceMint.object cnodeId =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    all_goals
      unfold cspaceMintChecked at h
      dsimp only at h
      split at h
      · refine readyKeptStage.of_stage ?_
        exact cspaceMintWithCdt_runQueueStage h
      · cases h
  case none.cspaceCopy.object cnodeId =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    unfold cspaceCopyChecked at h
    dsimp only at h
    split at h
    · refine readyKeptStage.of_stage ?_
      exact cspaceCopy_runQueueStage h
    · cases h
  case none.cspaceMove.object cnodeId =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    unfold cspaceMoveChecked at h
    dsimp only at h
    split at h
    · refine readyKeptStage.of_stage ?_
      exact cspaceMove_runQueueStage h
    · cases h
  case none.serviceRegister.serviceRegistry _ =>
    repeat' split at h
    all_goals first | (cases h; done) | skip
    replace h := serviceEndpointArm_ok h
    obtain ⟨_, epId, -, h⟩ := h
    try dsimp only at h
    unfold registerServiceChecked at h
    split at h
    · refine readyKeptStage.of_stage ?_
      exact registerService_runQueueStage h
    · cases h
  case none.notificationSignal.object notifId =>
    try dsimp only at h
    split at h
    · rename_i hSig
      cases h
      exact .of_stage (runQueueStage_of_pair_eq
        (notificationSignalBoundCrossCoreDispatchChecked_runQueueStage _ _ _ _ _ _ P.ntfnHeads
          P.blocked) hSig)
    · cases h
  case none.notificationWait.object notifId =>
    split at h
    · cases h; exact .of_stage (writeReturnFrameToTcb_runQueueStage _ _ _)
    unfold completeSignalArm at h
    split at h
    · rename_i hW
      cases h
      exact (runQueueStage_of_pair_eq
        (notificationWaitCrossCoreDispatchChecked_readyKeptStage _ _ _ _ _ P) hW).trans
        (runQueueStage_of_pair_eq
          (notificationWaitCrossCoreDispatchChecked_runQueueEntryStage _ _ _ _ _ P) hW).1
        (.of_stage ((writeReturnFrameToTcb_runQueueStage _ _ _).trans
          (maybeDonateSchedContext_runQueueStage _ _ _)))
    · rename_i hW
      cases h
      -- seL4's `maybeReturnSchedContext` after the block: seL4's writes and
      -- the purge block no thread.
      have E := runQueueStage_of_pair_eq
        (notificationWaitCrossCoreDispatchChecked_runQueueEntryStage _ _ _ _ _ P) hW
      exact (runQueueStage_of_pair_eq
        (notificationWaitCrossCoreDispatchChecked_readyKeptStage _ _ _ _ _ P) hW).trans E.1
        (fun hI1 hR1 => maybeReturnSchedContext_readyKeptStage _ _ hI1 hR1)
    · cases h
  case none.replyRecv.object epId =>
    split at h
    · cases h
    -- WS-SX SX6.1: an extra capability that does not look up skips the reply,
    -- and the receive runs alone
    split at h
    · exact receiveResolvedArm_readyKeptStage ctx decoded tid executingCore gate epId st st' P h
    -- the reply's resolution: refused, a reply with no caller (the receive
    -- runs, as on a skipped reply), or a caller to answer
    split at h
    · cases h
    · exact receiveResolvedArm_readyKeptStage ctx decoded tid executingCore gate epId st st' P h
    repeat' split at h
    -- WS-SX SX33: a refused reply runs the receive alone, as the skip does
    all_goals first | (cases h; done) | (exact receiveResolvedArm_readyKeptStage ctx decoded tid executingCore gate epId st st' P h) | skip
    · exact replyRecvCompletesSignalArm_readyKeptStage P.objInv P.dequeued h
    rename_i summ stR hRR
    cases h
    replace hRR := (replyRecvTransferOnCore_ok hRR).2
    exact (endpointReplyRecvOnCore_readyKeptStage P.objInv P.refined P.dequeued P.queueHeads
      P.current P.notIdle hRR).trans (endpointReplyRecvOnCore_runQueueEntryStage P.objInv
        P.refined P.dequeued P.queueHeads P.current P.notIdle hRR).1
      (.of_stage (stageDeliveredMessage_runQueueStage _ _ _))
  case none.declassify.auditTrail code =>
    split at h
    · cases h
    unfold declassifyObjectFromCore at h
    repeat' split at h
    all_goals first | (cases h; done) | skip
    rw [(authorizeDeclassificationOnCore_frame _ _ _ _ _ _ _ _ _ h).1]
    refine readyKeptStage.of_stage ?_
    exact SystemState.RunQueueStage.of_frame rfl rfl rfl
  case none.declassifySignal.auditTrail code =>
    split at h
    · cases h
    try dsimp only at h
    split at h
    · rename_i hSig
      cases h
      exact .of_stage (runQueueStage_of_pair_eq
        (notificationSignalDeclassifiedCrossCoreDispatch_runQueueStage _ _ _ _ _ _ P.ntfnHeads
          P.blocked) hSig)
    · cases h

/-- **The checked syscall dispatch keeps every ready thread other than the
caller ready**: the yield moves no thread's IPC state, the capability
resolution is a read, the routed arm keeps every thread but the caller ready,
and the taint pass writes the taint table and the taint words alone. -/
theorem dispatchSyscallChecked_readyKeptStage (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (st st' : SystemState)
    (P : SyscallArmPremises st executingCore tid)
    (h : dispatchSyscallChecked ctx decoded tid executingCore st = .ok ((), st')) :
    readyKeptStage (· = tid) st st' := by
  unfold dispatchSyscallChecked at h
  split at h
  · cases h
  by_cases hY : decoded.syscallId = .yield
  · simp only [hY, ↓reduceIte, dispatchYield] at h
    split at h
    · cases h
    · rename_i hYieldOk
      cases h
      exact yieldOnCore_readyKeptStage hYieldOk (P.placeable executingCore)
  simp only [hY, ↓reduceIte] at h
  split at h <;> try (cases h; done)
  split at h
  · cases h
  rename_i stPost hD
  cases h
  suffices hP : SystemState.RunQueueEntryStageOn (SystemState.currentObjOn st executingCore)
      st stPost ∧ readyKeptStage (· = tid) st stPost from
    readyKeptStage.trans_links hP.1.1.links hP.2 (readyKeptStage.of_stage
      (SystemState.RunQueueStage.of_objectsAgreeOffTaint
        (checkedArmTaint_objectsAgreeOffTaint _) checkedArmTaint_invExt
        (by rw [checkedArmTaint_scheduler]) (by rw [checkedArmTaint_scheduler])
        (by rw [checkedArmTaint_scheduler]) (by rw [checkedArmTaint_scheduler])))
  obtain ⟨-, cap, -, -, -, hD⟩ := dispatchSyscallArmChecked_ok hD
  exact ⟨dispatchWithCapChecked_runQueueEntryStageOn ctx decoded tid executingCore _ cap _
    stPost P hD,
    dispatchWithCapChecked_readyKeptStage ctx decoded tid executingCore _ cap _ stPost P hD⟩

/-! ### The syscall entry -/

/-- **The checked syscall entry keeps every ready thread other than the core's
current thread ready**: the register and decode reads, the IPC-buffer fill
writing one core's TLB, and the dispatch, which blocks at most its caller. -/
theorem syscallEntryChecked_readyKeptStage {ctx : LabelingContext}
    {layout : SeLe4n.SyscallRegisterLayout} {e : CoreId} {regCount : Nat}
    {st st' : SystemState}
    (E : EntryPremises st) (hReady : st.retypeReady)
    (hNI : ∀ tid, st.scheduler.currentOnCore e = some tid → isIdleThreadId tid = false)
    (h : syscallEntryChecked ctx layout e regCount st = .ok ((), st')) :
    readyKeptStage (fun t => st.scheduler.currentOnCore e = some t) st st' := by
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
  have hF := SystemState.RunQueueStage.of_frame (st := st)
    (st' := st) rfl rfl rfl
  refine readyKeptStage.mono (S := (· = tid)) (fun x hx => hx ▸ hCur) ?_
  exact readyKeptStage.trans hF.entry.1 (.of_stage hF)
    (dispatchSyscallChecked_readyKeptStage ctx decoded tid e _ st'
      ((E.of_ipcFrame hF (IpcFrame.of_frame rfl fun _ => rfl)).arm hCur (hNI tid hCur) hReady) h)

/-- **The ABI dispatch keeps every ready thread other than the core's current
thread ready**: the argument spill writes the caller's registers, then the
checked entry, the capability-fault delivery suspending the caller, or a
refusal record. -/
theorem syscallDispatchFromAbi_readyKeptStage {ctx : LabelingContext} {e : CoreId}
    {syscallId : UInt32} {x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64}
    {st st' : SystemState} {outcome : Architecture.SyscallOutcome}
    (E : EntryPremises st) (hReady : st.retypeReady)
    (h : Platform.FFI.syscallDispatchFromAbi ctx e syscallId x0 x1 x2 x3 x4 x5
      x6 elr spsr spEl0 x30 st = .ok (outcome, st')) :
    readyKeptStage (fun t => st.scheduler.currentOnCore e = some t) st st' := by
  unfold Platform.FFI.syscallDispatchFromAbi at h
  split at h
  · cases h; exact readyKeptStage.refl _
  rename_i tid hCur
  split at h
  · cases h; exact readyKeptStage.refl _
  rename_i hIdle
  have hNI : isIdleThreadId tid = false := by simpa using hIdle
  have hW : SystemState.RunQueueStage st
      (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) := by
    unfold Platform.FFI.writeFfiRegistersToTcb
    exact SystemState.RunQueueStage.updateTcb _ _ (fun _ _ => rfl)
  have E1 : EntryPremises (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) :=
    E.of_ipcFrame hW (by
      unfold Platform.FFI.writeFfiRegistersToTcb
      exact IpcFrame.updateTcb _ _ fun _ => rfl)
  have hCur1 : (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6).scheduler.currentOnCore e
      = some tid := by rw [Platform.FFI.writeFfiRegistersToTcb_scheduler]; exact hCur
  refine readyKeptStage.mono (S := (· = tid)) (fun x hx => hx ▸ hCur) ?_
  dsimp only at h
  split at h
  · -- WS-SX SX4: a refused receive hands back its busy reply's cancel, which
    -- blocks no thread and keeps the endpoint heads blocked.  WS-SX SX34: a
    -- reply-receive's stopped state blocks none but the caller, and raises a
    -- capability fault only where it stopped where it started
    -- (`cancelReceiveBusyReply_cases_of_fault`).
    rename_i ke hE
    have hC : SystemState.RunQueueEntryStage
          (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
          (cancelReceiveBusyReply ctx e
            (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) ∧
        readyKeptStage (· = tid)
          (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
          (cancelReceiveBusyReply ctx e
            (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) := by
      rcases cancelReceiveBusyReply_cases_holder ctx e
          (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) with
        hEq | ⟨_, hd, -, -, hEq⟩ | hA | hB
      · rw [hEq]; exact ⟨(SystemState.RunQueueStage.refl _).entry, .refl _⟩
      · rw [hEq]
        exact ⟨cancelReplyHolder_runQueueEntryStage _ hd e, cancelReplyHolder_readyKeptStage _ hd e⟩
      · obtain ⟨t, _, _, _, _, _, _, _, _, _, hCt, -, -, hEq⟩ := hA.stopped
        rw [hCur1] at hCt
        cases hCt
        rw [hEq]
        refine replyRecvEntryRefusalTaint_induct
          (fun x => SystemState.RunQueueEntryStage
              (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) x ∧
            readyKeptStage (· = tid)
              (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) x)
          (fun _ _ x hx =>
            have hS := SystemState.RunQueueStage.of_objectsAgreeOffTaint
              (applySyscallTaint_objectsAgreeOffTaint _ _ _)
              applySyscallTaint_invExt (by rw [applySyscallTaint_scheduler])
              (by rw [applySyscallTaint_scheduler]) (by rw [applySyscallTaint_scheduler])
              (by rw [applySyscallTaint_scheduler])
            ⟨SystemState.RunQueueEntryStage.trans hx.1 hS.entry,
              readyKeptStage.trans_links hx.1.1.links hx.2 (readyKeptStage.of_stage hS)⟩) ?_
        exact ⟨replyRecvTransferStoppedState_runQueueEntryStage E1.objInv E1.refined E1.dequeued
            E1.queueHeads hCur1 hNI,
          replyRecvTransferStoppedState_readyKeptStage E1.objInv E1.refined E1.dequeued
            E1.queueHeads hCur1 hNI⟩
      · -- WS-SX SX36.1: the after-reply stop blocks no thread but the receiver
        obtain ⟨t, -, decoded', gate, rid, prev, badge, grant, -, hCt, -, -, -, -, hEq⟩ := hB
        rw [hCur1] at hCt
        cases hCt
        rw [hEq]
        refine replyRecvAfterReplyRefusalTaint_induct
          (fun x => SystemState.RunQueueEntryStage
              (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) x ∧
            readyKeptStage (· = tid)
              (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) x)
          (fun _ _ x hx =>
            have hS := SystemState.RunQueueStage.of_objectsAgreeOffTaint
              (applySyscallTaint_objectsAgreeOffTaint _ _ _)
              applySyscallTaint_invExt (by rw [applySyscallTaint_scheduler])
              (by rw [applySyscallTaint_scheduler]) (by rw [applySyscallTaint_scheduler])
              (by rw [applySyscallTaint_scheduler])
            ⟨SystemState.RunQueueEntryStage.trans hx.1 hS.entry,
              readyKeptStage.trans_links hx.1.1.links hx.2 (readyKeptStage.of_stage hS)⟩) ?_
        rcases replyRecvAnsweringThenR_stoppedState_cases ctx (replyRecvReceiveEndpoint ctx gate tid)
            decoded' tid e rid prev badge grant _ with h0 | ⟨st1, hR, h1⟩ | h2
        · rw [h0]; exact ⟨(SystemState.RunQueueStage.refl _).entry, .refl _⟩
        · rw [h1]
          exact ⟨replyTransferOnCoreChecked_runQueueEntryStage E1.objInv E1.dequeued hR,
            replyTransferOnCoreChecked_readyKeptStage E1.dequeued hR⟩
        · rw [h2]
          exact ⟨replyRecvTransferThenStoppedState_runQueueEntryStage E1.objInv E1.refined
              E1.dequeued E1.queueHeads hCur1 hNI,
            replyRecvTransferThenStoppedState_readyKeptStage E1.objInv E1.refined E1.dequeued
              E1.queueHeads hCur1 hNI⟩
    have hFF : ∀ f, Platform.FFI.syscallCapFaultAt ctx SeLe4n.arm64DefaultLayout
          (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
          (cancelReceiveBusyReply ctx e
            (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid ke =
          some f →
        queueHeadBlockedConsistent (cancelReceiveBusyReply ctx e
            (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) ∧
        (cancelReceiveBusyReply ctx e
            (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)).scheduler.currentOnCore e
          = some tid := by
      intro f hF
      rcases cancelReceiveBusyReply_cases_of_fault E1.objInv hCur1 hE hF with
        hEq | ⟨_, hd, -, -, hEq⟩ | hB
      · rw [hEq]; exact ⟨E1.queueHeads, hCur1⟩
      · rw [hEq]
        exact ⟨cancelReplyHolder_queueHeadBlockedConsistent _ hd e E1.objInv E1.queueHeadCancelFacts,
          by rw [cancelReplyHolder_currentOnCore]; exact hCur1⟩
      · -- WS-SX SX36.1: the after-reply fault fires on the entry state, on the
        -- state the signal arm's reply left, or on the nothing-received state
        rcases hB.fault_stop E1.objInv hCur1 hE hF with ⟨s0, hTS, hS | ⟨prev, mi, regs, msg, grant,
            st1, hR, hS⟩ | ⟨rid, prev, label, msg, grant, st1, popped, st1p, sgi, ret?, xs, hR, hPop,
            hX, hS⟩⟩ <;>
          refine hTS (fun x => queueHeadBlockedConsistent x ∧ x.scheduler.currentOnCore e = some tid)
            (fun _ _ x hx => ⟨queueHeadBlockedConsistent_of_readViewAgreement
              (ipcReadViewAgreement.of_objectsAgreeOffTaint
                (applySyscallTaint_objectsAgreeOffTaint _ _ _)) hx.1,
              by rw [applySyscallTaint_scheduler]; exact hx.2⟩) ?_ <;>
          rw [hS]
        · exact ⟨E1.queueHeads, hCur1⟩
        · obtain ⟨tcb0, hT0, hRun, -⟩ := E1.dequeued.runnable hCur1
          refine ⟨(replyTransferOnCoreChecked_receiveLegFacts E1.objInv E1.queueHeads
            (fun x hx => by rw [hT0] at hx; cases hx; exact hRun) hR).1, ?_⟩
          -- The signal arm's reply keeps the executing core's current thread: the
          -- answered caller waits for its reply, so it is not that ready thread.
          have hNe : prev ≠ tid := by
            rintro rfl
            have hA := replyRecvCallerAwaitsReply_of_replyTransferOnCoreChecked_ok hR
            unfold replyRecvCallerAwaitsReply lookupTcb at hA
            cases hRes : prev.isReserved <;> simp [hRes, hT0, hRun] at hA
          exact replyTransferOnCoreChecked_keep_currentOnCore E1.objInv hR hCur1 hNe
        · exact replyRecvNothingReceivedAfterReply_entryFacts E1.objInv E1.queueHeads E1.dequeued
            hCur1 hR hPop hX
    obtain ⟨hS, hK⟩ := hC
    obtain ⟨hIR, hRR⟩ := hS.1.links E1.objInv E1.refined
    have hDR := hS.2 E1.objInv E1.refined hRR E1.dequeued
    have hKW := readyKeptStage.trans hW.entry.1 (.of_stage hW) hK
    generalize cancelReceiveBusyReply ctx e
      (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) = stR
      at h hS hK hKW hFF hIR hRR hDR
    have hL := hW.entry.1.trans hS.1
    split at h
    · split at h
      · -- a dropped fault: the refusal's state and its ledger record
        cases h
        obtain ⟨L, hLd⟩ := Platform.FFI.recordDroppedFault_frame ctx e _ tid x0 _ stR
        rw [hLd]
        exact readyKeptStage.trans hL hKW (.of_stage ((SystemState.RunQueueStage.of_frame
          rfl rfl rfl rfl (hS := rfl) (hRes := rfl) :
            SystemState.RunQueueStage stR { stR with declassificationRefusals := L })))
      · rename_i fault hF _
        obtain ⟨hQR, hCurR⟩ := hFF fault hF
        cases h
        unfold Platform.FFI.deliverSyscallCapFault
        have hW2 := writeFaultRegistersToTcb_runQueueStage stR tid
          (Platform.FFI.syscallWindow syscallId x0 x1 x2 x3 x4 x5 x6 spEl0 x30)
        obtain ⟨hI2, hR2⟩ := hW2.1.links hIR hRR
        have hD2 : SystemState.currentDequeuedUnique _ := hW2.2.1 none hIR hRR hR2 hDR
        have hQ2 : queueHeadBlockedConsistent (writeFaultRegistersToTcb stR tid
            (Platform.FFI.syscallWindow syscallId x0 x1 x2 x3 x4 x5 x6 spEl0 x30)) := by
          unfold writeFaultRegistersToTcb
          exact queueHeadBlockedConsistent_updateTcb_of_ipcState_eq _ _ _ hIR (fun _ => rfl) hQR
        have hCur2 : (writeFaultRegistersToTcb stR tid
            (Platform.FFI.syscallWindow syscallId x0 x1 x2 x3 x4 x5 x6 spEl0 x30)).scheduler.currentOnCore e
            = some tid := by rw [writeFaultRegistersToTcb_scheduler]; exact hCurR
        exact readyKeptStage.trans hL hKW (readyKeptStage.trans hW2.1 (.of_stage hW2)
          (faultDeliverOnCoreChecked_readyKeptStage _ _ tid _ _ e (endpointHeadsWakeable_of hD2 hQ2)
            hCur2 hNI (hD2.runnable hCur2).activeAt))
    · split at h
      · cases h
        exact readyKeptStage.trans hL hKW (.of_stage (SystemState.RunQueueStage.of_frame
          ((Platform.FFI.recordSyscallRefusal_objects_eq _ _ _ _ _ _ _).trans
            (Architecture.recordErrorOverflow_objects _ _ _))
          (by rw [Platform.FFI.recordSyscallRefusal_scheduler_eq, Architecture.recordErrorOverflow_scheduler])
          (by rw [Platform.FFI.recordSyscallRefusal_scheduler_eq, Architecture.recordErrorOverflow_scheduler])
          (by rw [Platform.FFI.recordSyscallRefusal_scheduler_eq, Architecture.recordErrorOverflow_scheduler])
          (hS := by rw [Platform.FFI.recordSyscallRefusal_scheduler_eq, Architecture.recordErrorOverflow_scheduler])
          (hRes := by
            unfold Platform.FFI.recordSyscallRefusal Architecture.recordErrorOverflow
            split <;> (try split) <;> (try split) <;> rfl)))
      · cases h
        exact readyKeptStage.trans hL hKW (.of_stage (SystemState.RunQueueStage.of_frame
          (Platform.FFI.recordSyscallRefusal_objects_eq _ _ _ _ _ _ _)
          (by rw [Platform.FFI.recordSyscallRefusal_scheduler_eq])
          (by rw [Platform.FFI.recordSyscallRefusal_scheduler_eq])
          (by rw [Platform.FFI.recordSyscallRefusal_scheduler_eq])
          (hS := by rw [Platform.FFI.recordSyscallRefusal_scheduler_eq])
          (hRes := by
            unfold Platform.FFI.recordSyscallRefusal
            split <;> (try split) <;> rfl)))
  · rename_i hE
    cases h
    refine readyKeptStage.trans hW.entry.1 (.of_stage hW)
      (readyKeptStage.mono (fun x hx => ?_) (syscallEntryChecked_readyKeptStage E1
        (retypeReady_writeFfiRegistersToTcb tid syscallId x0 x1 x2 x3 x4 x5 x6 hReady)
        (fun t ht => by rw [hCur1] at ht; cases ht; exact hNI) hE))
    rw [hCur1] at hx; cases hx; rfl

/-- WS-ZA ZA6.20: **the syscall entry keeps a thread blocked in IPC resident on
no core.**  The trap-frame save and the IPC-buffer words block no thread; every
dispatch arm blocks at most the caller, the executing core's current thread
(`syscallDispatchFromAbi_readyKeptStage`); the caller's return staging and the
local scheduling point block none; and the caller is resident on no other core
(`currentNotResidentElsewhere`).  The dispatch's coverage reads its premises at
the state the dispatch runs from, as the sister carry's does
(`syscallDispatchEntryState_preserves_currentNotResidentElsewhere`). -/
theorem syscallDispatchEntryState_preserves_blockedNotResident (ctx : LabelingContext)
    (e : CoreId) (trapped : Architecture.InFlightContext)
    (frame : Option Architecture.InFlightContext) (bytes : ByteArray) (n : Nat)
    (st : SystemState) (E : EntryPremises st) (hReady : st.retypeReady)
    (hInv0 : st.objects.invExt) (hR0 : st.runQueueRefined) (hD0 : st.currentDequeuedUnique)
    (hB : finalisingDeleteBundle (Architecture.IpcBufferRead.syncUserWords
      (Architecture.saveCapturedSyscallFrame st e frame) bytes n))
    (hPlaced : placedThreadsHaveTcbs (Architecture.IpcBufferRead.syncUserWords
      (Architecture.saveCapturedSyscallFrame st e frame) bytes n))
    (hAwayCur : ∀ t, (Architecture.IpcBufferRead.syncUserWords
        (Architecture.saveCapturedSyscallFrame st e frame) bytes n).scheduler.currentOnCore e = some t →
      ∀ c, (Architecture.IpcBufferRead.syncUserWords
        (Architecture.saveCapturedSyscallFrame st e frame) bytes n).queuedOn c t = false)
    (hC : st.currentNotResidentElsewhere) (hBNR : st.blockedNotResident) :
    (Architecture.IpcBufferRead.clearUserWords
      (syscallDispatchCrossCoreBracketedStepWords ctx e trapped
        (Architecture.IpcBufferRead.syncUserWords
          (Architecture.saveCapturedSyscallFrame st e frame) bytes n)).2
      ).blockedNotResident := by
  refine BlockedNotResident.of_frame (X := (syscallDispatchCrossCoreStep ctx e trapped.syscallId
    trapped.x0 trapped.x1 trapped.x2 trapped.x3 trapped.x4 trapped.x5 trapped.x6 trapped.pc
    trapped.pstate trapped.sp trapped.x30
    (Architecture.IpcBufferRead.syncUserWords (Architecture.saveCapturedSyscallFrame st e frame)
      bytes n)).2) ?_
    (fun d tid hR => by
      have hM := syncUserWords_residentCode (syscallDispatchCrossCoreStep ctx e trapped.syscallId
        trapped.x0 trapped.x1 trapped.x2 trapped.x3 trapped.x4 trapped.x5 trapped.x6 trapped.pc
        trapped.pstate trapped.sp trapped.x30 (Architecture.IpcBufferRead.syncUserWords
          (Architecture.saveCapturedSyscallFrame st e frame) bytes n)).2 ByteArray.empty 0
      simp only [MachineState.residentOnCore] at hR ⊢; rw [← hM]; exact hR)
    (fun tid t' hT => ⟨t', by
      have hO := Architecture.IpcBufferRead.syncUserWords_objects (syscallDispatchCrossCoreStep
        ctx e trapped.syscallId
        trapped.x0 trapped.x1 trapped.x2 trapped.x3 trapped.x4 trapped.x5 trapped.x6 trapped.pc
        trapped.pstate trapped.sp trapped.x30 (Architecture.IpcBufferRead.syncUserWords
          (Architecture.saveCapturedSyscallFrame st e frame) bytes n)).2 ByteArray.empty 0
      unfold SystemState.getTcb? at hT ⊢
      rw [← hO]; exact hT, rfl⟩)
  have hS := (saveCapturedSyscallFrame_runQueueStage st e frame).trans
    (SystemState.RunQueueStage.of_frame (Architecture.IpcBufferRead.syncUserWords_objects _ _ _)
      (by rw [Architecture.IpcBufferRead.syncUserWords_scheduler])
      (by rw [Architecture.IpcBufferRead.syncUserWords_scheduler])
      (by rw [Architecture.IpcBufferRead.syncUserWords_scheduler])
      (hS := by rw [Architecture.IpcBufferRead.syncUserWords_scheduler])
      (hRes := by unfold Architecture.IpcBufferRead.syncUserWords; split <;> rfl)
      (st' := Architecture.IpcBufferRead.syncUserWords
        (Architecture.saveCapturedSyscallFrame st e frame) bytes n))
  have hF := (saveCapturedSyscallFrame_ipcFrame st e frame).trans
    (IpcFrame.of_frame (Architecture.IpcBufferRead.syncUserWords_objects
        (Architecture.saveCapturedSyscallFrame st e frame) bytes n)
      fun _ => by rw [Architecture.IpcBufferRead.syncUserWords_scheduler])
  have ES := E.of_ipcFrame hS hF
  obtain ⟨hInvS, hRS⟩ := hS.1.links hInv0 hR0
  have hS0 : (Architecture.IpcBufferRead.syncUserWords
      (Architecture.saveCapturedSyscallFrame st e frame) bytes n).scheduler = st.scheduler := by
    rw [Architecture.IpcBufferRead.syncUserWords_scheduler, saveCapturedSyscallFrame_scheduler]
  have hM0 : (Architecture.IpcBufferRead.syncUserWords
      (Architecture.saveCapturedSyscallFrame st e frame) bytes n).machine.residentCode =
        st.machine.residentCode := by
    rw [syncUserWords_residentCode, saveCapturedSyscallFrame_residentCode]
  obtain ⟨outcome, st', hD⟩ := Platform.FFI.syscallDispatchFromAbi_total ctx e trapped.syscallId
    trapped.x0 trapped.x1 trapped.x2 trapped.x3 trapped.x4 trapped.x5 trapped.x6 trapped.pc
    trapped.pstate trapped.sp trapped.x30
    (Architecture.IpcBufferRead.syncUserWords (Architecture.saveCapturedSyscallFrame st e frame) bytes n)
  rw [syscallDispatchCrossCoreStep_of_ok hD]
  have A := syscallDispatchFromAbi_runQueueEntryStage ES (retypeReady_syscallEntrySynced e frame bytes n hReady) hD
  have B := (stageCallerReturnFor_runQueueStage ((Architecture.IpcBufferRead.syncUserWords
    (Architecture.saveCapturedSyscallFrame st e frame) bytes n).scheduler.currentOnCore e)
    st' e outcome)
  have B2 := dropReturnedContextCaller_runQueueStage
    (contextReturnableAtEntry (syscallNumberIsReplyRecv trapped.syscallId) (Architecture.IpcBufferRead.syncUserWords
    (Architecture.saveCapturedSyscallFrame st e frame) bytes n)
      ((Architecture.IpcBufferRead.syncUserWords
    (Architecture.saveCapturedSyscallFrame st e frame) bytes n).scheduler.currentOnCore e))
    ((Architecture.IpcBufferRead.syncUserWords
    (Architecture.saveCapturedSyscallFrame st e frame) bytes n).scheduler.currentOnCore e)
    (Architecture.stageCallerReturnFor ((Architecture.IpcBufferRead.syncUserWords
    (Architecture.saveCapturedSyscallFrame st e frame) bytes n).scheduler.currentOnCore e)
      st' e outcome) e
  have ABC := A.trans (((B.entry.trans B2.entry).trans (scheduleLocalSuccessorFrom_runQueueEntryStage
    ((Architecture.IpcBufferRead.syncUserWords (Architecture.saveCapturedSyscallFrame st e frame)
      bytes n).scheduler.currentOnCore e) _ e)).toOn _)
  have Full := (hS.entry.toOn _).trans (ABC.trans
    ((settleThenActivateOnCore_runQueueEntryStage _ e).toOn _))
  obtain ⟨hInvM, hRM⟩ := ABC.1.links hInvS hRS
  obtain ⟨hDc, hDInv⟩ := syscallDispatchFromAbi_stepCovers hInvS hB hPlaced (retypeReady_syscallEntrySynced e frame bytes n hReady) hAwayCur hD
  obtain ⟨hStage, hStageInv⟩ := stageCallerReturnFor_stepCovers e
    ((Architecture.IpcBufferRead.syncUserWords (Architecture.saveCapturedSyscallFrame st e frame)
      bytes n).scheduler.currentOnCore e) st' outcome hDInv
  obtain ⟨hDrop, hDropInv⟩ := dropReturnedContextCaller_stepCovers e
    (contextReturnableAtEntry (syscallNumberIsReplyRecv trapped.syscallId) (Architecture.IpcBufferRead.syncUserWords
    (Architecture.saveCapturedSyscallFrame st e frame) bytes n)
      ((Architecture.IpcBufferRead.syncUserWords
    (Architecture.saveCapturedSyscallFrame st e frame) bytes n).scheduler.currentOnCore e))
    ((Architecture.IpcBufferRead.syncUserWords
    (Architecture.saveCapturedSyscallFrame st e frame) bytes n).scheduler.currentOnCore e) _ hStageInv
  have hCov := stepCovers_trans (stepCovers_trans (stepCovers_trans hDc hStage) hDrop)
    (scheduleLocalSuccessorFrom_stepCovers e
      ((Architecture.IpcBufferRead.syncUserWords (Architecture.saveCapturedSyscallFrame st e frame)
        bytes n).scheduler.currentOnCore e) _ hDropInv)
  have r : readyKeptStage (fun t => (Architecture.IpcBufferRead.syncUserWords
      (Architecture.saveCapturedSyscallFrame st e frame) bytes n).scheduler.currentOnCore e = some t)
      _ _ :=
    (syscallDispatchFromAbi_readyKeptStage ES (retypeReady_syscallEntrySynced e frame bytes n hReady) hD).trans_links A.1.links
      ((readyKeptStage.of_stage B).trans B.entry.1 ((readyKeptStage.of_stage B2).trans B2.entry.1
        fun hI hR => .of_stateMono (scheduleLocalSuccessorFrom_stateMono
          ((Architecture.IpcBufferRead.syncUserWords
            (Architecture.saveCapturedSyscallFrame st e frame) bytes n).scheduler.currentOnCore e)
          _ e hI hR)))
  refine BlockedNotResident.clearLedgers' ?_
  exact settleThenActivateOnCore_blockedNotResident hBNR hC hInvM hRM
    (residentKeptOffCore_trans (residentKeptOffCore_of_eq hM0) hCov.residentKept)
    ((readyKeptExcept.of_stateMono (hS.2.2 hInv0 hR0)).trans
      (fun t hn => r hInvS hRS t fun hc => hn (by rwa [hS0] at hc)))
    (Full.2 hInv0 hR0 (Full.1.links hInv0 hR0).2 hD0)

end SeLe4n.Kernel
