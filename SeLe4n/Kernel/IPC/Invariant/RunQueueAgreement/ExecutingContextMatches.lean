/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.ExecutingBankDispatch

/-!
# The executing core's bank match after a syscall

The syscall entry's save makes the executing core's bank its current thread's
context (`syscallEntrySaved_contextMatchesCurrentOnCore`), and the argument
spill keeps it (`syscallEntrySpill_contextMatchesCurrentOnCore_iff`).  From
there:

* the dispatch keeps the agreement `bankAgree` for the caller
  (`syscallEntryChecked_bankAgree`), so the commit's staging of a returning
  caller makes it the match again, and a caller that does not return is current
  nowhere (`blockedCurrentNowhere`), so the agreement is the match;
* a delivered capability fault vacates the core, and a refusal writes no
  object, slot or bank;
* the commit tail's scheduling point, residency settle and activation keep the
  match.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- **A step that covers the other cores and writes no saved register another
core held keeps the executing core's bank match**: a thread current on the
executing core after the step was current there before, so no other core held
it, so its saved registers are kept, and so is the executing core's bank. -/
theorem contextMatchesCurrentOnCore_of_stepCovers_writtenFree {e : CoreId} {s0 s : SystemState}
    (hS : stepCovers (otherCore e) s0 s) (hW : savedRegsWrittenFree (otherCore e) s0 s0 s)
    (hM : contextMatchesCurrentOnCore s0 e) : contextMatchesCurrentOnCore s e := by
  cases hP : s.scheduler.currentOnCore e with
  | none => unfold contextMatchesCurrentOnCore; rw [hP]; trivial
  | some t =>
    have hT := hS.currentKept e (ne_otherCore e) t hP
    refine contextMatchesCurrentOnCore_of_savedRegs hP hT ?_ (hS.banksKept e (ne_otherCore e)) hM
    rcases hW t with x | x
    · exact x
    · exact absurd hT (x e (ne_otherCore e)).1

/-- **A refused reply-receive keeps the executing core's bank match** (WS-SX
SX34): every leg it ran before it stopped covers the other cores, and it writes
only the answered caller's saved registers and the send queue's head's, which
no other core held. -/
theorem replyRecvTransferStoppedState_contextMatchesCurrentOnCore {epId : SeLe4n.ObjId}
    {tid : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {label : Nat}
    {msg : IpcMessage} {grant : Bool} {e : CoreId} {st : SystemState}
    (hD : st.currentDequeuedUnique) (hQ : queueHeadBlockedConsistent st)
    (hRT : st.residentsHaveTcbs) (hBNR : st.blockedNotResident)
    (hInv : st.objects.invExt) (hM : contextMatchesCurrentOnCore st e) :
    contextMatchesCurrentOnCore
      (replyRecvTransferStoppedState epId tid rid prevCaller label msg grant e st) e :=
  contextMatchesCurrentOnCore_of_stepCovers_writtenFree
    (replyRecvTransferStoppedState_stepCovers (otherCore e) hInv).1
    (replyRecvTransferStoppedState_savedRegsWrittenFree hD hQ hRT hBNR hInv).1 hM

/-- WS-ZA ZA6.28: **the syscall dispatch leaves the executing core's bank
matching after the commit's staging**: from a match before the dispatch and
after the argument spill, each of the dispatch's arms keeps it (see the module
docstring). -/
theorem syscallDispatchFromAbi_stagedContextMatches {ctx : LabelingContext} {e : CoreId}
    {syscallId : UInt32} {x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64}
    {st st' : SystemState} {outcome : Architecture.SyscallOutcome}
    (E : EntryPremises st) (hReady : st.retypeReady) (hRT : st.residentsHaveTcbs)
    (hB : finalisingDeleteBundle st) (hBNR : st.blockedNotResident) (hYA : st.yieldLinksAgree)
    (hYN : st.yieldLinkedNotResident) (hPlaced : placedThreadsHaveTcbs st)
    (hAwayCur : ∀ t, st.scheduler.currentOnCore e = some t → ∀ c, st.queuedOn c t = false)
    (hM : contextMatchesCurrentOnCore st e)
    (hSpill : ∀ tid, st.scheduler.currentOnCore e = some tid → contextMatchesCurrentOnCore
      (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) e)
    (h : Platform.FFI.syscallDispatchFromAbi ctx e syscallId x0 x1 x2 x3 x4 x5
      x6 elr spsr spEl0 x30 st = .ok (outcome, st')) :
    contextMatchesCurrentOnCore
      (Architecture.stageCallerReturnFor (st.scheduler.currentOnCore e) st' e outcome) e := by
  have hInv := E.objInv
  obtain ⟨hC, hDInv⟩ := syscallDispatchFromAbi_stepCovers hInv hB hPlaced hReady hAwayCur h
  have A := syscallDispatchFromAbi_runQueueEntryStage E hReady h
  have hDU := A.2 E.objInv E.refined (A.1.links E.objInv E.refined).2 E.dequeued
  unfold Platform.FFI.syscallDispatchFromAbi at h
  split at h
  · cases h; exact contextMatchesCurrentOnCore_stageCallerReturnFor _ _ hInv hM
  rename_i tid hCur
  rw [hCur]
  split at h
  · cases h; exact contextMatchesCurrentOnCore_stageCallerReturnFor _ _ hInv hM
  rename_i hIdle
  have hNI : isIdleThreadId tid = false := by simpa using hIdle
  have hSp := hSpill tid hCur
  have hEq := Platform.FFI.writeFfiRegistersToTcb_eq_updateTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6
  have iW : (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6).objects.invExt
    := by rw [hEq]; exact SystemState.updateTcb_preserves_objects_invExt _ _ _ hInv
  dsimp only at h
  split at h
  · -- WS-SX SX4: a receive's refusal hands back its busy reply's cancel, which
    -- writes the holder alone, never the executing core's current thread, and
    -- no bank of this core.
    have hS : SystemState.RunQueueStage st
        (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) := by
      rw [hEq]; exact SystemState.RunQueueStage.updateTcb _ _ (fun _ _ => rfl)
    have E1 := E.of_ipcFrame hS (by rw [hEq]; exact IpcFrame.updateTcb _ _ fun _ => rfl)
    have hBNR1 : (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6
        ).blockedNotResident := by
      rw [hEq]; exact blockedNotResident_updateTcb hInv (fun _ => rfl) hBNR
    have hC0 : (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6
        ).scheduler.currentOnCore e = some tid := by
      rw [Platform.FFI.writeFfiRegistersToTcb_scheduler]; exact hCur
    have hSC : contextMatchesCurrentOnCore (cancelReceiveBusyReply ctx e
          (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) e ∧
        stepCovers (otherCore e)
          (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
          (cancelReceiveBusyReply ctx e
            (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) ∧
        (cancelReceiveBusyReply ctx e
            (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
          ).objects.invExt := by
      rcases cancelReceiveBusyReply_cases_holder ctx e
          (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) with
        hX | ⟨_, hd, -, -, hX⟩ | hA | hB
      · rw [hX]; exact ⟨hSp, stepCovers_refl _ _, iW⟩
      rotate_left
      · -- WS-SX SX34: a reply-receive's stopped state covers the other cores and
        -- writes only the answered caller's saved registers
        have hRT1 : (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6
            ).residentsHaveTcbs := by
          rw [hEq]; exact residentsHaveTcbs_updateTcb hInv hRT
        obtain ⟨c1, i1⟩ := cancelReceiveBusyReply_stepCovers (otherCore e) ctx e _ iW
        refine ⟨contextMatchesCurrentOnCore_of_stepCovers_writtenFree c1 ?_ hSp, c1, i1⟩
        obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, hX⟩ := hA.stopped
        rw [hX]
        refine replyRecvEntryRefusalTaint_induct
          (fun x => savedRegsWrittenFree (otherCore e)
            (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
            (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) x)
          (fun _ _ x hx => hx.trans (savedRegsWrittenFree.of_kept (W := fun _ => False)
              (savedRegsKeptExcept.of_objectsAgreeOffTaint
                (applySyscallTaint_objectsAgreeOffTaint _ _ _)) fun _ h => h.elim)) ?_
        exact (replyRecvTransferStoppedState_savedRegsWrittenFree E1.dequeued E1.queueHeads hRT1 hBNR1 iW).1
      · -- WS-SX SX36.1: the after-reply stop covers the other cores and writes
        -- only the answered caller's saved registers
        have hRT1 : (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6
            ).residentsHaveTcbs := by
          rw [hEq]; exact residentsHaveTcbs_updateTcb hInv hRT
        obtain ⟨c1, i1⟩ := cancelReceiveBusyReply_stepCovers (otherCore e) ctx e _ iW
        refine ⟨contextMatchesCurrentOnCore_of_stepCovers_writtenFree c1 ?_ hSp, c1, i1⟩
        obtain ⟨t, -, decoded', gate, rid, prev, badge, grant, -, hCt, -, -, -, -, hX⟩ := hB
        rw [hC0] at hCt
        cases hCt
        rw [hX]
        refine replyRecvAfterReplyRefusalTaint_induct
          (fun x => savedRegsWrittenFree (otherCore e)
            (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
            (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) x)
          (fun _ _ x hx => hx.trans (savedRegsWrittenFree.of_kept (W := fun _ => False)
              (savedRegsKeptExcept.of_objectsAgreeOffTaint
                (applySyscallTaint_objectsAgreeOffTaint _ _ _)) fun _ h => h.elim)) ?_
        rcases replyRecvAnsweringThenR_stoppedState_cases ctx (replyRecvReceiveEndpoint ctx gate tid)
            decoded' tid e rid prev badge grant _ with h0 | ⟨st1, hR, h1⟩ | h2
        · rw [h0]; exact .refl _
        · rw [h1]; exact replyTransferOnCoreChecked_savedRegsWrittenFree E1.dequeued hRT1 hBNR1 iW hR
        · rw [h2]
          exact (replyRecvTransferThenStoppedState_savedRegsWrittenFree E1.dequeued E1.queueHeads hRT1 hBNR1 iW).1
      · rw [hX]
        obtain ⟨c1, i1⟩ := cancelReplyHolder_stepCovers (otherCore e) _ hd e iW
        refine ⟨contextMatchesCurrentOnCore_of_savedRegs
          (by rw [cancelReplyHolder_currentOnCore]; exact hC0) hC0 ?_
          (c1.banksKept e (ne_otherCore e)) hSp, c1, i1⟩
        rcases cancelReplyHolder_savedRegsWrittenFree (e := otherCore e) (holder := hd) (ec := e)
          iW (blockedCurrentNowhere_of_currentDequeuedUnique E1.dequeued) hBNR1 tid with x | x
        · exact x
        · exact absurd hC0 (x e (ne_otherCore e)).1
    obtain ⟨hMR, cR, iR⟩ := hSC
    have hW := writeFfiRegistersToTcb_keyFrame st tid syscallId x0 x1 x2 x3 x4 x5 x6 hInv
    have cW := stepCovers_trans (e := otherCore e) hW.stepCovers cR
    clear hS E1 hBNR1 hC0 cR hW
    generalize cancelReceiveBusyReply ctx e
      (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) = stR
      at h hMR cW iR
    split at h
    · rename_i fault _
      split at h
      · -- a dropped fault: the refusal's state and its ledger record
        cases h
        refine contextMatchesCurrentOnCore_stageCallerReturnFor _ _ hDInv ?_
        obtain ⟨L, hL⟩ := Platform.FFI.recordDroppedFault_frame ctx e _ tid x0 fault stR
        rw [hL]
        exact (contextMatchesCurrentOnCore_frame (st := stR) rfl rfl rfl).mpr hMR
      · cases h
        refine contextMatchesCurrentOnCore_stageCallerReturnFor _ _ hDInv ?_
        have hF := writeFaultRegistersToTcb_keyFrame _ tid
          (Platform.FFI.syscallWindow syscallId x0 x1 x2 x3 x4 x5 x6 spEl0 x30) iR
        have hO := stepCovers_trans (stepCovers_trans (e := otherCore e) cW
          hF.stepCovers) (faultDeliverOnCoreChecked_stepCovers (otherCore e) (lctx := ctx)
            (tid := tid) (f := fault) (c := e) (ctx := Architecture.faultContextOfThread
              (writeFaultRegistersToTcb stR tid (Platform.FFI.syscallWindow syscallId x0 x1 x2 x3
                x4 x5 x6 spEl0 x30)) tid (Platform.FFI.svcFaultIP elr) spsr) hF.2.2).1
        unfold Platform.FFI.deliverSyscallCapFault
        dsimp only
        generalize hX : (faultDeliverOnCoreChecked _ _ _ _ _ _).1 = X at hO ⊢
        have hV : X.scheduler.currentOnCore e = none := by
          cases hP : X.scheduler.currentOnCore e with
          | none => rfl
          | some t =>
            have hT := hO.currentKept e (ne_otherCore e) t hP
            rw [hCur] at hT; cases hT
            subst hX
            exact absurd hP (faultDeliverOnCoreChecked_leaves_thread_not_runnable _ _ tid _ _ e).2
        unfold contextMatchesCurrentOnCore; rw [hV]; trivial
    · split at h
      · cases h
        refine contextMatchesCurrentOnCore_stageCallerReturnFor _ _ hDInv ?_
        exact (contextMatchesCurrentOnCore_frame
          (by rw [Platform.FFI.recordSyscallRefusal_scheduler_eq, Architecture.recordErrorOverflow_scheduler])
          (by rw [Platform.FFI.recordSyscallRefusal_machine_eq, Architecture.recordErrorOverflow_machine])
          ((Platform.FFI.recordSyscallRefusal_objects_eq _ _ _ _ _ _ _).trans
            (Architecture.recordErrorOverflow_objects _ _ _))).mpr hMR
      · cases h
        refine contextMatchesCurrentOnCore_stageCallerReturnFor _ _ hDInv ?_
        exact (contextMatchesCurrentOnCore_frame
          (by rw [Platform.FFI.recordSyscallRefusal_scheduler_eq])
          (by rw [Platform.FFI.recordSyscallRefusal_machine_eq])
          (Platform.FFI.recordSyscallRefusal_objects_eq _ _ _ _ _ _ _)).mpr hMR
  · rename_i hE
    cases h
    have hB' := finalisingDeleteBundle_writeFfiRegistersToTcb tid syscallId x0 x1 x2 x3 x4 x5 x6 hB
    have hPl : placedThreadsHaveTcbs
        (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) := by
      rw [hEq]; exact placedThreadsHaveTcbs_updateTcb hInv hPlaced
    have hS : SystemState.RunQueueStage st
        (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) := by
      rw [hEq]; exact SystemState.RunQueueStage.updateTcb _ _ (fun _ _ => rfl)
    have E1 := E.of_ipcFrame hS (by rw [hEq]; exact IpcFrame.updateTcb _ _ fun _ => rfl)
    have hC0 : (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6
        ).scheduler.currentOnCore e = some tid := by
      rw [Platform.FFI.writeFfiRegistersToTcb_scheduler]; exact hCur
    have hA := syscallEntryChecked_bankAgree E1
        (retypeReady_writeFfiRegistersToTcb tid syscallId x0 x1 x2 x3 x4 x5 x6 hReady) (fun t ht => by
        rw [hC0] at ht; cases ht; exact hNI)
      (by rw [hEq]; exact residentsHaveTcbs_updateTcb hInv hRT) hB'
      (by rw [hEq]; exact blockedNotResident_updateTcb hInv (fun _ => rfl) hBNR)
      (by
        rw [hEq]
        exact SystemState.yieldLinksAgree_of_kept
          (YieldLinksKept.updateTcb _ _ _ hInv fun _ => rfl) hYA)
      (by rw [hEq]; exact yieldLinkedNotResident_updateTcb hInv (fun _ => rfl) hYN)
      hPl hC0 hE (bankAgree_of_match hSp)
    refine contextMatchesCurrentOnCore_stageCallerReturnFor_of_bankAgree _ hDInv hA ?_
    intro hNot hNotR hCurT
    -- A thread current on the core is runnable (`currentDequeuedUnique`), and a
    -- runnable caller is answered with a frame, so an unanswered one is current
    -- on the core no longer.  An arm that answered an internal code is answered
    -- with a frame or restarts (`syscallOkOutcome`).
    unfold Platform.FFI.syscallOkOutcome at hNot hNotR
    split at hNot
    · obtain ⟨x, hx, hr⟩ := hDU.runnable hCurT
      obtain ⟨f, hf⟩ := Platform.FFI.syscallSuccessOutcome_returns_of_runnable
        syscallId _ st' tid x hx ((Architecture.isRunnable_eq_true_iff x).mpr hr)
      exact hNot f hf
    · next c heq =>
      rw [heq] at hNotR
      dsimp only at hNotR
      unfold Architecture.SyscallOutcome.ofRefusal at hNot hNotR
      by_cases hP : c.toDiscriminant = KernelError.preempted.toDiscriminant
      · rw [if_pos hP] at hNotR
        exact hNotR rfl
      · rw [if_neg hP] at hNot
        exact hNot _ rfl

/-- **The local scheduling point keeps the executing core's bank match**: it is
the reschedule handler or nothing. -/
theorem scheduleLocalSuccessorFrom_preserves_contextMatchesCurrentOnCore {e : CoreId}
    (caller? : Option SeLe4n.ThreadId) (post : SystemState) (hInv : post.objects.invExt)
    (h : contextMatchesCurrentOnCore post e) :
    contextMatchesCurrentOnCore (PriorityInheritance.scheduleLocalSuccessorFrom caller? post e) e
    := by
  unfold PriorityInheritance.scheduleLocalSuccessorFrom
  split
  · split
    · rename_i s hR
      exact handleRescheduleSgiOnCore_preserves_contextMatchesCurrentOnCore post e s hInv h hR
    · exact h
  · exact h

/-- **The scheduling point's drop keeps the executing core's bank match**
(WS-SX SX36.2): it passes the state through, or vacates the core's current
slot, after which the core matches vacuously. -/
theorem dropReturnedContextCaller_preserves_contextMatchesCurrentOnCore {e : CoreId}
    (returnable : Bool) (caller? : Option SeLe4n.ThreadId) (post : SystemState)
    (h : contextMatchesCurrentOnCore post e) :
    contextMatchesCurrentOnCore (dropReturnedContextCaller returnable caller? post e) e := by
  unfold dropReturnedContextCaller
  by_cases hR : returnable = true
  · rw [if_pos hR]
    cases caller? with
    | none => exact h
    | some t =>
      dsimp only
      by_cases hC : post.scheduler.currentOnCore e = some t ∧ threadUnboundAt post t = true
      · rw [if_pos hC]
        apply contextMatchesCurrentOnCore_of_none
        rw [removeRunnableOnCore_scheduler]
        simp [hC.1]
      · rw [if_neg hC]; exact h
  · rw [if_neg hR]; exact h

section
/- As in `OffCoreContextMatches`: the composites read the bank match only
through the lemmas above. -/
attribute [local irreducible] contextMatchesCurrentOnCore

/-- WS-ZA ZA6.28: **the syscall seam keeps the executing core's bank match**,
from a match before the dispatch and after the argument spill: the dispatch and
the commit's staging keep it (`syscallDispatchFromAbi_stagedContextMatches`),
and the drop of a caller whose lent context went back, the local scheduling point, the residency settle, the activation and the
ledger clears keep it. -/
theorem syscallDispatchCrossCoreStep_contextMatchesCurrentOnCore {ctx : LabelingContext}
    {e : CoreId} {syscallId : UInt32}
    {x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64} {S : SystemState}
    (E : EntryPremises S) (hReady : S.retypeReady) (hRT : S.residentsHaveTcbs)
    (hB : finalisingDeleteBundle S) (hBNR : S.blockedNotResident) (hYA : S.yieldLinksAgree)
    (hYN : S.yieldLinkedNotResident) (hPlaced : placedThreadsHaveTcbs S)
    (hAwayCur : ∀ t, S.scheduler.currentOnCore e = some t → ∀ c, S.queuedOn c t = false)
    (hM : contextMatchesCurrentOnCore S e)
    (hSpill : ∀ tid, S.scheduler.currentOnCore e = some tid → contextMatchesCurrentOnCore
      (Platform.FFI.writeFfiRegistersToTcb S tid syscallId x0 x1 x2 x3 x4 x5 x6) e) :
    contextMatchesCurrentOnCore (syscallDispatchCrossCoreStep ctx e syscallId
      x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 S).2 e := by
  obtain ⟨outcome, st', hD⟩ := Platform.FFI.syscallDispatchFromAbi_total ctx e syscallId
    x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 S
  have hDInv := (syscallDispatchFromAbi_stepCovers E.objInv hB hPlaced hReady hAwayCur hD).2
  have hStage := syscallDispatchFromAbi_stagedContextMatches E hReady hRT hB hBNR hYA hYN hPlaced
    hAwayCur hM hSpill hD
  have iStage := (stageCallerReturnFor_stepCovers e (S.scheduler.currentOnCore e) st' outcome
    hDInv).2
  have hDrop := dropReturnedContextCaller_preserves_contextMatchesCurrentOnCore
    (contextReturnableAtEntry (syscallNumberIsReplyRecv syscallId) S (S.scheduler.currentOnCore e))
    (S.scheduler.currentOnCore e) _ hStage
  have iDrop := dropReturnedContextCaller_objects_invExt
    (contextReturnableAtEntry (syscallNumberIsReplyRecv syscallId) S (S.scheduler.currentOnCore e))
    (S.scheduler.currentOnCore e) _ e iStage
  have hSucc := scheduleLocalSuccessorFrom_preserves_contextMatchesCurrentOnCore
    (S.scheduler.currentOnCore e) _ iDrop hDrop
  have iSucc := scheduleLocalSuccessorFrom_preserves_objects_invExt e
    (S.scheduler.currentOnCore e) _ iDrop
  rw [syscallDispatchCrossCoreStep_of_ok hD]
  exact contextMatchesCurrentOnCore_clearLedgers'
    (activateThreadOnCore_preserves_contextMatchesCurrentOnCore _ e
      (settleResidencyOnCore_preserves_objects_invExt e _ iSucc)
      (settleResidencyOnCore_preserves_contextMatchesCurrentOnCore _ e iSucc hSucc))


/-- WS-ZA ZA6.28: **the syscall entry leaves the executing core's bank its
current thread's context.**  The entry's save of the admitted frame makes the
bank the caller's context (`syscallEntrySaved_contextMatchesCurrentOnCore`),
the IPC-buffer words write neither, the argument spill keeps the match
(`syscallEntrySpill_contextMatchesCurrentOnCore_iff`), and the seam keeps it
(`syscallDispatchCrossCoreStep_contextMatchesCurrentOnCore`), its premises
carried from the entry's state as the other cores' carry does
(`syscallDispatchEntryState_preserves_contextMatchesCurrentOffCore`).  With it,
every core's bank matches its current thread after the syscall entry. -/
theorem syscallDispatchEntryState_preserves_contextMatchesCurrentOnCore (ctx : LabelingContext)
    (e : CoreId) (trapped : Architecture.InFlightContext)
    (frame : Option Architecture.InFlightContext)
    (hAdm : syscallEntryContextOrFaulted frame = .ok trapped) (bytes : ByteArray) (n : Nat)
    (st : SystemState) (E : EntryPremises st) (hReady : st.retypeReady)
    (hB : finalisingDeleteBundle (Architecture.IpcBufferRead.syncUserWords
      (Architecture.saveCapturedSyscallFrame st e frame) bytes n))
    (hPlaced : placedThreadsHaveTcbs (Architecture.IpcBufferRead.syncUserWords
      (Architecture.saveCapturedSyscallFrame st e frame) bytes n))
    (hAwayCur : ∀ t, (Architecture.IpcBufferRead.syncUserWords
        (Architecture.saveCapturedSyscallFrame st e frame) bytes n).scheduler.currentOnCore e = some t →
      ∀ c, (Architecture.IpcBufferRead.syncUserWords
        (Architecture.saveCapturedSyscallFrame st e frame) bytes n).queuedOn c t = false)
    (hRT : st.residentsHaveTcbs) (hBNR : st.blockedNotResident) (hYA : st.yieldLinksAgree)
    (hYN : st.yieldLinkedNotResident) :
    contextMatchesCurrentOnCore (Architecture.IpcBufferRead.clearUserWords
      (syscallDispatchCrossCoreBracketedStepWords ctx e trapped
        (Architecture.IpcBufferRead.syncUserWords
          (Architecture.saveCapturedSyscallFrame st e frame) bytes n)).2) e := by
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
  have hS0 : (Architecture.IpcBufferRead.syncUserWords
      (Architecture.saveCapturedSyscallFrame st e frame) bytes n).scheduler = st.scheduler := by
    rw [Architecture.IpcBufferRead.syncUserWords_scheduler, saveCapturedSyscallFrame_scheduler]
  have hM0 : (Architecture.IpcBufferRead.syncUserWords
      (Architecture.saveCapturedSyscallFrame st e frame) bytes n).machine.residentCode =
        st.machine.residentCode := by
    rw [syncUserWords_residentCode, saveCapturedSyscallFrame_residentCode]
  have hBNR' := BlockedNotResident.of_frame hBNR
    (fun d' tid hR => by
      simp only [MachineState.residentOnCore] at hR ⊢; rw [← hM0]; exact hR)
    (fun tid t' hT => by
      obtain ⟨t, hT0, hI, -⟩ := (hF E.objInv).2.2.1 tid t' hT
      exact ⟨t, hT0, hI⟩)
  have hM := syscallEntrySaved_contextMatchesCurrentOnCore hAdm st e bytes n E.objInv
  refine syncUserWords_contextMatchesCurrentOnCore _ ByteArray.empty 0 e ?_
  exact syscallDispatchCrossCoreStep_contextMatchesCurrentOnCore (E.of_ipcFrame hS hF)
    (retypeReady_syscallEntrySynced e frame bytes n hReady)
    (ResidentsHaveTcbs.of_kept hRT hM0 ((tcbsKept_saveCapturedSyscallFrame st e frame
      E.objInv).trans (tcbsKept.of_objects_eq
        (Architecture.IpcBufferRead.syncUserWords_objects _ bytes n))))
    hB hBNR'
    (hS.entry.yieldLinksAgree E.objInv E.refined hYA)
    (yieldLinkedNotResident_of_live hYN (hS.entry.1.live E.objInv E.refined)
      (currentsRecordUnlinked_of_scheduler_eq hS0))
    hPlaced hAwayCur hM
    (fun tid hCur => (syscallEntrySpill_contextMatchesCurrentOnCore_iff hAdm st e bytes n
      E.objInv tid hCur e).mpr hM)


/-- WS-ZA ZA6.28: **after the syscall entry every core's bank is its current
thread's context**: the executing core's by the entry's save
(`syscallDispatchEntryState_preserves_contextMatchesCurrentOnCore`), every other
core's from its match before the entry
(`syscallDispatchEntryState_preserves_contextMatchesCurrentOffCore`). -/
theorem syscallDispatchEntryState_preserves_contextMatchesCurrentEveryCore
    (ctx : LabelingContext) (e : CoreId) (trapped : Architecture.InFlightContext)
    (frame : Option Architecture.InFlightContext)
    (hAdm : syscallEntryContextOrFaulted frame = .ok trapped) (bytes : ByteArray) (n : Nat)
    (st : SystemState) (E : EntryPremises st) (hReady : st.retypeReady)
    (hB : finalisingDeleteBundle (Architecture.IpcBufferRead.syncUserWords
      (Architecture.saveCapturedSyscallFrame st e frame) bytes n))
    (hPlaced : placedThreadsHaveTcbs (Architecture.IpcBufferRead.syncUserWords
      (Architecture.saveCapturedSyscallFrame st e frame) bytes n))
    (hAwayCur : ∀ t, (Architecture.IpcBufferRead.syncUserWords
        (Architecture.saveCapturedSyscallFrame st e frame) bytes n).scheduler.currentOnCore e = some t →
      ∀ c, (Architecture.IpcBufferRead.syncUserWords
        (Architecture.saveCapturedSyscallFrame st e frame) bytes n).queuedOn c t = false)
    (hC : st.currentNotResidentElsewhere) (hRT : st.residentsHaveTcbs)
    (hBNR : st.blockedNotResident) (hYA : st.yieldLinksAgree) (hYN : st.yieldLinkedNotResident)
    (h : ∀ d, d ≠ e → contextMatchesCurrentOnCore st d) (d : CoreId) :
    contextMatchesCurrentOnCore (Architecture.IpcBufferRead.clearUserWords
      (syscallDispatchCrossCoreBracketedStepWords ctx e trapped
        (Architecture.IpcBufferRead.syncUserWords
          (Architecture.saveCapturedSyscallFrame st e frame) bytes n)).2) d := by
  by_cases hd : d = e
  · subst hd
    exact syscallDispatchEntryState_preserves_contextMatchesCurrentOnCore ctx d trapped frame
      hAdm bytes n st E hReady hB hPlaced hAwayCur hRT hBNR hYA hYN
  · exact syscallDispatchEntryState_preserves_contextMatchesCurrentOffCore ctx e trapped frame
      bytes n st E hReady hB hPlaced hAwayCur hC hRT hBNR hYA hYN d hd (h d hd)

end

end SeLe4n.Kernel
