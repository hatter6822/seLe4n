-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.PerCoreSchedulerNonInterference

/-!
# The per-core priority operations under the projection

`setPriorityOnCore` and `setMCPriorityOnCore` (the live `.tcbSetPriority` and
`.tcbSetMCPriority` arms) end in a preemption seam
(`priorityRescheduleOnCore`), which may run the executing core's reschedule.
Their projection theorems are stated over the operation's step: the reschedule
is discharged from what it reads, hidden (`schedulingPointHidden` on the
executing core: its run queue, its current thread and its idle thread), with
the run queues in agreement with the links.  Nothing here takes the
projection of the reschedule as a premise (WS-SX SX52, D78/D80).

The priority write, the re-bucket and the inheritance re-walk change no core's
run-queue membership and no core's `current` slot, so the executing core's
scheduling point reads the same hidden threads after them as before.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId bootCoreId)

section PriorityProjection

variable {ctx : LabelingContext} {observer : IfObserver}

/-- A scheduling point stays hidden across a step that keeps core `c`'s
run-queue membership and `current` slot, the store's table invariant and the
run queues' agreement with the links. -/
theorem schedulingPointHidden_of_frame {st st' : SystemState} {c : CoreId}
    (h : schedulingPointHidden ctx observer st c)
    (hInv : st'.objects.invExt) (hRef : st'.runQueueRefined)
    (hMem : ∀ x, x ∈ st'.scheduler.runQueueOnCore c ↔ x ∈ st.scheduler.runQueueOnCore c)
    (hCur : st'.scheduler.currentOnCore c = st.scheduler.currentOnCore c) :
    schedulingPointHidden ctx observer st' c :=
  ⟨hInv, hRef c, fun t ht => h.queue t ((hMem t).mp ht),
    fun t ht => h.current t (hCur ▸ ht), h.idle⟩

/-- The inheritance re-walk changes no core's run-queue membership. -/
theorem repropagateFromWaiter_mem_runQueueOnCore (st : SystemState) (tid : SeLe4n.ThreadId)
    (ec c : CoreId) (fuel : Nat) (x : SeLe4n.ThreadId) :
    x ∈ (PriorityInheritance.repropagateFromWaiter st tid ec fuel).scheduler.runQueueOnCore c ↔
      x ∈ st.scheduler.runQueueOnCore c := by
  rcases PriorityInheritance.repropagateFromWaiter_cases st tid ec fuel with h | ⟨server, -, h⟩
  · rw [h]
  · rw [h]; exact PriorityInheritance.propagatePipChainCrossCore_mem_runQueueOnCore _ _ _ _ _ _

/-- The inheritance re-walk writes no core's `current` slot. -/
theorem repropagateFromWaiter_currentOnCore (st : SystemState) (tid : SeLe4n.ThreadId)
    (ec c : CoreId) (fuel : Nat) :
    (PriorityInheritance.repropagateFromWaiter st tid ec fuel).scheduler.currentOnCore c =
      st.scheduler.currentOnCore c := by
  rcases PriorityInheritance.repropagateFromWaiter_cases st tid ec fuel with h | ⟨server, -, h⟩
  · rw [h]
  · rw [h]; exact PriorityInheritance.propagatePipChainCrossCore_currentOnCore _ _ _ _ _

/-- **The priority ops' preemption seam is invisible on every core** when the
executing core's scheduling point is hidden: the remote and the no-preempt
arms return the state they were given, and the local arm is the executing
core's reschedule. -/
theorem priorityRescheduleOnCore_lowEquivalent {st st' : SystemState}
    {running? : Option CoreId} {executingCore : CoreId} {shouldPreempt : Bool}
    {sgi : Option (CoreId × Concurrency.SgiKind)}
    (hSched : schedulingPointHidden ctx observer st executingCore)
    (hStep : SchedContext.PriorityManagement.priorityRescheduleOnCore st running?
      executingCore shouldPreempt = .ok (st', sgi)) :
    lowEquivalent_smp ctx observer st' st := by
  rcases SchedContext.PriorityManagement.priorityRescheduleOnCore_state_cases _ _ _ _ _ _ hStep
    with h | h
  · rw [h]; exact lowEquivalent_smp_refl st
  · exact handleRescheduleSgiOnCore_lowEquivalent st st' executingCore hSched h

/-- **The priority ops' shared effect is invisible** to an observer that sees
neither the target thread nor its object, nor any server on the target's
blocking chain, when the executing core's scheduling point is hidden: the
source write, the re-bucket, the key hook and the inheritance re-walk touch
hidden threads only, and the preemption seam reads a scheduling point they
leave as hidden as they found it. -/
theorem applyPriorityChangeOnCore_preserves_projection {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB} {newPriority : SeLe4n.Priority}
    {executingCore : CoreId} {shouldPreempt : Bool}
    {sgi : Option (CoreId × Concurrency.SgiKind)}
    (hTargetThreadHigh : threadObservable ctx observer tid = false)
    (hTargetObjHigh : objectObservable ctx observer tid.toObjId = false)
    (hCoherent : ∀ t : SeLe4n.ThreadId,
        threadObservable ctx observer t = false →
        objectObservable ctx observer t.toObjId = false)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
        threadObservable ctx observer t = false →
        PriorityInheritance.blockingServer s t = some server →
        threadObservable ctx observer server = false)
    (hSched : schedulingPointHidden ctx observer st executingCore)
    (hRefined : st.runQueueRefined)
    (hStep : SchedContext.PriorityManagement.applyPriorityChangeOnCore st tid tcb newPriority
      executingCore shouldPreempt = .ok (st', sgi)) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold SchedContext.PriorityManagement.applyPriorityChangeOnCore at hStep
  have hObjMid := SchedContext.PriorityManagement.markKeyChangeFor_migrate_updatePrioritySource_objects_invExt
    st tid tcb newPriority (determineTargetCore st tid) (effectiveSchedParams st tcb) hSched.objects
  have hProjMid :
      projectState ctx observer
        (PriorityInheritance.repropagateFromWaiter
          (markKeyChangeFor
            (SchedContext.PriorityManagement.migrateRunQueueBucketOnCore
              (SchedContext.PriorityManagement.updatePrioritySource st tid tcb newPriority)
              tid newPriority (determineTargetCore st tid))
            tid (effectiveSchedParams st tcb))
          tid executingCore st.objects.size) = projectState ctx observer st :=
    (repropagateFromWaiter_preserves_projection ctx observer hCoherent hBlockingChainHigh
        _ _ _ _ hTargetThreadHigh hObjMid).trans
      ((markKeyChangeFor_preserves_projection ctx observer _ _ _).trans
        ((migrateRunQueueBucketOnCore_preserves_projection ctx observer _ tid newPriority _
            hTargetThreadHigh).trans
          (updatePrioritySource_preserves_projection ctx observer st tid tcb newPriority
            hTargetObjHigh hSched.objects)))
  have hStage :=
    ((SchedContext.PriorityManagement.updatePrioritySource_runQueueStage st tid tcb newPriority).trans
      (SchedContext.PriorityManagement.migrateRunQueueBucketOnCore_runQueueStage _ tid newPriority
        (determineTargetCore st tid))).trans
    ((markKeyChangeFor_runQueueStage _ tid (effectiveSchedParams st tcb)).trans
      (PriorityInheritance.repropagateFromWaiter_runQueueStage _ tid executingCore
        st.objects.size))
  obtain ⟨hInvMid, hRefMid⟩ := hStage.1.links hSched.objects hRefined
  have hSchedMid := schedulingPointHidden_of_frame hSched hInvMid hRefMid
    (fun x => by
      rw [repropagateFromWaiter_mem_runQueueOnCore, markKeyChangeFor_runQueueOnCore,
        migrateRunQueueBucketOnCore_mem_runQueueOnCore,
        SchedContext.PriorityManagement.updatePrioritySource_scheduler_eq])
    (by
      rw [repropagateFromWaiter_currentOnCore, markKeyChangeFor_currentOnCore,
        migrateRunQueueBucketOnCore_currentOnCore,
        SchedContext.PriorityManagement.updatePrioritySource_scheduler_eq])
  exact ((priorityRescheduleOnCore_lowEquivalent hSchedMid hStep) bootCoreId).trans hProjMid

/-- **`setPriorityOnCore` is invisible** to an observer that sees neither the
target nor any server on its blocking chain, when the executing core's
scheduling point is hidden.  The live `.tcbSetPriority` arm's operation. -/
theorem setPriorityOnCore_preserves_projection
    (st st' : SystemState) (vCallerTid vTargetTid : SeLe4n.ValidThreadId)
    (newPriority : SeLe4n.Priority) (executingCore : CoreId)
    (sgi : Option (CoreId × Concurrency.SgiKind))
    (hTargetThreadHigh : threadObservable ctx observer vTargetTid.val = false)
    (hTargetObjHigh : objectObservable ctx observer vTargetTid.val.toObjId = false)
    (hCoherent : ∀ t : SeLe4n.ThreadId,
        threadObservable ctx observer t = false →
        objectObservable ctx observer t.toObjId = false)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
        threadObservable ctx observer t = false →
        PriorityInheritance.blockingServer s t = some server →
        threadObservable ctx observer server = false)
    (hSched : schedulingPointHidden ctx observer st executingCore)
    (hRefined : st.runQueueRefined)
    (hStep : SchedContext.PriorityManagement.setPriorityOnCore st vCallerTid vTargetTid
              newPriority executingCore = .ok (st', sgi)) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold SchedContext.PriorityManagement.setPriorityOnCore at hStep
  split at hStep
  · split at hStep
    · exact absurd hStep (by simp)
    · split at hStep
      · exact applyPriorityChangeOnCore_preserves_projection hTargetThreadHigh hTargetObjHigh
          hCoherent hBlockingChainHigh hSched hRefined hStep
      · exact absurd hStep (by simp)
  · exact absurd hStep (by simp)

/-- **`setMCPriorityOnCore` is invisible** under the hypotheses of
`setPriorityOnCore_preserves_projection`: the ceiling write is the target's
own hidden TCB, kept in its run-queue fields, and a ceiling that bites is the
shared priority change.  The live `.tcbSetMCPriority` arm's operation. -/
theorem setMCPriorityOnCore_preserves_projection
    (st st' : SystemState) (vCallerTid vTargetTid : SeLe4n.ValidThreadId)
    (newMCP : SeLe4n.Priority) (executingCore : CoreId)
    (sgi : Option (CoreId × Concurrency.SgiKind))
    (hTargetThreadHigh : threadObservable ctx observer vTargetTid.val = false)
    (hTargetObjHigh : objectObservable ctx observer vTargetTid.val.toObjId = false)
    (hCoherent : ∀ t : SeLe4n.ThreadId,
        threadObservable ctx observer t = false →
        objectObservable ctx observer t.toObjId = false)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
        threadObservable ctx observer t = false →
        PriorityInheritance.blockingServer s t = some server →
        threadObservable ctx observer server = false)
    (hSched : schedulingPointHidden ctx observer st executingCore)
    (hRefined : st.runQueueRefined)
    (hStep : SchedContext.PriorityManagement.setMCPriorityOnCore st vCallerTid vTargetTid
              newMCP executingCore = .ok (st', sgi)) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold SchedContext.PriorityManagement.setMCPriorityOnCore at hStep
  split at hStep
  · split at hStep
    · exact absurd hStep (by simp)
    · split at hStep
      · next targetTcb hTarget _ =>
        have hS := SystemState.RunQueueStage.rewriteObject_tcb
          (t' := { targetTcb with maxControlledPriority := newMCP })
          hTarget (fun _ => by rfl) (SystemState.rewriteAdmissible_tcb hTarget _)
        obtain ⟨hInvMcp, hRefMcp⟩ := hS.1.links hSched.objects hRefined
        have hProjMcp :
            projectState ctx observer
              (st.rewriteObject vTargetTid.val.toObjId
                (.tcb { targetTcb with maxControlledPriority := newMCP })
                (SystemState.rewriteAdmissible_tcb hTarget _)) =
            projectState ctx observer st := by
          dsimp only [SystemState.rewriteObject]
          exact objects_insert_preserves_projection_high ctx observer st
            vTargetTid.val.toObjId _ hTargetObjHigh hSched.objects
        have hSchedMcp := schedulingPointHidden_of_frame hSched hInvMcp hRefMcp
          (fun _ => Iff.rfl) rfl
        dsimp only at hStep
        split at hStep
        · exact (applyPriorityChangeOnCore_preserves_projection hTargetThreadHigh hTargetObjHigh
            hCoherent hBlockingChainHigh hSchedMcp hRefMcp hStep).trans hProjMcp
        · rw [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨hs, -⟩ := hStep
          exact hs ▸ hProjMcp
      · exact absurd hStep (by simp)
  · exact absurd hStep (by simp)

end PriorityProjection

end SeLe4n.Kernel
