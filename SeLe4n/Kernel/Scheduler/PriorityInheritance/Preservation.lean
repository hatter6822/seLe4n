-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Scheduler.PriorityInheritance.Propagate
import SeLe4n.Kernel.RobinHood.Bridge

namespace SeLe4n.Kernel.PriorityInheritance

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (bootCoreId)

-- ============================================================================
-- D4-O: Frame lemmas for updatePipBoost
-- ============================================================================

/-- WS-ZA ZA4.5: a re-key over an object write lands in the shape
`updatePipBoost_frame`'s `h_insert_sched` names. -/
private theorem extract_runRequeueOnCore_of_objects {F : Type} (extract : SystemState → F)
    (st : SystemState) (objs : SeLe4n.Kernel.RobinHood.RHTable ObjId KernelObject)
    (c : Concurrency.CoreId) (t : ThreadId) (p : SeLe4n.Priority)
    (h_insert_sched : ∀ objs c e rq, extract { st with objects := objs, scheduler :=
      (st.scheduler.setRunQueueEndsOnCore c e).setRunQueueOnCore c rq } = extract st) :
    extract (({ st with objects := objs } : SystemState).runRequeueOnCore c t p) = extract st := by
  have hD := SystemState.runRequeueOnCore_onlyObjectsSchedulerDiffer
    ({ st with objects := objs } : SystemState) c t p
  unfold SystemState.onlyObjectsSchedulerDiffer at hD
  rw [hD, SystemState.runRequeueOnCore_scheduler]
  exact h_insert_sched _ _ _ _

/-- D4-O: Helper — all paths through `updatePipBoost` preserve a given
SystemState field that is not `objects`, `scheduler.runQueue`, or `scheduler.current`. -/
private theorem updatePipBoost_frame {F : Type}
    (extract : SystemState → F)
    (st : SystemState) (tid : ThreadId)
    (h_insert : ∀ objs, extract { st with objects := objs } = extract st)
    (h_insert_sched : ∀ objs c e rq, extract { st with objects := objs, scheduler :=
      (st.scheduler.setRunQueueEndsOnCore c e).setRunQueueOnCore c rq } = extract st)
    (h_pending : ∀ (s : SystemState) c, extract (s.markReschedulePendingOnCore c) = extract s) :
    extract (updatePipBoost st tid) = extract st := by
  simp only [updatePipBoost, updatePipBoostOnCore, SystemState.rewriteObject]
  split
  · rename_i tcb hObj _
    split
    · rfl
    · split
      · split
        · -- the re-key writes run-queue links and the core's queue (WS-ZA ZA4.5)
          exact (markKeyChangeFor_extract_frame extract _ _ _ h_pending).trans
            (extract_runRequeueOnCore_of_objects extract st _ _ _ _ h_insert_sched)
        · exact (markKeyChangeFor_extract_frame extract _ _ _ h_pending).trans (h_insert _)
      · exact (markKeyChangeFor_extract_frame extract _ _ _ h_pending).trans (h_insert _)
  · rfl

/-- D4-O (every-core form, PR #880 round 8): `updatePipBoost` preserves every
core's `current` slot — it writes only `objects` and (at most) the boot run
queue, and `currentOnCore` reads neither. -/
theorem updatePipBoost_currentOnCore_eq (st : SystemState) (tid : ThreadId)
    (c' : Concurrency.CoreId) :
    ((updatePipBoost st tid).scheduler.currentOnCore c') = (st.scheduler.currentOnCore c') :=
  updatePipBoost_frame (fun s => (s.scheduler.currentOnCore c')) st tid
    (by intro _; rfl) (by intro _ _ _ _; rfl) (by intro _ _; rfl)

/-- D4-O: `updatePipBoost` preserves the scheduler's `current` field. -/
theorem updatePipBoost_preserves_current (st : SystemState) (tid : ThreadId) :
    ((updatePipBoost st tid).scheduler.currentOnCore bootCoreId) = (st.scheduler.currentOnCore bootCoreId) :=
  updatePipBoost_currentOnCore_eq st tid bootCoreId

/-- D4-O: `updatePipBoost` preserves the scheduler's `activeDomain`. -/
theorem updatePipBoost_preserves_activeDomain (st : SystemState) (tid : ThreadId) :
    ((updatePipBoost st tid).scheduler.activeDomainOnCore bootCoreId) = (st.scheduler.activeDomainOnCore bootCoreId) :=
  updatePipBoost_frame (fun s => (s.scheduler.activeDomainOnCore bootCoreId)) st tid
    (by intro _; rfl) (by intro _ _ _ _; rfl) (by intro _ _; rfl)

/-- D4-P: `updatePipBoost` preserves the machine state. -/
theorem updatePipBoost_preserves_machine (st : SystemState) (tid : ThreadId) :
    (updatePipBoost st tid).machine = st.machine :=
  updatePipBoost_frame (fun s => s.machine) st tid
    (by intro _; rfl) (by intro _ _ _ _; rfl) (by intro _ _; rfl)

/-- D4-P: `updatePipBoost` preserves `irqSignalLines`. -/
theorem updatePipBoost_preserves_irqSignalLines (st : SystemState) (tid : ThreadId) :
    (updatePipBoost st tid).irqSignalLines = st.irqSignalLines :=
  updatePipBoost_frame (fun s => s.irqSignalLines) st tid
    (by intro _; rfl) (by intro _ _ _ _; rfl) (by intro _ _; rfl)

/-- D4-P: `updatePipBoost` preserves `objectIndex`. -/
theorem updatePipBoost_preserves_objectIndex (st : SystemState) (tid : ThreadId) :
    (updatePipBoost st tid).objectIndex = st.objectIndex :=
  updatePipBoost_frame (fun s => s.objectIndex) st tid
    (by intro _; rfl) (by intro _ _ _ _; rfl) (by intro _ _; rfl)

/-- AE1-F: `updatePipBoost` preserves `scheduler.domainTimeRemaining`. -/
theorem updatePipBoost_preserves_domainTimeRemaining (st : SystemState) (tid : ThreadId) :
    ((updatePipBoost st tid).scheduler.domainTimeRemainingOnCore bootCoreId) =
    (st.scheduler.domainTimeRemainingOnCore bootCoreId) :=
  updatePipBoost_frame (fun s => (s.scheduler.domainTimeRemainingOnCore bootCoreId)) st tid
    (by intro _; rfl) (by intro _ _ _ _; rfl) (by intro _ _; rfl)

/-- AE1-F: `updatePipBoost` preserves `scheduler.domainSchedule`. -/
theorem updatePipBoost_preserves_domainSchedule (st : SystemState) (tid : ThreadId) :
    (updatePipBoost st tid).scheduler.domainSchedule =
    st.scheduler.domainSchedule :=
  updatePipBoost_frame (fun s => s.scheduler.domainSchedule) st tid
    (by intro _; rfl) (by intro _ _ _ _; rfl) (by intro _ _; rfl)

/-- AE1-F: `updatePipBoost` preserves `scheduler.domainScheduleIndex`. -/
theorem updatePipBoost_preserves_domainScheduleIndex (st : SystemState) (tid : ThreadId) :
    ((updatePipBoost st tid).scheduler.domainScheduleIndexOnCore bootCoreId) =
    (st.scheduler.domainScheduleIndexOnCore bootCoreId) :=
  updatePipBoost_frame (fun s => (s.scheduler.domainScheduleIndexOnCore bootCoreId)) st tid
    (by intro _; rfl) (by intro _ _ _ _; rfl) (by intro _ _; rfl)

/-- AE1-F: `updatePipBoost` preserves `objects.invExt`. -/
theorem updatePipBoost_preserves_objects_invExt (st : SystemState) (tid : ThreadId)
    (hInv : st.objects.invExt) :
    (updatePipBoost st tid).objects.invExt :=
  updatePipBoostOnCore_preserves_objects_invExt st bootCoreId tid hInv

/-- AE1-F: `updatePipBoost` preserves any filter over `runQueue.toList` when
the filter excludes `tid`. This is the key lemma for `projectRunnable`
preservation: since `tid` is non-observable, `threadObservable` excludes it,
so the filtered runnable list is unchanged. -/
theorem updatePipBoost_toList_filter_neg (st : SystemState) (tid : ThreadId)
    (p : ThreadId → Bool) (hp : p tid = false) :
    ((updatePipBoost st tid).scheduler.runQueueOnCore bootCoreId).toList.filter p =
    (st.scheduler.runQueueOnCore bootCoreId).toList.filter p := by
  simp only [updatePipBoost, updatePipBoostOnCore, SystemState.rewriteObject]
  split
  · split
    · rfl
    · split
      · split
        · rw [markKeyChangeFor_runQueueOnCore, SystemState.runRequeueOnCore_scheduler]
          simp only [SchedulerState.setRunQueueOnCore_runQueueOnCore_self]
          rw [RunQueue.toList_filter_rekey_neg _ tid _ _ hp]
        · rw [markKeyChangeFor_runQueueOnCore]
      · rw [markKeyChangeFor_runQueueOnCore]
  · rfl

-- ============================================================================
-- D4-O/P: Chain propagation frame lemmas
-- ============================================================================

/-- D4-P (every-core form, PR #880 round 8): the chain walk is `updatePipBoost`
at each step, so it too preserves every core's `current` slot. -/
theorem propagate_currentOnCore_eq (st : SystemState) (tid : ThreadId)
    (fuel : Nat) (c' : Concurrency.CoreId) :
    ((propagatePriorityInheritance st tid fuel).scheduler.currentOnCore c') =
    (st.scheduler.currentOnCore c') := by
  induction fuel generalizing st tid with
  | zero => simp [propagatePriorityInheritance]
  | succ n ih =>
    simp only [propagatePriorityInheritance]
    split
    · rw [ih]; exact updatePipBoost_currentOnCore_eq st tid c'
    · exact updatePipBoost_currentOnCore_eq st tid c'

/-- D4-P: `propagatePriorityInheritance` preserves the machine state. -/
theorem propagate_preserves_machine (st : SystemState) (tid : ThreadId)
    (fuel : Nat) :
    (propagatePriorityInheritance st tid fuel).machine = st.machine := by
  induction fuel generalizing st tid with
  | zero => simp [propagatePriorityInheritance]
  | succ n ih =>
    simp only [propagatePriorityInheritance]
    split
    · rw [ih]; exact updatePipBoost_preserves_machine st tid
    · exact updatePipBoost_preserves_machine st tid

-- ============================================================================
-- D4-P: Revert frame lemmas (derived from revert_eq_propagate)
-- ============================================================================

/-- D4-P (every-core form, PR #880 round 8): the reversion walk preserves every
core's `current` slot. -/
theorem revert_currentOnCore_eq (st : SystemState) (tid : ThreadId) (fuel : Nat)
    (c' : Concurrency.CoreId) :
    ((revertPriorityInheritance st tid fuel).scheduler.currentOnCore c') =
    (st.scheduler.currentOnCore c') := by
  rw [revert_eq_propagate]; exact propagate_currentOnCore_eq st tid fuel c'

/-- D4-P: `revertPriorityInheritance` preserves `machine`. -/
theorem revert_preserves_machine (st : SystemState) (tid : ThreadId) (fuel : Nat) :
    (revertPriorityInheritance st tid fuel).machine = st.machine := by
  rw [revert_eq_propagate]; exact propagate_preserves_machine st tid fuel

end SeLe4n.Kernel.PriorityInheritance
