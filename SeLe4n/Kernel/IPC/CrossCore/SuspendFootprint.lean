-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.Cancellation
import SeLe4n.Kernel.Scheduler.Operations.PerCoreWake
import SeLe4n.Kernel.SchedContext.ReplenishAffinity
import SeLe4n.Kernel.Scheduler.PriorityInheritance.PerCore
import SeLe4n.Kernel.Lifecycle.Operations.CleanupFootprint

/-!
# The `.tcbSuspend` arm's scheduler footprint

`suspendThreadOnCoreWriteSet`, `suspendThreadReplenishCores` and
`schedLockSet_suspendThreadOnCore`, beside the transition they are about
(`suspendThreadOnCore`, `IPC/CrossCore/Cancellation.lean`), with the step
frames its segments rest on, the exactness halves — what the live
`.tcbSuspend` writes — and the per-member coverage theorems.  Moved here from
`SyscallSchedFootprint.lean` at WS-LS LS2.5, unchanged.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId
  LockKey LockSet)

-- ============================================================================
-- §10  The `.tcbSuspend` arm — the step frames its segments rest on
-- ============================================================================
--
-- The run segment re-runs the pipeline to the state its chain walk starts from,
-- and the replenish segment is the release removal's purge core read at the state
-- that removal runs on (WS-ZA ZA6.33: seL4's suspend neither unbinds nor returns
-- a loan, so the only replenish queue it writes is the one `tcbReleaseRemove`
-- edits).  Both are resolved the way `endpointReplyRecvWriteSet` resolves its own:
-- by re-running the spine.

/-- `v0.35.169`: the placement deschedule writes no replenish queue. -/
@[simp] theorem descheduleAt_replenishQueueOnCore (st : SystemState)
    (tid : SeLe4n.ThreadId) (placed : Option CoreId) (c : CoreId) :
    (descheduleAt st tid placed).scheduler.replenishQueueOnCore c
      = st.scheduler.replenishQueueOnCore c := by
  unfold descheduleAt
  cases placed with
  | none => rfl
  | some p => exact removeRunnableOnCore_replenishQueueOnCore st tid p c

/-- `v0.35.169`: G7's scheduling point writes no replenish queue — the only
state it can change is `handleRescheduleSgiOnCore`'s. -/
theorem suspendRescheduleOnCore_replenishQueueOnCore (st st' : SystemState)
    (runningCore executingCore : CoreId) (wasCurrent localDeboosted : Bool)
    (sgi : Option (CoreId × Concurrency.SgiKind)) (c : CoreId)
    (h : Lifecycle.Suspend.suspendRescheduleOnCore st runningCore executingCore
      wasCurrent localDeboosted = .ok (st', sgi)) :
    st'.scheduler.replenishQueueOnCore c = st.scheduler.replenishQueueOnCore c := by
  unfold Lifecycle.Suspend.suspendRescheduleOnCore at h
  repeat' split at h
  all_goals
    first
      | (rw [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1])
      | (exact absurd h (by simp))
  all_goals
    first
      | rfl
      | (rename_i hR; exact handleRescheduleSgiOnCore_replenishQueueOnCore _ executingCore _ c hR)

-- ============================================================================
-- §11  The `.tcbSuspend` arm's footprint
-- ============================================================================

/-- **The cores the live `.tcbSuspend` may write**, mirroring
`suspendThreadOnCore`'s own control flow (WS-ZA ZA6.33, seL4's `suspend`):

* the reverted priority-inheritance chain's home cores, walked from the
  captured `blockingServer` at the post-cancel state;
* the core the pre-state **places** the victim on (`descheduleAtPlacementCores`,
  WS-RR RR8.6 — queued or current), where it is dequeued;
* the **executing** core, where G7 may run a local preemption point.

The IPC cancel (`cancelIpcKeepingContexts`: objects and the key hook's flags),
`clearPendingState`, the `.Inactive` store, the release removal (a replenish
queue, which no observable slot is) and the yield-link cancel are per-core
silent and contribute nothing. -/
def suspendThreadOnCoreWriteSet (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (executingCore : CoreId) : List CoreId :=
  match st.getTcb? vtid.val with
  | none => []
  | some tcb =>
    if tcb.threadState == .Inactive then []
    else
      -- One entry per pipeline step that writes a core, in execution order.
      (match PriorityInheritance.blockingServer st vtid.val with
       | some serverId =>
           pipChainWriteSet (Lifecycle.Suspend.cancelIpcKeepingContexts st vtid.val tcb)
             serverId executingCore
             (Lifecycle.Suspend.cancelIpcKeepingContexts st vtid.val tcb).objects.size
       | none => []) -- the chain reversion, on the post-cancel state
      ++ descheduleAtPlacementCores st vtid.val -- the placement dequeue
      ++ [executingCore] -- the G7 scheduling point

/-- **The cores the live `.tcbSuspend` moves a reservation on** (WS-ZA ZA6.33):
the release removal's purge core (`releaseRemoveThreadCores`), read at the state
that removal runs on — the spine re-run to G6, exactly as the transition runs
it.  seL4's `suspend` neither unbinds the victim's context nor returns a loan,
so this is the only replenish queue it writes. -/
def suspendThreadReplenishCores (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (executingCore : CoreId) : List CoreId :=
  match st.getTcb? vtid.val with
  | none => []
  | some tcb =>
    if tcb.threadState == .Inactive then []
    else
      let stG2 := Lifecycle.Suspend.cancelIpcKeepingContexts st vtid.val tcb
      let stG2b := match PriorityInheritance.blockingServer st vtid.val with
        | some serverId =>
            (PriorityInheritance.propagatePipChainCrossCore stG2 serverId executingCore).1
        | none => stG2
      let stG6 := (Lifecycle.Suspend.clearPendingStateValid
          (descheduleAt stG2b vtid.val (placedCoreOf? st vtid.val)) vtid).updateTcb vtid.val
        fun t => { t with threadState := .Inactive }
      Lifecycle.Suspend.releaseRemoveThreadCores stG6 vtid.val

/-- **`v0.35.170`: the live `.tcbSuspend` arm's scheduler-domain footprint**,
every core read off the state the transition reads it from. -/
def schedLockSet_suspendThreadOnCore (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (executingCore : CoreId) : List (LockKey × Concurrency.AccessMode) :=
  schedFootprintOfCores (suspendThreadOnCoreWriteSet st vtid executingCore)
    (suspendThreadReplenishCores st vtid executingCore)

/-- WS-ZA ZA6.33: **and the replenish-queue write lock the release removal
needs** — the queue its purge edits. -/
theorem schedLockSet_suspendThreadOnCore_contains_release_replenishQueue_writes
    (st : SystemState) (vtid : SeLe4n.ValidThreadId) (executingCore : CoreId) (d : CoreId)
    (hd : d ∈ suspendThreadReplenishCores st vtid executingCore) :
    (LockKey.replenishQueue d, Concurrency.AccessMode.write)
      ∈ schedLockSet_suspendThreadOnCore st vtid executingCore :=
  (mem_schedFootprintOfCores_replenishQueue_iff _ _ _).mpr hd

-- ============================================================================
-- §12  The exactness halves — what the live `.tcbSuspend` writes
-- ============================================================================

/-- **`v0.35.170`: and the whole live `.tcbSuspend` writes exactly the cores
`suspendThreadReplenishCores` names** (WS-ZA ZA6.33).  One stage moves a
reservation — G6a's release removal, whose purge edits the queue the victim's
context's link names — and every other frames every replenish queue: G2's IPC
cancel writes objects and the key hook's flags
(`cutCancelledCallerHead_replenishQueueOnCore`, `cancelIpcBlocking_scheduler_eq`),
G2b's chain revert re-buckets run queues, G4's placement dequeue is a run-queue
removal, G5 and G6 write TCBs, G6b's yield-link cancel writes a thread and a
context, and G7's scheduling point at most dispatches a successor. -/
theorem suspendThreadOnCore_replenishQueueOnCore_ne (st st' : SystemState)
    (vtid : SeLe4n.ValidThreadId) (executingCore : CoreId)
    (sgi : Option (CoreId × Concurrency.SgiKind)) (c : CoreId)
    (hne : c ∉ suspendThreadReplenishCores st vtid executingCore)
    (h : Lifecycle.Suspend.suspendThreadOnCore st vtid executingCore = .ok (st', sgi)) :
    st'.scheduler.replenishQueueOnCore c = st.scheduler.replenishQueueOnCore c := by
  unfold Lifecycle.Suspend.suspendThreadOnCore at h
  unfold suspendThreadReplenishCores at hne
  simp only at h hne
  cases hTcb : st.getTcb? vtid.val with
  | none => rw [hTcb] at h; exact absurd h (by simp)
  | some tcb =>
    rw [hTcb] at h hne
    simp only at h hne
    by_cases hInact : (tcb.threadState == .Inactive) = true
    · rw [if_pos hInact] at h; cases h; rfl
    · rw [if_neg hInact] at h hne
      have hG2b : ∀ s : SystemState,
          (match PriorityInheritance.blockingServer st vtid.val with
           | some serverId =>
               (PriorityInheritance.propagatePipChainCrossCore s serverId executingCore).1
           | none => s).scheduler.replenishQueueOnCore c
            = s.scheduler.replenishQueueOnCore c := by
        intro s
        cases PriorityInheritance.blockingServer st vtid.val with
        | none => rfl
        | some serverId =>
            exact PriorityInheritance.propagatePipChainCrossCore_replenishQueueOnCore
              s serverId executingCore _ c
      have hG2 : (Lifecycle.Suspend.cancelIpcKeepingContexts st vtid.val tcb).scheduler.replenishQueueOnCore c
          = st.scheduler.replenishQueueOnCore c := by
        unfold Lifecycle.Suspend.cancelIpcKeepingContexts
        rw [← Lifecycle.Suspend.cutCancelledCallerHead_replenishQueueOnCore st tcb c,
          Lifecycle.Suspend.cancelIpcBlocking_scheduler_eq]; rfl
      rw [suspendRescheduleOnCore_replenishQueueOnCore _ st' _ _ _ _ _ c h,
        SystemState.cancelYieldTo_scheduler]
      refine (Lifecycle.Suspend.releaseRemoveThread_replenishQueueOnCore_ne _ _ c hne).trans ?_
      rw [SystemState.updateTcb_scheduler, Lifecycle.Suspend.clearPendingStateValid_eq,
        Lifecycle.Suspend.clearPendingState_scheduler_eq, descheduleAt_replenishQueueOnCore,
        hG2b, hG2]

end SeLe4n.Kernel
