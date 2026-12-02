-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Scheduler.PriorityInheritance.Compute
import SeLe4n.Kernel.Scheduler.Operations.ReschedulePending

namespace SeLe4n.Kernel.PriorityInheritance

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (bootCoreId CoreId SgiKind)

-- ============================================================================
-- D4-G / SM5.F.2: updatePipBoostOnCore (single-thread priority update) and its
-- boot-core instance updatePipBoost
-- ============================================================================

/-- WS-SM SM5.F.2 (plan §3.6): per-core single-thread PIP boost update — since
`v0.35.66` the ONE body of the single-thread update, of which `updatePipBoost`
below is the boot-core instance.

Updates the `pipBoost` field of thread `tid` from its current waiters: if the
thread has higher-priority waiters than its base priority, sets `pipBoost` to the
maximum waiter priority, otherwise clears it.  The boost VALUE is the GLOBAL
`computeMaxWaiterPriority st tid` (max over every waiter, cross-core) — the
per-core parameter only controls *where* the bucket is re-positioned, never the
magnitude of the boost (under-boosting would reintroduce inversion).  If the
thread is in core `c`'s run queue and its effective priority changed, performs
remove-then-insert for bucket migration (D2-E pattern) on that core — the
holder's home core, not always `bootCoreId` (see the SM5.F.2 section below for
why that is per-core under SMP).

The TCB write is `SystemState.rewriteObject` under the witnessed lookup
(`getTcbWitnessed?`): one in-place table insert whose admissibility proof is
erased, so the update costs what the raw insert cost.
`updatePipBoostOnCore_objects_at` is its pointwise reading. -/
noncomputable def updatePipBoostOnCore (st : SystemState) (c : CoreId) (tid : ThreadId) : SystemState :=
  match st.getTcbWitnessed? tid with
  | some ⟨tcb, h⟩ =>
    let newBoost := computeMaxWaiterPriority st tid
    -- Only update if pipBoost actually changed
    if tcb.pipBoost == newBoost then st
    else
      -- The reschedule-SGI accumulator (KSC-1): the holder's effective key
      -- before the boost write, for `markKeyChangeFor` on every leaf below —
      -- a re-bucketed holder flags its home, a current holder flags the core
      -- running it on a drop, and nothing else flags anything.
      let preKey := effectiveSchedParams st tcb
      -- Update TCB with new (GLOBAL) pipBoost
      let tcb' := { tcb with pipBoostCode := SeLe4n.Priority.optCode newBoost }
      let st' := st.rewriteObject tid.toObjId (KernelObject.tcb tcb')
        (SystemState.rewriteAdmissible_tcb h tcb')
      -- Conditional run-queue bucket migration ON CORE c (the holder's home core)
      if st.queuedOn c tid then
        let oldPrio := (resolveEffectivePrioDeadline st tcb).1
        let newPrio := (resolveEffectivePrioDeadline st' tcb').1
        if oldPrio != newPrio then
          -- The holder leaves its bucket and joins the tail of the new one
          -- through its TCB run-queue links (WS-ZA ZA4.5).
          markKeyChangeFor (st'.runRequeueOnCore c tid newPrio) tid preKey
        else markKeyChangeFor st' tid preKey
      else markKeyChangeFor st' tid preKey
  | none => st

/-- WS-ZA ZA4.7: the compiled `updatePipBoostOnCore`.  Everything the boost
reads of the holder — its key before the write, its run-core code, its new
effective priority — is read off the TCB as fields before the write; the write
is `updateTcb`, which rewrites the TCB in its slot, and the key hook takes the
old key as parts (`markKeyChangeParts`).  So no TCB, key triple or state is
copied.  Proven equal (`updatePipBoostOnCore_eq_impl`). -/
def updatePipBoostOnCoreImpl (st : SystemState) (c : CoreId) (tid : ThreadId) : SystemState :=
  match st.getTcb? tid with
  | some tcb =>
    let newCode := computeMaxWaiterCode st tid
    if tcb.pipBoostCode == newCode then st
    else
      let p0 := tcb.boostedPriority
      let d0 := tcb.deadline
      let dom0 := tcb.domain
      let newPrio := tcb.priority.raisedBy (SeLe4n.Priority.ofOptCode newCode)
      let queued := tcb.runCoreCode == c.val + 1
      let st' := st.updateTcb tid fun x => { x with pipBoostCode := newCode }
      let st'' := if queued && p0 != newPrio then st'.runRequeueOnCore c tid newPrio else st'
      markKeyChangeParts st'' tid p0 d0 dom0
  | none => st

@[csimp] theorem updatePipBoostOnCore_eq_impl :
    @updatePipBoostOnCore = @updatePipBoostOnCoreImpl := by
  funext st c tid
  unfold updatePipBoostOnCore updatePipBoostOnCoreImpl
  split
  · next tcb hT hW =>
    rw [hT]
    dsimp only
    rw [← optCode_computeMaxWaiterPriority]
    have hBeq : (tcb.pipBoostCode == SeLe4n.Priority.optCode (computeMaxWaiterPriority st tid)) =
        (tcb.pipBoost == computeMaxWaiterPriority st tid) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      constructor
      · intro h; simp only [TCB.pipBoost, h, SeLe4n.Priority.ofOptCode_optCode]
      · intro h; rw [← h]; simp only [TCB.pipBoost, SeLe4n.Priority.optCode_ofOptCode]
    simp only [SeLe4n.Priority.ofOptCode_optCode, hBeq]
    split
    · rfl
    · have hW : st.rewriteObject tid.toObjId
          (KernelObject.tcb { tcb with pipBoostCode := SeLe4n.Priority.optCode (computeMaxWaiterPriority st tid) })
          (SystemState.rewriteAdmissible_tcb hT _) =
          st.updateTcb tid fun x => { x with pipBoostCode := SeLe4n.Priority.optCode (computeMaxWaiterPriority st tid) } := by
        rw [SystemState.updateTcb_eq_of_some hT]; rfl
      rw [hW, resolveEffectivePrioDeadline_fst_eq_boostedPriority,
        resolveEffectivePrioDeadline_fst_eq_boostedPriority, markKeyChangeFor_eq_parts,
        markKeyChangeFor_eq_parts, effectiveSchedParams_eq_parts]
      have hQ : st.queuedOn c tid = (tcb.runCoreCode == c.val + 1) := by
        simp [SystemState.queuedOn, hT]
      rw [hQ]
      simp only [TCB.boostedPriority, TCB.pipBoost, SeLe4n.Priority.ofOptCode_optCode]
      by_cases h1 : (tcb.runCoreCode == c.val + 1) = true <;>
        by_cases h2 : (tcb.priority.raisedBy tcb.pipBoost !=
          tcb.priority.raisedBy (computeMaxWaiterPriority st tid)) = true <;>
        simp only [h1, h2, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · next hW =>
    cases hT : st.getTcb? tid with
    | none => rfl
    | some tcb => rw [SystemState.getTcbWitnessed?_eq_some hT] at hW; cases hW

/-- D4-G / AN5-C: the single-core PIP boost update — `updatePipBoostOnCore` at
the boot core.  Up to `v0.35.65` this was a second copy of that body with the
core fixed to `bootCoreId`, held to it by
`updatePipBoost_eq_updatePipBoostOnCore_bootCore` (an `rfl`, in the staged
`PriorityInheritance.PerCore`); it is the *instance* now, so the two cannot
diverge, and that theorem is the equation consumers rewrite with.

**Lifecycle relationship (AN5-C)**:
* `propagatePriorityInheritance` — top-level "forward" entry point
  that walks a blocking chain from `startTid` and invokes
  `updatePipBoost` on each server in the chain (up to fuel).
* `revertPriorityInheritance` — symmetric "cleanup" path that clears
  `pipBoost` when the blocking chain dissolves (IPC reply, timeout).
  Invokes `updatePipBoost` to reset each server's boost after the
  waiter exits the chain.
* `updatePipBoost` (this function) — idempotent single-thread update.
  `propagate` / `revert` compose it across the chain. Frame lemmas
  in `PriorityInheritance/Preservation.lean` (D4-O family) establish
  which fields it preserves (current, activeDomain, etc.),
  and the NI-preservation theorem
  `updatePipBoost_preserves_projection` in
  `InformationFlow/Invariant/Operations.lean` discharges cross-domain
  information-flow safety. -/
def updatePipBoost (st : SystemState) (tid : ThreadId) : SystemState :=
  updatePipBoostOnCore st bootCoreId tid

/-- WS-ZA ZA4.5: the boost's object write on its own — `updatePipBoostOnCore`
less its run-queue re-key and reschedule flags.  The boost's object frames are
stated about this state, and `updatePipBoostOnCore_objectsAgreeOffRunLinks`
carries them to the boost, whose store differs from it only in run-queue
links. -/
def pipBoostWrite (st : SystemState) (tid : ThreadId) : SystemState :=
  match st.getTcbWitnessed? tid with
  | some ⟨tcb, h⟩ =>
    let newBoost := computeMaxWaiterPriority st tid
    if tcb.pipBoost == newBoost then st
    else st.rewriteObject tid.toObjId (KernelObject.tcb { tcb with pipBoostCode := SeLe4n.Priority.optCode newBoost })
      (SystemState.rewriteAdmissible_tcb h _)
  | none => st

theorem pipBoostWrite_eq_self_of_getTcb?_none (st : SystemState) (tid : ThreadId)
    (hNone : st.getTcb? tid = none) : pipBoostWrite st tid = st := by
  unfold pipBoostWrite
  rw [SystemState.getTcbWitnessed?_eq_none hNone]

/-- The boost writes the object store alone. -/
theorem pipBoostWrite_eq_objects (st : SystemState) (tid : ThreadId) :
    pipBoostWrite st tid = { st with objects := (pipBoostWrite st tid).objects } := by
  simp only [pipBoostWrite]
  split
  · split <;> rfl
  · rfl

theorem pipBoostWrite_objects_invExt (st : SystemState) (tid : ThreadId)
    (hInv : st.objects.invExt) : (pipBoostWrite st tid).objects.invExt := by
  simp only [pipBoostWrite]
  split
  · split
    · exact hInv
    · exact RobinHood.RHTable.insert_preserves_invExt st.objects tid.toObjId _ hInv
  · exact hInv

/-- The boost leaves every other key's object alone. -/
theorem pipBoostWrite_objects_ne (st : SystemState) (tid : ThreadId) (oid : ObjId)
    (hNe : ¬(tid.toObjId == oid) = true) (hInv : st.objects.invExt) :
    (pipBoostWrite st tid).objects[oid]? = st.objects[oid]? := by
  simp only [pipBoostWrite]
  split
  · split
    · rfl
    · exact SeLe4n.Kernel.RobinHood.RHTable.get_after_insert_ne st.objects tid.toObjId oid _ hNe hInv
  · rfl

/-- The boost rewrites the thread's TCB in `pipBoost` and nothing else. -/
theorem pipBoostWrite_objects_at (st : SystemState) (tid : ThreadId) (tcb : TCB)
    (hTcb : st.getTcb? tid = some tcb) (hInv : st.objects.invExt) :
    ∃ p, (pipBoostWrite st tid).getTcb? tid = some { tcb with pipBoostCode := p } := by
  simp only [SystemState.getTcb?_eq_some_iff]
  simp only [pipBoostWrite, SystemState.getTcbWitnessed?_eq_some hTcb]
  split
  · exact ⟨tcb.pipBoostCode, (SystemState.getTcb?_eq_some_iff st tid tcb).mp hTcb⟩
  · exact ⟨_, SeLe4n.Kernel.RobinHood.RHTable.get_after_insert_eq st.objects tid.toObjId _ hInv⟩

/-- WS-UC UC2: the boost adds and removes no object, so the store's size (the
PIP fuel) is unchanged. -/
theorem pipBoostWrite_objects_size (st : SystemState) (tid : ThreadId)
    (hInv : st.objects.invExt) : (pipBoostWrite st tid).objects.size = st.objects.size := by
  refine SeLe4n.Model.size_eq_of_present_iff _ _ (pipBoostWrite_objects_invExt st tid hInv)
    hInv fun k => ?_
  change (pipBoostWrite st tid).objects[k]? ≠ none ↔ st.objects[k]? ≠ none
  by_cases hk : (tid.toObjId == k) = true
  · have hk' : tid.toObjId = k := beq_iff_eq.mp hk
    subst hk'
    cases hT : st.getTcb? tid with
    | none => rw [pipBoostWrite_eq_self_of_getTcb?_none st tid hT]
    | some t =>
      obtain ⟨_, hP⟩ := pipBoostWrite_objects_at st tid t hT hInv
      rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp hP,
        (SystemState.getTcb?_eq_some_iff _ _ _).mp hT]
      simp
  · rw [pipBoostWrite_objects_ne st tid k hk hInv]

/-- WS-ZA ZA4.5: the boost's store is its object write's, off the run-queue
links its bucket re-key rewrites. -/
theorem updatePipBoostOnCore_objectsAgreeOffRunLinks (st : SystemState) (c : CoreId)
    (tid : ThreadId) :
    (updatePipBoostOnCore st c tid).objectsAgreeOffRunLinks (pipBoostWrite st tid) := by
  cases hT : st.getTcb? tid with
  | none =>
    unfold updatePipBoostOnCore pipBoostWrite
    rw [SystemState.getTcbWitnessed?_eq_none hT]
    exact .refl _
  | some tcb =>
    unfold updatePipBoostOnCore pipBoostWrite
    simp only [SystemState.getTcbWitnessed?_eq_some hT]
    by_cases hb : (tcb.pipBoost == computeMaxWaiterPriority st tid) = true
    · simp only [hb, if_true]; exact .refl _
    · simp only [hb, Bool.false_eq_true, if_false]
      split
      · split
        · exact .congr (markKeyChangeFor_objects _ _ _) rfl
            (SystemState.runRequeueOnCore_objectsAgreeOffRunLinks _ _ _ _)
        · exact .of_objects_eq (markKeyChangeFor_objects _ _ _)
      · exact .of_objects_eq (markKeyChangeFor_objects _ _ _)

/-- WS-ZA ZA4.5: the boost rewrites the object store and the scheduler alone. -/
theorem updatePipBoostOnCore_onlyObjectsSchedulerDiffer (st : SystemState) (c : CoreId)
    (tid : ThreadId) :
    SystemState.onlyObjectsSchedulerDiffer (updatePipBoostOnCore st c tid) st := by
  simp only [updatePipBoostOnCore]
  split
  · split
    · exact .refl _
    · have hW : ∀ (o : KernelObject) (h : st.rewriteAdmissible tid.toObjId o),
          SystemState.onlyObjectsSchedulerDiffer (st.rewriteObject tid.toObjId o h) st :=
        fun _ _ => rfl
      split
      · split
        · exact (markKeyChangeFor_onlyObjectsSchedulerDiffer _ _ _).trans
            ((SystemState.runRequeueOnCore_onlyObjectsSchedulerDiffer _ _ _ _).trans (hW _ _))
        · exact (markKeyChangeFor_onlyObjectsSchedulerDiffer _ _ _).trans (hW _ _)
      · exact (markKeyChangeFor_onlyObjectsSchedulerDiffer _ _ _).trans (hW _ _)
  · exact .refl _

/-- WS-UC UC3: the boost never shrinks the object store. -/
@[simp] theorem le_updatePipBoostOnCore_objects_capacity {n : Nat} (st : SystemState)
    (c : CoreId) (tid : ThreadId) (h : n ≤ st.objects.capacity) :
    n ≤ (updatePipBoostOnCore st c tid).objects.capacity := by
  simp only [updatePipBoostOnCore]
  repeat' split
  all_goals simp [h]

/-- WS-UC UC3: the boost's run-queue moves after its write shrink no object table. -/
theorem pipBoostWrite_capacity_le_updatePipBoostOnCore (st : SystemState) (c : CoreId)
    (tid : ThreadId) :
    (pipBoostWrite st tid).objects.capacity ≤ (updatePipBoostOnCore st c tid).objects.capacity := by
  simp only [updatePipBoostOnCore, pipBoostWrite]
  split
  · repeat' split
    all_goals simp
  · exact Nat.le_refl _

/-- ...and it writes no ASID table. -/
@[simp] theorem pipBoostWrite_asidTable (st : SystemState) (tid : ThreadId) :
    (pipBoostWrite st tid).asidTable = st.asidTable := by
  unfold pipBoostWrite
  split
  · dsimp only; split
    · rfl
    · exact SystemState.rewriteObject_asidTable _ _ _ _
  · rfl

theorem updatePipBoostOnCore_preserves_objects_invExt (st : SystemState) (c : CoreId)
    (tid : ThreadId) (hInv : st.objects.invExt) :
    (updatePipBoostOnCore st c tid).objects.invExt := by
  simp only [updatePipBoostOnCore]
  split
  · split
    · exact hInv
    · split
      · split
        · rw [markKeyChangeFor_objects]
          exact SystemState.runRequeueOnCore_objects_invExt _ _ _ _
            (RobinHood.RHTable.insert_preserves_invExt st.objects tid.toObjId _ hInv)
        · rw [markKeyChangeFor_objects]; exact RobinHood.RHTable.insert_preserves_invExt st.objects tid.toObjId _ hInv
      · rw [markKeyChangeFor_objects]; exact RobinHood.RHTable.insert_preserves_invExt st.objects tid.toObjId _ hInv
  · exact hInv

/-- WS-ZA ZA4.5: the boost keeps the run queues in agreement with the links.  Its
TCB write changes `pipBoost` alone, its re-key moves a thread the queue holds
(under the agreement, one the core's links queue), and its flags are read by
nothing the agreement reads. -/
theorem updatePipBoostOnCore_runQueueStage (st : SystemState) (c : CoreId) (tid : ThreadId) :
    SystemState.RunQueueStage st (updatePipBoostOnCore st c tid) := by
  refine SystemState.RunQueueStage.of_invExt fun hInv => ?_
  cases hT : st.getTcb? tid with
  | none =>
    unfold updatePipBoostOnCore
    rw [SystemState.getTcbWitnessed?_eq_none hT]
    exact .refl _
  | some tcb =>
    unfold updatePipBoostOnCore
    simp only [SystemState.getTcbWitnessed?_eq_some hT]
    by_cases hb : (tcb.pipBoost == computeMaxWaiterPriority st tid) = true
    · simp only [hb, if_true]; exact .refl _
    · simp only [hb, Bool.false_eq_true, if_false]
      have hW : SystemState.RunQueueStage st
          (st.rewriteObject tid.toObjId (.tcb { tcb with pipBoostCode := SeLe4n.Priority.optCode (computeMaxWaiterPriority st tid) })
            (SystemState.rewriteAdmissible_tcb hT _)) :=
        SystemState.RunQueueStage.insert rfl rfl rfl
          (fun _ => by rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp hT]; rfl)
          (by rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp hT]; obj_state_mono)
      refine hW.trans ?_
      split
      · rename_i hMem
        have hq : ((st.rewriteObject tid.toObjId
            (.tcb { tcb with pipBoostCode := SeLe4n.Priority.optCode (computeMaxWaiterPriority st tid) })
            (SystemState.rewriteAdmissible_tcb hT _)).runLinkOn c tid).queued = true := by
          rw [← SystemState.queuedOn_eq_runLinkOn,
            SystemState.rewriteObject_tcb_queuedOn
              (t' := { tcb with pipBoostCode := SeLe4n.Priority.optCode (computeMaxWaiterPriority st tid) }) _ hInv hT rfl]
          exact hMem
        split
        · exact (SystemState.RunQueueStage.runRequeueOnCore _ c tid _ hq).trans
            (markKeyChangeFor_runQueueStage _ _ _)
        · exact markKeyChangeFor_runQueueStage _ _ _
      · exact markKeyChangeFor_runQueueStage _ _ _

-- ============================================================================
-- D4-H: propagatePriorityInheritance (chain walk)
-- ============================================================================

/-- D4-H: Walk the blocking chain upward from `startTid`, applying
`updatePipBoost` at each step. If the thread is itself blocked on
another server via Reply, continues propagation upward.

Terminates when fuel exhausted, thread not blocked, or no server found.
Default fuel = objects.size (sufficient by D4-E). -/
def propagatePriorityInheritance (st : SystemState) (startTid : ThreadId)
    (fuel : Nat := st.objects.size) : SystemState :=
  match fuel with
  | 0 => st
  | fuel' + 1 =>
    -- Apply updatePipBoost to the current thread
    let st' := updatePipBoost st startTid
    -- AF1-J: Reads `blockingServer` from pre-mutation state `st`, not post-
    -- `updatePipBoost` state `st'`. Sound because `updatePipBoost` only modifies
    -- `pipBoost` (never `ipcState`), so the blocking graph topology is unchanged.
    -- See AE3-I/S-01 frame theorems.
    match blockingServer st startTid with
    | some nextServer =>
      -- Propagate upward through the chain
      propagatePriorityInheritance st' nextServer fuel'
    | none => st'

-- ============================================================================
-- D4-I: revertPriorityInheritance (chain reversion)
-- ============================================================================

/-- D4-I: Revert priority inheritance for `tid` and its blocking chain.
Called when a client is unblocked (Reply completes) — recomputes `pipBoost`
for `tid` based on remaining waiters, then propagates upward.

Structurally identical to propagation: the `updatePipBoost` function
uniformly handles both boost and reversion because it always recomputes
from the current `waitersOf`. -/
def revertPriorityInheritance (st : SystemState) (tid : ThreadId)
    (fuel : Nat := st.objects.size) : SystemState :=
  match fuel with
  | 0 => st
  | fuel' + 1 =>
    let st' := updatePipBoost st tid
    -- AF1-J: Same pre-mutation read pattern as propagatePriorityInheritance.
    match blockingServer st tid with
    | some nextServer =>
      revertPriorityInheritance st' nextServer fuel'
    | none => st'

-- ============================================================================
-- D4-J: Propagation correctness
-- ============================================================================

/-- D4-J: Propagation with zero fuel is identity. -/
theorem propagate_zero (st : SystemState) (tid : ThreadId) :
    propagatePriorityInheritance st tid 0 = st := by
  rfl

/-- D4-J: Propagation with nonzero fuel applies updatePipBoost first. -/
theorem propagate_step (st : SystemState) (tid : ThreadId) (n : Nat) :
    propagatePriorityInheritance st tid (n + 1) =
      match blockingServer st tid with
      | some nextServer => propagatePriorityInheritance (updatePipBoost st tid) nextServer n
      | none => updatePipBoost st tid := by
  rfl

-- ============================================================================
-- D4-K: Reversion correctness
-- ============================================================================

/-- D4-K: Reversion is functionally identical to propagation on the
current state. Both compute from current `waitersOf`. -/
theorem revert_eq_propagate (st : SystemState) (tid : ThreadId)
    (fuel : Nat) :
    revertPriorityInheritance st tid fuel =
    propagatePriorityInheritance st tid fuel := by
  induction fuel generalizing st tid with
  | zero => simp [revertPriorityInheritance, propagatePriorityInheritance]
  | succ n ih =>
    simp only [revertPriorityInheritance, propagatePriorityInheritance]
    split
    · exact ih ..
    · rfl

-- ============================================================================
-- AE3-I/S-01: Frame theorem — updatePipBoost preserves ipcState
-- ============================================================================

/-- AE3-I/S-01: `updatePipBoost` only modifies `pipBoost` (and optionally the
scheduler's RunQueue) — it never touches `ipcState` on any TCB. This makes it
safe for `propagatePriorityInheritance` to read `blockingServer` from the
pre-mutation state: the blocking graph (which depends on `ipcState`) is
unchanged by PIP boost updates.

`updatePipBoost` has three code paths:
1. TCB not found or not-TCB → state unchanged (trivial)
2. `pipBoost` already equals `newBoost` → state unchanged (trivial)
3. `pipBoost` changed → record-with update only sets `pipBoost`,
   then optionally migrates RunQueue bucket (scheduler-only, no objects change
   beyond the `pipBoost` update at `tid.toObjId`)

In all paths, `blockingServer` reads `ipcState` which is untouched. -/
theorem updatePipBoost_ipcState_frame (st : SystemState) (tid : ThreadId)
    (hObjInv : st.objects.invExt)
    (t : ThreadId) (hNe : t ≠ tid) :
    ((updatePipBoost st tid).getTcb? t).map TCB.withoutRunLinks
      = (st.getTcb? t).map TCB.withoutRunLinks := by
  have hObjNe : ¬(tid.toObjId == t.toObjId) = true := by
    intro h; apply hNe
    exact (ThreadId.toObjId_injective tid t (eq_of_beq h)).symm
  -- The boost's store is its object write's off the run-queue links, and the
  -- write is an insert at `tid.toObjId` alone.
  exact ((updatePipBoostOnCore_objectsAgreeOffRunLinks st bootCoreId tid).getTcb? t).trans
    (by rw [SystemState.getTcb?_congr_at (pipBoostWrite_objects_ne st tid t.toObjId hObjNe hObjInv)])

/-- AE3-I/S-01: For the target thread itself, `updatePipBoost` only modifies
`pipBoost`. The `ipcState` field is definitionally preserved by the
`{ tcb with pipBoost := newBoost }` record-with update. -/
theorem updatePipBoost_self_ipcState (st : SystemState) (tid : ThreadId)
    (hObjInv : st.objects.invExt) (tcb : TCB)
    (hObj : st.objects[tid.toObjId]? = some (.tcb tcb)) :
    match (updatePipBoost st tid).objects[tid.toObjId]? with
    | some (.tcb tcb') => tcb'.ipcState = tcb.ipcState
    | _ => True := by
  -- Factor: if we know the lookup gives a TCB with preserved ipcState, the match resolves
  suffices h : ∃ tcb', (updatePipBoost st tid).objects[tid.toObjId]? = some (.tcb tcb') ∧
      tcb'.ipcState = tcb.ipcState by
    obtain ⟨tcb', hLook, hIpc⟩ := h; simp only [hLook, hIpc]
  -- The object write leaves `ipcState` alone, and the store agrees with it
  -- off the run-queue links.
  have hGet : st.getTcb? tid = some tcb := by unfold SystemState.getTcb?; rw [hObj]
  obtain ⟨p, hRef⟩ := pipBoostWrite_objects_at st tid tcb hGet hObjInv
  obtain ⟨t', hPost, hE⟩ := (updatePipBoostOnCore_objectsAgreeOffRunLinks st bootCoreId tid).get_tcb
    ((SystemState.getTcb?_eq_some_iff _ tid _).mp hRef)
  exact ⟨t', hPost, TCB.proj_eq_of_withoutRunLinks_eq TCB.ipcState hE⟩

/-- AE3-I/S-01: `updatePipBoost` preserves `blockingServer` for all threads.
This is the main frame theorem: the blocking graph is invariant under PIP
boost updates. `propagatePriorityInheritance` reads `blockingServer` from
the pre-mutation state, and this theorem justifies that the result would be
identical on the post-mutation state.

For `t ≠ tid`: objects[t] is unchanged (`updatePipBoost_ipcState_frame`).
For `t = tid`: `ipcState` is preserved by the record-with update
(`updatePipBoost_self_ipcState`). Since `blockingServer` reads only
`ipcState`, the result is identical in both cases. -/
-- Helper: blockingServer depends only on objects[t.toObjId]?
-- (WS-SM SM5.F: de-privatised so the per-core PIP module can reuse it.)
theorem blockingServer_congr_objects (st₁ st₂ : SystemState) (t : ThreadId)
    (h : st₁.objects[t.toObjId]? = st₂.objects[t.toObjId]?) :
    blockingServer st₁ t = blockingServer st₂ t := by
  simp only [blockingServer, SystemState.getTcb?_congr_at h]

-- Helper: blockingServer is determined by the ipcState of the looked-up TCB
-- (WS-SM SM5.F: de-privatised so the per-core PIP module can reuse it.)
theorem blockingServer_ipcState_congr (st₁ st₂ : SystemState) (t : ThreadId)
    (tcb₁ tcb₂ : TCB) (h₁ : st₁.objects[t.toObjId]? = some (.tcb tcb₁))
    (h₂ : st₂.objects[t.toObjId]? = some (.tcb tcb₂))
    (hIpc : tcb₁.ipcState = tcb₂.ipcState) :
    blockingServer st₁ t = blockingServer st₂ t := by
  have g₁ : st₁.getTcb? t = some tcb₁ := by unfold SystemState.getTcb?; rw [h₁]
  have g₂ : st₂.getTcb? t = some tcb₂ := by unfold SystemState.getTcb?; rw [h₂]
  -- `blockingServer` is the lookup composed with `TCB.blockingServer?` since
  -- `v0.35.28`, so the `ipcState` fact reaches the goal through the accessor's
  -- own frame rather than by unfolding a match.
  simp only [blockingServer, g₁, g₂, Option.bind_some,
    TCB.blockingServer?_congr hIpc]

/-- The boost's object write preserves `blockingServer`: it rewrites one TCB in
`pipBoost`, and `blockingServer` reads `ipcState`. -/
theorem pipBoostWrite_preserves_blockingServer (st : SystemState) (tid : ThreadId)
    (hObjInv : st.objects.invExt) (t : ThreadId) :
    blockingServer (pipBoostWrite st tid) t = blockingServer st t := by
  by_cases hEq : t = tid
  · subst hEq
    cases hTid : st.getTcb? t with
    | none => rw [pipBoostWrite_eq_self_of_getTcb?_none st t hTid]
    | some tcb =>
      obtain ⟨p, hRef⟩ := pipBoostWrite_objects_at st t tcb hTid hObjInv
      exact blockingServer_ipcState_congr _ _ _ { tcb with pipBoostCode := p } tcb
        ((SystemState.getTcb?_eq_some_iff _ t _).mp hRef)
        ((SystemState.getTcb?_eq_some_iff st t tcb).mp hTid) rfl
  · have hObjNe : ¬(tid.toObjId == t.toObjId) = true := by
      intro h; apply hEq
      exact (ThreadId.toObjId_injective tid t (eq_of_beq h)).symm
    exact blockingServer_congr_objects _ _ _ (pipBoostWrite_objects_ne st tid t.toObjId hObjNe hObjInv)

theorem updatePipBoost_preserves_blockingServer (st : SystemState) (tid : ThreadId)
    (hObjInv : st.objects.invExt) (t : ThreadId) :
    blockingServer (updatePipBoost st tid) t = blockingServer st t :=
  -- The boost's store agrees with its object write off the run-queue links,
  -- which `blockingServer` does not read.
  (blockingServer_of_objectsAgreeOffRunLinks _ _ t
    (updatePipBoostOnCore_objectsAgreeOffRunLinks st bootCoreId tid)).trans
    (pipBoostWrite_preserves_blockingServer st tid hObjInv t)

-- ============================================================================
-- WS-SM SM5.F.2 / SM5.F.4: per-core priority-inheritance transitions
-- ============================================================================
--
-- Under SMP the boosted holder may live on a core *other* than the one running
-- the IPC operation, so two things become per-core: (1) the run-queue *bucket
-- migration* must happen on the holder's home core (not always `bootCoreId`),
-- and (2) if that core is remote, its scheduler must be poked with a
-- `.reschedule` SGI (the boosted holder may now outrank the remote core's
-- current thread).  The boost *value* stays GLOBAL — `computeMaxWaiterPriority`
-- (the max over ALL waiters regardless of core); using only a per-core slice
-- would under-boost and re-introduce priority inversion.  `updatePipBoostOnCore`
-- is therefore the single-thread update with the bucket migration on an explicit
-- home core `c`, and `updatePipBoost` is its instance at `c = bootCoreId`
-- (`updatePipBoost_eq_updatePipBoostOnCore_bootCore`, an `rfl`, proved in the
-- staged `PriorityInheritance.PerCore`).  Both are defined in the D4-G section
-- above — one body, since `v0.35.66`; this section keeps the per-core
-- generalisation's rationale and its theorems.

/-- WS-RR RR2.6: `updatePipBoostOnCore` rewrites the boosted thread's TCB in
`pipBoost` **and nothing else** — including on the no-op arm, where the boost it
would write is the one already there.

Stated as "some `pipBoost`" rather than naming `computeMaxWaiterPriority` because
that is what the *readers* need: every conjunct of the IPC bundle reads fields
this update leaves alone, so the boost's value is irrelevant to them and naming
it would force each reader to case-split on the no-op arm. -/
theorem updatePipBoostOnCore_objects_at (st : SystemState) (c : CoreId) (tid : ThreadId)
    (tcb : TCB) (hTcb : st.getTcb? tid = some tcb)
    (hInv : st.objects.invExt) :
    ∃ p t', (updatePipBoostOnCore st c tid).getTcb? tid = some t' ∧
      t'.withoutRunLinks = { tcb with pipBoostCode := p }.withoutRunLinks := by
  -- The object write's TCB, carried across the bucket re-key's link writes
  -- (WS-ZA ZA4.5).
  obtain ⟨p, hRef⟩ := pipBoostWrite_objects_at st tid tcb hTcb hInv
  exact ⟨p, (updatePipBoostOnCore_objectsAgreeOffRunLinks st c tid).getTcb?_some hRef⟩

/-- WS-SM SM5.F.2 (cross-core frame): a PIP boost on core `c` leaves every *other*
core `c' ≠ c`'s run-queue slot untouched — the bucket migration writes only core
`c`'s slot. -/
theorem updatePipBoostOnCore_runQueueOnCore_ne (st : SystemState) (c c' : CoreId)
    (tid : ThreadId) (h : c ≠ c') :
    (updatePipBoostOnCore st c tid).scheduler.runQueueOnCore c'
      = st.scheduler.runQueueOnCore c' := by
  simp only [updatePipBoostOnCore]
  split
  · rename_i tcb _
    split
    · rfl
    · split
      · split
        · rw [markKeyChangeFor_runQueueOnCore, SystemState.runRequeueOnCore_scheduler,
            SchedulerState.setRunQueueOnCore_runQueueOnCore_ne _ c c' _ h,
            SchedulerState.setRunQueueEndsOnCore_runQueueOnCore]
          rfl
        · rw [markKeyChangeFor_runQueueOnCore]; rfl
      · rw [markKeyChangeFor_runQueueOnCore]; rfl
  · rfl

/-- WS-RR RR2.6: `updatePipBoostOnCore` leaves every thread's run-queue
*membership* unchanged on every core.  Its bucket migration removes the boosted
thread and re-inserts it at the new effective priority — a re-keying, not a
deschedule — and fires only under the guard that the thread is already in that
queue. -/
theorem updatePipBoostOnCore_queuedOn (st : SystemState) (c c' : CoreId)
    (tid x : ThreadId) (hInv : st.objects.invExt) :
    (updatePipBoostOnCore st c tid).queuedOn c' x = st.queuedOn c' x := by
  cases hT : st.getTcb? tid with
  | none =>
    unfold updatePipBoostOnCore
    rw [SystemState.getTcbWitnessed?_eq_none hT]
  | some tcb =>
    unfold updatePipBoostOnCore
    simp only [SystemState.getTcbWitnessed?_eq_some hT]
    have hW := SystemState.rewriteObject_tcb_queuedOn
      (t' := { tcb with pipBoostCode := SeLe4n.Priority.optCode (computeMaxWaiterPriority st tid) })
      (SystemState.rewriteAdmissible_tcb hT _) hInv hT rfl
    split
    · rfl
    · split
      · rename_i hIn
        split
        · rw [markKeyChangeFor_queuedOn,
            SystemState.runRequeueOnCore_queuedOn_of_queued _ (by rw [hW]; exact hIn), hW]
        · rw [markKeyChangeFor_queuedOn, hW]
      · rw [markKeyChangeFor_queuedOn, hW]

/-- The ghost reading of the same fact: a re-key moves no thread into or out of
any core's ghost queue. -/
theorem updatePipBoostOnCore_mem_runQueueOnCore (st : SystemState) (c c' : CoreId)
    (tid x : ThreadId) :
    x ∈ (updatePipBoostOnCore st c tid).scheduler.runQueueOnCore c'
      ↔ x ∈ st.scheduler.runQueueOnCore c' := by
  simp only [updatePipBoostOnCore]
  split
  · split
    · exact Iff.rfl
    · split
      · split
        · rw [markKeyChangeFor_runQueueOnCore, SystemState.runRequeueOnCore_scheduler,
            SystemState.rewriteObject_scheduler]
          by_cases hcc : c = c'
          · subst hcc
            rw [SchedulerState.setRunQueueOnCore_runQueueOnCore_self, RunQueue.mem_rekey]
          · rw [SchedulerState.setRunQueueOnCore_runQueueOnCore_ne _ c c' _ hcc,
              SchedulerState.setRunQueueEndsOnCore_runQueueOnCore]
        · rw [markKeyChangeFor_runQueueOnCore]; exact Iff.rfl
      · rw [markKeyChangeFor_runQueueOnCore]; exact Iff.rfl
  · exact Iff.rfl

/-- WS-SM SM5.F.2 (plan §3.6): cross-core PIP boost with wake.

Boost `tid` on its home core (`determineTargetCore`), then decide whether the
home core needs a cross-core `.reschedule` SGI:

* **local** (home = `executingCore`): no SGI — the executing core will pick up
  the re-bucketed holder on its next scheduling decision.
* **remote, not runnable on home** (the holder is not in its home core's run
  queue — it is itself blocked deeper in the chain, or currently running): no
  SGI.  Raising the `pipBoost` of a thread that is not competing for its home
  core's CPU has no immediate scheduling consequence — the new boost is consumed
  when the thread next becomes runnable there (via the wake that re-enqueues it,
  SM5.C `wakeThread` / SM5.F `restoreToReadyWithWake`).  Poking the home core now
  would be a spurious cross-core IPI (SM5.C.11 latency / WS-SM SM5.F.4 C9).
* **remote, runnable on home, material**: the boost changed the holder's
  *effective* run-queue bucket (`resolveEffectivePrioDeadline` rose) AND the holder is runnable on
  its home core, so that core's scheduler must re-evaluate — the boosted holder
  may now outrank that core's current thread.  Emit `(home, .reschedule)`.
* **remote, no-op** (boost unchanged ⇒ `updatePipBoostOnCore` returned `st`): no
  SGI — there is no scheduling consequence, so poking the remote core would be a
  spurious cross-core IPI.

The runnability gate `tid ∈ runQueueOnCore target` AND the effective-priority
materiality gate together align the SGI exactly with the run-queue *bucket
migration* in `updatePipBoostOnCore` (which is gated on the same membership AND the
same `oldPrio != newPrio` effective-priority change): an SGI is emitted only when
the boost actually migrates the holder's bucket, i.e. could change which thread the
home core should run next.

Mirrors `wakeThread` (state + optional SGI; the BaseIO form that fires the SGI
over the FFI is SM5.I's runtime dispatch).  The materiality guard reads the
holder's *effective* priority (`resolveEffectivePrioDeadline`) before/after,
exactly tracking the bucket-migration condition. -/
def pipBoostWithWake (st : SystemState) (tid : ThreadId) (executingCore : CoreId)
    : SystemState × Option (CoreId × SgiKind) :=
  let target := determineTargetCore st tid
  let st' := updatePipBoostOnCore st target tid
  let sgi : Option (CoreId × SgiKind) :=
    if target == executingCore then none
    else if st.queuedOn target tid then
      match st.getTcb? tid, st'.getTcb? tid with
      | some t, some t' =>
        -- Gate on the *effective* priority (the run-queue bucket key) changing,
        -- not the raw `pipBoost` — exactly the `oldPrio != newPrio` condition that
        -- governs the run-queue bucket migration in `updatePipBoostOnCore`.  A
        -- `pipBoost` rise that does not raise the effective priority (e.g. a holder
        -- whose base priority already dominates the new boost) migrates no bucket
        -- and has no scheduling consequence on the home core, so it must poke no
        -- remote core (a spurious cross-core IPI otherwise).
        if (resolveEffectivePrioDeadline st t).1 == (resolveEffectivePrioDeadline st' t').1
        then none else some (target, SgiKind.reschedule)
      | _, _ => none
    else none
  (st', sgi)

/-- WS-SM SM5.F.4 (plan §3.6, "donation chain across cores"): walk the blocking
chain upward from `startTid`, boosting each holder on **its own** home core and
collecting the cross-core `.reschedule` SGIs for the holders that live on a
remote core.

The blocking chain can cross cores (a client on core 0 blocked on a server on
core 1 blocked on a server on core 2); each link is boosted on its own home core
via `pipBoostWithWake`, and the SGIs accumulate so the runtime dispatch (SM5.I)
fires one `.reschedule` per distinct remote core touched.  As in
`propagatePriorityInheritance`, `blockingServer` is read from the *pre-mutation*
state (boost updates never touch `ipcState`, so the chain topology is fixed —
AF1-J).  Functionally identical for propagation and reversion (both recompute
from current `waitersOf`), matching `revert_eq_propagate`. -/
def propagatePipChainCrossCore (st : SystemState) (startTid : ThreadId)
    (executingCore : CoreId) (fuel : Nat := st.objects.size)
    : SystemState × List (CoreId × SgiKind) :=
  match fuel with
  | 0 => (st, [])
  | fuel' + 1 =>
    let res := pipBoostWithWake st startTid executingCore
    let here : List (CoreId × SgiKind) := match res.2 with | some s => [s] | none => []
    match blockingServer st startTid with
    | some nextServer =>
      let tailRes := propagatePipChainCrossCore res.1 nextServer executingCore fuel'
      (tailRes.1, here ++ tailRes.2)
    | none => (res.1, here)

/-- **Re-propagate inheritance after a waiter's own priority changed.**

A server's `pipBoost` is the maximum effective priority of the threads
reply-blocked on it (`computeMaxWaiterPriority`), so it is a function of every
waiter's priority, not only of who is waiting.  The IPC paths that change *who*
waits (call, reply, cancellation, timeout) re-run the chain walk; a write to a
waiter's *priority* must too, or the server keeps the boost its waiter had
before: a raise leaves the server under-boosted (the priority-inversion bound
fails for the raised waiter), and a drop leaves it over-boosted until some other
IPC event happens to re-walk the chain.

`tid` is the thread whose priority was written.  Its own `pipBoost` reads its
waiters, not its own base, so it needs no update; the walk starts at the server
`tid` is blocked on and climbs the chain from there.  `blockingServer` reads the
state handed in, which a priority write does not change (it never touches
`ipcState`).  The walk's SGIs are dropped: each boost raises the reschedule
flag of the core it affects (`updatePipBoostOnCore`'s `markKeyChangeFor`), and
the syscall seam turns the flags into SGIs.  `ec` is the core the writer runs
its scheduling work on — the executing core for the priority syscalls, the bound
thread's home core for `schedContextConfigure`, whose lock footprint is that
core's — and it steers only the dropped SGI list, never the state
(`propagatePipChainCrossCore_state_core_independent`).

`fuel` bounds the walk as every chain walk's fuel does; a caller passes its
**pre-state's** `objects.size`, so the walk and the write set its
footprint declares from that pre-state (`waiterChainWriteSet`) run the same
number of steps by construction. -/
def repropagateFromWaiter (st : SystemState) (tid : ThreadId) (ec : CoreId) (fuel : Nat) :
    SystemState :=
  match blockingServer st tid with
  | some server => (propagatePipChainCrossCore st server ec fuel).1
  | none => st

/-- WS-SM SM5.F.4: cross-core chain walk with zero fuel is identity (no boost, no SGI). -/
theorem propagatePipChainCrossCore_zero (st : SystemState) (tid : ThreadId) (ec : CoreId) :
    propagatePipChainCrossCore st tid ec 0 = (st, []) := rfl

/-- WS-SM SM5.F.4: one chain-walk step unfolding. -/
theorem propagatePipChainCrossCore_step (st : SystemState) (tid : ThreadId) (ec : CoreId)
    (n : Nat) :
    propagatePipChainCrossCore st tid ec (n + 1) =
      let res := pipBoostWithWake st tid ec
      let here : List (CoreId × SgiKind) := match res.2 with | some s => [s] | none => []
      match blockingServer st tid with
      | some nextServer =>
        let tailRes := propagatePipChainCrossCore res.1 nextServer ec n
        (tailRes.1, here ++ tailRes.2)
      | none => (res.1, here) := rfl

/-- WS-ZA ZA4.7: the chain walk's state alone.  The next holder is read before
the boost consumes the state, and each boost is the holder's home-core
`updatePipBoostOnCore` with no SGI decision beside it, so nothing holds a state
across a boost. -/
def propagatePipChainStateWalk (st : SystemState) (startTid : ThreadId) : Nat → SystemState
  | 0 => st
  | fuel' + 1 =>
    match blockingServer st startTid with
    | some nextServer =>
      propagatePipChainStateWalk
        (updatePipBoostOnCore st (determineTargetCore st startTid) startTid) nextServer fuel'
    | none => updatePipBoostOnCore st (determineTargetCore st startTid) startTid

/-- WS-ZA ZA4.7: the chain walk's SGI list alone, as the specification builds
it. -/
def propagatePipChainSgis (st : SystemState) (startTid : ThreadId) (executingCore : CoreId) :
    Nat → List (CoreId × SgiKind)
  | 0 => []
  | fuel' + 1 =>
    let res := pipBoostWithWake st startTid executingCore
    let here : List (CoreId × SgiKind) := match res.2 with | some s => [s] | none => []
    match blockingServer st startTid with
    | some nextServer => here ++ propagatePipChainSgis res.1 nextServer executingCore fuel'
    | none => here

/-- WS-ZA ZA4.7: the compiled `propagatePipChainCrossCore`, its two halves
walked apart.  Inlined, so a caller that keeps only the state (every executed
caller does) compiles to `propagatePipChainStateWalk` and builds no SGI list. -/
@[inline] def propagatePipChainCrossCoreImpl (st : SystemState) (startTid : ThreadId)
    (executingCore : CoreId) (fuel : Nat := st.objects.size) :
    SystemState × List (CoreId × SgiKind) :=
  (propagatePipChainStateWalk st startTid fuel,
   propagatePipChainSgis st startTid executingCore fuel)

theorem propagatePipChainCrossCore_eq_walks (st : SystemState) (startTid : ThreadId)
    (ec : CoreId) (fuel : Nat) :
    propagatePipChainCrossCore st startTid ec fuel =
      (propagatePipChainStateWalk st startTid fuel, propagatePipChainSgis st startTid ec fuel) := by
  induction fuel generalizing st startTid with
  | zero => rfl
  | succ n ih =>
    rw [propagatePipChainCrossCore_step]
    simp only [propagatePipChainStateWalk, propagatePipChainSgis]
    cases blockingServer st startTid with
    | none => rfl
    | some nx => simp only [ih]; rfl

@[csimp] theorem propagatePipChainCrossCore_eq_impl :
    @propagatePipChainCrossCore = @propagatePipChainCrossCoreImpl := by
  funext st startTid ec fuel
  exact propagatePipChainCrossCore_eq_walks st startTid ec fuel

/-- The executing core steers only the chain walk's SGI list, never its state:
each step's boost is `updatePipBoostOnCore` at the holder's home core
(`determineTargetCore`), and `executingCore` is read only by the
"is the home core remote?" SGI decision.  So a caller that discards the SGIs
(`.1`) may pass any core and commits the same state — the fact the `.replyRecv`
arm's donation return relies on when it names the core the syscall runs on. -/
theorem propagatePipChainCrossCore_state_core_independent (st : SystemState)
    (tid : ThreadId) (c c' : CoreId) (fuel : Nat) :
    (propagatePipChainCrossCore st tid c fuel).1
      = (propagatePipChainCrossCore st tid c' fuel).1 := by
  induction fuel generalizing st tid with
  | zero => rfl
  | succ n ih =>
    rw [propagatePipChainCrossCore_step, propagatePipChainCrossCore_step]
    have hBoost : (pipBoostWithWake st tid c).1 = (pipBoostWithWake st tid c').1 := rfl
    cases blockingServer st tid with
    | none => exact hBoost
    | some next => simp only []; rw [hBoost]; exact ih _ _

/-- WS-SM SM5.F.2: `updatePipBoostOnCore` does not change `objects[oid]?` for any
`oid ≠ tid.toObjId`, off the run-queue links its bucket re-key rewrites
(WS-ZA ZA4.5). -/
theorem updatePipBoostOnCore_objects_ne (st : SystemState) (c : CoreId) (tid : ThreadId)
    (oid : ObjId) (hNe : ¬(tid.toObjId == oid) = true) (hInv : st.objects.invExt) :
    ((updatePipBoostOnCore st c tid).objects[oid]?).map KernelObject.withoutRunLinks
      = (st.objects[oid]?).map KernelObject.withoutRunLinks := by
  rw [updatePipBoostOnCore_objectsAgreeOffRunLinks st c tid oid,
    pipBoostWrite_objects_ne st tid oid hNe hInv]

/-- WS-SM SM5.F.2: `updatePipBoostOnCore` never writes any core's `current` slot. -/
theorem updatePipBoostOnCore_currentOnCore (st : SystemState) (c c' : CoreId)
    (tid : ThreadId) :
    (updatePipBoostOnCore st c tid).scheduler.currentOnCore c'
      = st.scheduler.currentOnCore c' := by
  simp only [updatePipBoostOnCore]
  repeat' split
  all_goals simp [SystemState.rewriteObject_scheduler]

/-- WS-SM SM5.F.2: `pipBoostWithWake`'s state component is the per-core boost on the
holder's home core. -/
@[simp] theorem pipBoostWithWake_state (st : SystemState) (tid : ThreadId) (ec : CoreId) :
    (pipBoostWithWake st tid ec).1 = updatePipBoostOnCore st (determineTargetCore st tid) tid := rfl

/-- WS-SM SM5.F.2: `pipBoostWithWake` preserves the object-store invariant. -/
theorem pipBoostWithWake_preserves_objects_invExt (st : SystemState) (tid : ThreadId)
    (ec : CoreId) (hInv : st.objects.invExt) :
    (pipBoostWithWake st tid ec).1.objects.invExt := by
  rw [pipBoostWithWake_state]
  exact updatePipBoostOnCore_preserves_objects_invExt st _ tid hInv

/-- WS-SM SM5.F.2: a PIP boost of a thread with no TCB is the identity — the def's
fallthrough arm returns `st`. -/
theorem updatePipBoostOnCore_eq_self_of_getTcb?_none (st : SystemState) (c : CoreId)
    (tid : ThreadId) (hNone : st.getTcb? tid = none) :
    updatePipBoostOnCore st c tid = st := by
  -- The transition discriminates on the witnessed lookup, whose `none` arm is
  -- exactly this hypothesis, so the proof is the rewrite rather than a split
  -- through the accessor's definition.
  unfold updatePipBoostOnCore
  rw [SystemState.getTcbWitnessed?_eq_none hNone]

/-- WS-SM SM5.F.4: the cross-core donation chain walk preserves the object-store
invariant — each link is a `pipBoostWithWake` boost (an `invExt`-preserving TCB
`insert`), folded along the chain.

(WS-RR RR2.17: moved here from the per-core layer, which sits above `Kernel.API`
in the import graph and so cannot be read by the cancellation surface that needs
it.  The induction runs on `propagatePipChainCrossCore_step` directly.) -/
theorem propagatePipChainCrossCore_preserves_objects_invExt (st : SystemState)
    (tid : ThreadId) (ec : CoreId) (fuel : Nat) (hInv : st.objects.invExt) :
    (propagatePipChainCrossCore st tid ec fuel).1.objects.invExt := by
  induction fuel generalizing st tid with
  | zero => rw [propagatePipChainCrossCore_zero]; exact hInv
  | succ n ih =>
    rw [propagatePipChainCrossCore_step]
    have hNext := pipBoostWithWake_preserves_objects_invExt st tid ec hInv
    cases blockingServer st tid with
    | none => exact hNext
    | some nextServer => exact ih _ nextServer hNext

/-- WS-ZA ZA4.5: the chain walk keeps the run queues in agreement with the links,
one boost at a time. -/
theorem propagatePipChainCrossCore_runQueueStage (st : SystemState) (tid : ThreadId)
    (ec : CoreId) (fuel : Nat) :
    SystemState.RunQueueStage st (propagatePipChainCrossCore st tid ec fuel).1 := by
  induction fuel generalizing st tid with
  | zero => rw [propagatePipChainCrossCore_zero]; exact .refl st
  | succ n ih =>
    rw [propagatePipChainCrossCore_step]
    have hNext : SystemState.RunQueueStage st (pipBoostWithWake st tid ec).1 := by
      rw [pipBoostWithWake_state]; exact updatePipBoostOnCore_runQueueStage st _ tid
    cases blockingServer st tid with
    | none => exact hNext
    | some nextServer => exact hNext.trans (ih _ nextServer)

/-- `repropagateFromWaiter` is the identity or one full chain walk — the case
split every preservation proof of it reduces to, so each property a chain walk
preserves transfers without unfolding the `match` at the call site. -/
theorem repropagateFromWaiter_cases (st : SystemState) (tid : ThreadId) (ec : CoreId)
    (fuel : Nat) :
    repropagateFromWaiter st tid ec fuel = st ∨
      ∃ server, blockingServer st tid = some server ∧
        repropagateFromWaiter st tid ec fuel =
          (propagatePipChainCrossCore st server ec fuel).1 := by
  unfold repropagateFromWaiter
  cases blockingServer st tid with
  | none => exact Or.inl rfl
  | some server => exact Or.inr ⟨server, rfl, rfl⟩

/-- Any property every chain walk preserves, `repropagateFromWaiter` preserves. -/
theorem repropagateFromWaiter_preserves (P : SystemState → Prop) (st : SystemState)
    (tid : ThreadId) (ec : CoreId) (fuel : Nat)
    (hWalk : ∀ server, blockingServer st tid = some server →
      P (propagatePipChainCrossCore st server ec fuel).1)
    (hP : P st) : P (repropagateFromWaiter st tid ec fuel) := by
  rcases repropagateFromWaiter_cases st tid ec fuel with h | ⟨server, hS, h⟩
  · rw [h]; exact hP
  · rw [h]; exact hWalk server hS

theorem repropagateFromWaiter_preserves_objects_invExt (st : SystemState) (tid : ThreadId)
    (ec : CoreId) (fuel : Nat) (hInv : st.objects.invExt) :
    (repropagateFromWaiter st tid ec fuel).objects.invExt :=
  repropagateFromWaiter_preserves (fun s => s.objects.invExt) st tid ec fuel
    (fun _ _ => propagatePipChainCrossCore_preserves_objects_invExt st _ ec _ hInv) hInv

/-- WS-ZA ZA4.5: the re-walk keeps the run queues in agreement with the links. -/
theorem repropagateFromWaiter_runQueueStage (st : SystemState) (tid : ThreadId)
    (ec : CoreId) (fuel : Nat) :
    SystemState.RunQueueStage st (repropagateFromWaiter st tid ec fuel) :=
  repropagateFromWaiter_preserves (SystemState.RunQueueStage st) st tid ec fuel
    (fun _ _ => propagatePipChainCrossCore_runQueueStage st _ ec _) (.refl st)

/-- WS-ZA ZA4.5: the boost's only object write stores a `.tcb` at a key that
already held one, and its re-key writes run-queue links only, so every object
that is not a TCB reads back unchanged in both directions. -/
theorem updatePipBoostOnCore_get_of_not_tcb_iff (st : SystemState) (c : CoreId)
    (tid : ThreadId) (hInv : st.objects.invExt) (oid : ObjId) {o : KernelObject}
    (hNot : ∀ t, o ≠ .tcb t) :
    (updatePipBoostOnCore st c tid).objects[oid]? = some o ↔ st.objects[oid]? = some o := by
  have hA := updatePipBoostOnCore_objectsAgreeOffRunLinks st c tid
  refine Iff.trans ⟨hA.get_of_not_tcb' hNot, hA.get_of_not_tcb hNot⟩ ?_
  by_cases hk : (tid.toObjId == oid) = true
  · -- The written key: the pre-state holds a TCB there, or nothing is written.
    have hEq : tid.toObjId = oid := by simpa using hk
    cases hAt : st.getTcb? tid with
    | none => rw [pipBoostWrite_eq_self_of_getTcb?_none st tid hAt]
    | some tcb =>
      obtain ⟨pb, hRef⟩ := pipBoostWrite_objects_at st tid tcb hAt hInv
      rw [← hEq, (SystemState.getTcb?_eq_some_iff _ tid _).mp hRef,
        (SystemState.getTcb?_eq_some_iff st tid tcb).mp hAt]
      exact ⟨fun h => absurd (Option.some.inj h).symm (hNot _),
        fun h => absurd (Option.some.inj h).symm (hNot _)⟩
  · rw [pipBoostWrite_objects_ne st tid oid hk hInv]

/-- **WS-RM (`v0.35.6`)**: `updatePipBoostOnCore`'s only object write stores a
`.tcb` at a key that already held one, so at every key a Reply reads back to the
*same* Reply and a SchedContext to the same SchedContext.  This is the pair the
donation-chain frame reads, stated here rather than at the chain because the
scheduler layer sits below the IPC invariant surface in the import graph. -/
theorem updatePipBoostOnCore_reply_schedContext_iff (st : SystemState) (c : CoreId)
    (tid : ThreadId) (hInv : st.objects.invExt) (oid : ObjId) :
    (∀ r : Reply, (updatePipBoostOnCore st c tid).objects[oid]? = some (.reply r) ↔
        st.objects[oid]? = some (.reply r)) ∧
    (∀ sc : SchedContext, (updatePipBoostOnCore st c tid).objects[oid]? = some (.schedContext sc) ↔
        st.objects[oid]? = some (.schedContext sc)) :=
  ⟨fun _ => updatePipBoostOnCore_get_of_not_tcb_iff st c tid hInv oid
      (fun _ e => KernelObject.noConfusion e),
   fun _ => updatePipBoostOnCore_get_of_not_tcb_iff st c tid hInv oid
      (fun _ e => KernelObject.noConfusion e)⟩

/-- WS-RR RR2.17: `updatePipBoostOnCore`'s only object write stores a `.tcb`,
so every notification the post-state holds was already there.  This is the shape
`ipcInvariant` reads (it quantifies over notifications and nothing else), and it
is what lets the suspend path's priority-inheritance stage carry the invariant
without importing the IPC layer into the scheduler. -/
theorem updatePipBoostOnCore_notification_backward (st : SystemState) (c : CoreId)
    (tid : ThreadId) (hInv : st.objects.invExt)
    (oid : ObjId) (ntfn : Notification)
    (h : (updatePipBoostOnCore st c tid).objects[oid]? = some (.notification ntfn)) :
    st.objects[oid]? = some (.notification ntfn) :=
  (updatePipBoostOnCore_get_of_not_tcb_iff st c tid hInv oid
    (fun _ e => KernelObject.noConfusion e)).mp h

/-- WS-RR RR2.17: the cross-core boost-with-wake inherits the frame — its state
component is `updatePipBoostOnCore` on the thread's home core. -/
theorem pipBoostWithWake_notification_backward (st : SystemState) (tid : ThreadId)
    (ec : CoreId) (hInv : st.objects.invExt) (oid : ObjId) (ntfn : Notification)
    (h : (pipBoostWithWake st tid ec).1.objects[oid]? = some (.notification ntfn)) :
    st.objects[oid]? = some (.notification ntfn) :=
  updatePipBoostOnCore_notification_backward st (determineTargetCore st tid) tid hInv oid ntfn h

/-- WS-RR RR2.17: the whole chain walk inherits it, by induction on the fuel. -/
theorem propagatePipChainCrossCore_notification_backward (st : SystemState) (tid : ThreadId)
    (ec : CoreId) (fuel : Nat) (hInv : st.objects.invExt) (oid : ObjId) (ntfn : Notification)
    (h : (propagatePipChainCrossCore st tid ec fuel).1.objects[oid]? = some (.notification ntfn)) :
    st.objects[oid]? = some (.notification ntfn) := by
  induction fuel generalizing st tid with
  | zero => rw [propagatePipChainCrossCore_zero] at h; exact h
  | succ n ih =>
    rw [propagatePipChainCrossCore_step] at h
    have hNext := pipBoostWithWake_preserves_objects_invExt st tid ec hInv
    revert h
    cases hB : blockingServer st tid with
    | none =>
        intro h
        exact pipBoostWithWake_notification_backward st tid ec hInv oid ntfn h
    | some nextServer =>
        intro h
        exact pipBoostWithWake_notification_backward st tid ec hInv oid ntfn
          (ih _ nextServer hNext h)

/-- **WS-RR RR8.16 (`v0.35.196`)**: `updatePipBoostOnCore` rewrites a TCB's
`pipBoost` and nothing else, backward.

The TCB-side sibling of `updatePipBoostOnCore_notification_backward` above, and
it lives here for the reason that one does: a frame over a production transition
belongs beside the transition, not in whichever module first needed it.  The
boost's only object write is the boosted holder's own
`{ tcb with pipBoost := _ }`, so at that key every other field is preserved
definitionally and at every other key the store is untouched — which is the fact
`propagatePipChainCrossCore`'s own docstring already relies on when it reads
`blockingServer` from the pre-mutation state.

Stated at the **record** rather than at one field (`v0.35.196`): the walk frames
every field but `pipBoost`, so a consumer that wants `ipcState`
(`propagatePipChainCrossCore_ipcStateFrame`) and one that wants `schedContextBinding`
(`donationOwnerFlowsToHolder`) are two instances of one proof rather than two
copies of it.  Stated pointwise rather than through `ipcStateFrame` or
`sameSchedContextBindings`, because both relations are declared in the IPC layer
and the scheduler layer is upstream of them; the relation-shaped restatements are
one application each. -/
theorem updatePipBoostOnCore_tcb_backward (st : SystemState) (c : CoreId)
    (tid : ThreadId) (hInv : st.objects.invExt) (t : ThreadId) (tcb' : TCB)
    (h : (updatePipBoostOnCore st c tid).objects[t.toObjId]? = some (.tcb tcb')) :
    ∃ tcb p, st.objects[t.toObjId]? = some (.tcb tcb) ∧
      tcb'.withoutRunLinks = { tcb with pipBoostCode := p }.withoutRunLinks := by
  -- Off the run-queue links the boost's TCB is its object write's (WS-ZA ZA4.5).
  obtain ⟨t0, h0, hE⟩ := (updatePipBoostOnCore_objectsAgreeOffRunLinks st c tid).get_tcb' h
  suffices hRef : ∃ tcb p, st.objects[t.toObjId]? = some (.tcb tcb) ∧
      t0 = { tcb with pipBoostCode := p } by
    obtain ⟨tcb, p, hPre, rfl⟩ := hRef
    exact ⟨tcb, p, hPre, hE⟩
  cases hT : st.getTcb? tid with
  | none =>
      rw [pipBoostWrite_eq_self_of_getTcb?_none st tid hT] at h0
      exact ⟨t0, t0.pipBoostCode, h0, rfl⟩
  | some tcb =>
      by_cases hEq : t.toObjId = tid.toObjId
      · obtain ⟨p, hAt⟩ := pipBoostWrite_objects_at st tid tcb hT hInv
        rw [hEq, (SystemState.getTcb?_eq_some_iff _ tid _).mp hAt] at h0
        refine ⟨tcb, p, ?_, ?_⟩
        · rw [hEq]; exact (SystemState.getTcb?_eq_some_iff st tid tcb).mp hT
        · simp only [Option.some.injEq, KernelObject.tcb.injEq] at h0
          rw [h0]
      · refine ⟨t0, t0.pipBoostCode, ?_, rfl⟩
        rw [← pipBoostWrite_objects_ne st tid t.toObjId
          (by simp only [beq_iff_eq]; exact fun e => hEq e.symm) hInv]
        exact h0

/-- WS-RR RR8.16 (`v0.35.195`, an instance of the record frame since
`v0.35.196`): the `ipcState` reading. -/
theorem updatePipBoostOnCore_tcb_ipcState_backward (st : SystemState) (c : CoreId)
    (tid : ThreadId) (hInv : st.objects.invExt) (t : ThreadId) (tcb' : TCB)
    (h : (updatePipBoostOnCore st c tid).objects[t.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[t.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState := by
  obtain ⟨tcb, p, hPre, hEq⟩ := updatePipBoostOnCore_tcb_backward st c tid hInv t tcb' h
  exact ⟨tcb, hPre, (TCB.proj_eq_of_withoutRunLinks_eq TCB.ipcState hEq).symm⟩

/-- **WS-RR RR8.16 (`v0.35.196`)**: the wake-surfacing form is the boost with an
SGI computation beside it, so it frames the same thing. -/
theorem pipBoostWithWake_tcb_backward (st : SystemState) (tid : ThreadId)
    (ec : CoreId) (hInv : st.objects.invExt) (t : ThreadId) (tcb' : TCB)
    (h : (pipBoostWithWake st tid ec).1.objects[t.toObjId]? = some (.tcb tcb')) :
    ∃ tcb p, st.objects[t.toObjId]? = some (.tcb tcb) ∧
      tcb'.withoutRunLinks = { tcb with pipBoostCode := p }.withoutRunLinks :=
  updatePipBoostOnCore_tcb_backward st (determineTargetCore st tid) tid hInv t tcb' h

/-- WS-RR RR8.16 (`v0.35.195`, an instance since `v0.35.196`): its `ipcState`
reading. -/
theorem pipBoostWithWake_tcb_ipcState_backward (st : SystemState) (tid : ThreadId)
    (ec : CoreId) (hInv : st.objects.invExt) (t : ThreadId) (tcb' : TCB)
    (h : (pipBoostWithWake st tid ec).1.objects[t.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[t.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState :=
  updatePipBoostOnCore_tcb_ipcState_backward st (determineTargetCore st tid) tid hInv t
    tcb' h

/-- **WS-RR RR8.16 (`v0.35.196`)**: and the whole chain walk inherits it by
induction on the fuel — the shape
`propagatePipChainCrossCore_notification_backward` already has for the other
object kind. -/
theorem propagatePipChainCrossCore_tcb_backward (st : SystemState)
    (tid : ThreadId) (ec : CoreId) (fuel : Nat) (hInv : st.objects.invExt)
    (t : ThreadId) (tcb' : TCB)
    (h : (propagatePipChainCrossCore st tid ec fuel).1.objects[t.toObjId]?
        = some (.tcb tcb')) :
    ∃ tcb p, st.objects[t.toObjId]? = some (.tcb tcb) ∧
      tcb'.withoutRunLinks = { tcb with pipBoostCode := p }.withoutRunLinks := by
  induction fuel generalizing st tid tcb' with
  | zero =>
      rw [propagatePipChainCrossCore_zero] at h
      exact ⟨tcb', tcb'.pipBoostCode, h, rfl⟩
  | succ n ih =>
    rw [propagatePipChainCrossCore_step] at h
    have hNext := pipBoostWithWake_preserves_objects_invExt st tid ec hInv
    revert h
    cases hB : blockingServer st tid with
    | none =>
        intro h
        exact pipBoostWithWake_tcb_backward st tid ec hInv t tcb' h
    | some nextServer =>
        intro h
        obtain ⟨mid, pMid, hMid, hEqMid⟩ := ih _ nextServer hNext tcb' h
        obtain ⟨pre, pPre, hPre, hEqPre⟩ :=
          pipBoostWithWake_tcb_backward st tid ec hInv t mid hMid
        -- `{_ with pipBoost := _}` commutes with clearing the run-queue links.
        have hSet : ∀ (u : TCB) (q : Nat),
            ({ u with pipBoostCode := q } : TCB).withoutRunLinks
              = { u.withoutRunLinks with pipBoostCode := q } := fun _ _ => rfl
        exact ⟨pre, pMid, hPre, hEqMid.trans (by rw [hSet mid pMid, hEqPre]; rfl)⟩

/-- WS-RR RR8.16 (`v0.35.195`, an instance since `v0.35.196`): its `ipcState`
reading. -/
theorem propagatePipChainCrossCore_tcb_ipcState_backward (st : SystemState)
    (tid : ThreadId) (ec : CoreId) (fuel : Nat) (hInv : st.objects.invExt)
    (t : ThreadId) (tcb' : TCB)
    (h : (propagatePipChainCrossCore st tid ec fuel).1.objects[t.toObjId]?
        = some (.tcb tcb')) :
    ∃ tcb, st.objects[t.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState := by
  obtain ⟨tcb, p, hPre, hEq⟩ :=
    propagatePipChainCrossCore_tcb_backward st tid ec fuel hInv t tcb' h
  exact ⟨tcb, hPre, (TCB.proj_eq_of_withoutRunLinks_eq TCB.ipcState hEq).symm⟩

-- ============================================================================
-- WS-RR RR2.20 — the PIP chain walk is a frame for replenish-queue affinity
-- ============================================================================

/-- WS-RR RR2.20 (frame): a PIP boost never touches any core's **replenish**
queue.  Its only scheduler write is the boosted holder's run-queue bucket
migration, and `setRunQueueOnCore` leaves the replenish queue alone. -/
theorem updatePipBoostOnCore_replenishQueueOnCore (st : SystemState) (c c' : CoreId)
    (tid : ThreadId) :
    (updatePipBoostOnCore st c tid).scheduler.replenishQueueOnCore c'
      = st.scheduler.replenishQueueOnCore c' := by
  simp only [updatePipBoostOnCore]
  repeat' split
  all_goals simp [SystemState.rewriteObject_scheduler]

/-- A PIP boost writes no release-queue slot. -/
theorem updatePipBoostOnCore_releaseSlots (st : SystemState) (c : CoreId) (tid : ThreadId) :
    (updatePipBoostOnCore st c tid).scheduler.releaseSlots = st.scheduler.releaseSlots := by
  simp only [updatePipBoostOnCore]
  repeat' split
  all_goals first
    | rfl
    | (rw [markKeyChangeFor_releaseSlots]
       first | rfl | (rw [SystemState.runRequeueOnCore_scheduler]; rfl))

/-- WS-RR RR2.20 (frame): a PIP boost never changes any SchedContext.  Its only
object write stores a `.tcb` at the holder's slot — a slot that already held a
`.tcb`, since the write is guarded on reading one there — so `getSchedContext?`
answers `none` at that slot in both states and is untouched everywhere else. -/
theorem updatePipBoostOnCore_getSchedContext? (st : SystemState) (c : CoreId)
    (tid : ThreadId) (hInv : st.objects.invExt) (scId : SchedContextId) :
    (updatePipBoostOnCore st c tid).getSchedContext? scId = st.getSchedContext? scId := by
  have hIff := fun sc : SchedContext => updatePipBoostOnCore_get_of_not_tcb_iff st c tid hInv
    scId.toObjId (o := .schedContext sc) (fun _ e => KernelObject.noConfusion e)
  cases h : st.getSchedContext? scId with
  | some sc =>
    exact (SystemState.getSchedContext?_eq_some_iff _ scId sc).mpr
      ((hIff sc).mpr ((SystemState.getSchedContext?_eq_some_iff st scId sc).mp h))
  | none =>
    cases h' : (updatePipBoostOnCore st c tid).getSchedContext? scId with
    | none => rfl
    | some sc =>
      rw [(SystemState.getSchedContext?_eq_some_iff st scId sc).mpr
        ((hIff sc).mp ((SystemState.getSchedContext?_eq_some_iff _ scId sc).mp h'))] at h
      cases h

/-- WS-RR RR2.20 (frame): a PIP boost never moves a thread's home core.  It
rewrites exactly one TCB and only in `pipBoost`, and `determineTargetCore` reads
only `cpuAffinity`. -/
theorem updatePipBoostOnCore_determineTargetCore (st : SystemState) (c : CoreId)
    (tid t : ThreadId) (hInv : st.objects.invExt) :
    determineTargetCore (updatePipBoostOnCore st c tid) t = determineTargetCore st t := by
  rw [determineTargetCore_of_objectsAgreeOffRunLinks
    (updatePipBoostOnCore_objectsAgreeOffRunLinks st c tid) t]
  refine determineTargetCore_congr st (pipBoostWrite st tid) t ?_
  by_cases hEq : (tid.toObjId == t.toObjId) = true
  · have hId : tid.toObjId = t.toObjId := by simpa using hEq
    obtain rfl : tid = t := SeLe4n.ThreadId.toObjId_injective _ _ hId
    cases hT : st.getTcb? tid with
    | none => rw [pipBoostWrite_eq_self_of_getTcb?_none st tid hT, hT]
    | some tcb =>
      obtain ⟨p, hPost⟩ := pipBoostWrite_objects_at st tid tcb hT hInv
      rw [hPost]
      rfl
  · have hRaw := pipBoostWrite_objects_ne st tid t.toObjId hEq hInv
    have hTcb : (pipBoostWrite st tid).getTcb? t = st.getTcb? t := by
      unfold SystemState.getTcb?; rw [hRaw]
    rw [hTcb]

/-- WS-RR RR2.20: the whole cross-core chain walk is a frame for the three
readings `replenishQueueAffinityConsistentOnCore` makes — the replenish queue,
`getSchedContext?` and `determineTargetCore` — by induction on the fuel. -/
theorem propagatePipChainCrossCore_replenish_readings (st : SystemState) (tid : ThreadId)
    (ec : CoreId) (fuel : Nat) (hInv : st.objects.invExt) :
    (∀ c, (propagatePipChainCrossCore st tid ec fuel).1.scheduler.replenishQueueOnCore c
        = st.scheduler.replenishQueueOnCore c)
    ∧ (∀ scId, (propagatePipChainCrossCore st tid ec fuel).1.getSchedContext? scId
        = st.getSchedContext? scId)
    ∧ (∀ t, determineTargetCore (propagatePipChainCrossCore st tid ec fuel).1 t
        = determineTargetCore st t) := by
  induction fuel generalizing st tid with
  | zero => rw [propagatePipChainCrossCore_zero]; exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | succ n ih =>
    rw [propagatePipChainCrossCore_step]
    have hStep : (pipBoostWithWake st tid ec).1
        = updatePipBoostOnCore st (determineTargetCore st tid) tid := rfl
    have hNext : (pipBoostWithWake st tid ec).1.objects.invExt :=
      pipBoostWithWake_preserves_objects_invExt st tid ec hInv
    have hHere : (∀ c, (pipBoostWithWake st tid ec).1.scheduler.replenishQueueOnCore c
          = st.scheduler.replenishQueueOnCore c)
        ∧ (∀ scId, (pipBoostWithWake st tid ec).1.getSchedContext? scId
          = st.getSchedContext? scId)
        ∧ (∀ t, determineTargetCore (pipBoostWithWake st tid ec).1 t
          = determineTargetCore st t) := by
      rw [hStep]
      exact ⟨fun c => updatePipBoostOnCore_replenishQueueOnCore st _ c tid,
             fun scId => updatePipBoostOnCore_getSchedContext? st _ tid hInv scId,
             fun t => updatePipBoostOnCore_determineTargetCore st _ tid t hInv⟩
    cases hB : blockingServer st tid with
    | none => exact hHere
    | some nextServer =>
        obtain ⟨hR, hS, hT⟩ := ih (pipBoostWithWake st tid ec).1 nextServer hNext
        exact ⟨fun c => (hR c).trans (hHere.1 c),
               fun scId => (hS scId).trans (hHere.2.1 scId),
               fun t => (hT t).trans (hHere.2.2 t)⟩

/-- **WS-RR RR8.12 Cut C3a (frame)**: the whole cross-core chain walk writes **no
replenish queue**, on any core, under no hypothesis at all — each step's only
scheduler write is a run-queue bucket migration
(`updatePipBoostOnCore_replenishQueueOnCore`).

The first component of `propagatePipChainCrossCore_replenish_readings` without that
theorem's object-store hypothesis, which its other two components genuinely need and
this one never did.  Stated on its own because the footprint exactness licences that
read it — `endpointCallCrossCoreDispatch_replenishQueueOnCore_of_no_donation` and its
`.reply` sibling — are claims about what a transition *writes*, and a claim about a
write should not have to assume the invariant the transition preserves. -/
theorem propagatePipChainCrossCore_replenishQueueOnCore (st : SystemState) (tid : ThreadId)
    (ec : CoreId) (fuel : Nat) (c : CoreId) :
    (propagatePipChainCrossCore st tid ec fuel).1.scheduler.replenishQueueOnCore c
      = st.scheduler.replenishQueueOnCore c := by
  induction fuel generalizing st tid with
  | zero => rw [propagatePipChainCrossCore_zero]
  | succ n ih =>
    rw [propagatePipChainCrossCore_step]
    have hStep : (pipBoostWithWake st tid ec).1
        = updatePipBoostOnCore st (determineTargetCore st tid) tid := rfl
    have hHere : (pipBoostWithWake st tid ec).1.scheduler.replenishQueueOnCore c
        = st.scheduler.replenishQueueOnCore c := by
      rw [hStep]; exact updatePipBoostOnCore_replenishQueueOnCore st _ c tid
    cases hB : blockingServer st tid with
    | none => exact hHere
    | some nextServer =>
        exact (ih (pipBoostWithWake st tid ec).1 nextServer).trans hHere

/-- The cross-core chain walk writes no release-queue slot. -/
theorem propagatePipChainCrossCore_releaseSlots (st : SystemState) (tid : ThreadId)
    (ec : CoreId) (fuel : Nat) :
    (propagatePipChainCrossCore st tid ec fuel).1.scheduler.releaseSlots
      = st.scheduler.releaseSlots := by
  induction fuel generalizing st tid with
  | zero => rw [propagatePipChainCrossCore_zero]
  | succ n ih =>
    rw [propagatePipChainCrossCore_step]
    have hHere : (pipBoostWithWake st tid ec).1.scheduler.releaseSlots
        = st.scheduler.releaseSlots := updatePipBoostOnCore_releaseSlots st _ tid
    cases hB : blockingServer st tid with
    | none => exact hHere
    | some nextServer => exact (ih (pipBoostWithWake st tid ec).1 nextServer).trans hHere

/-- The waiter-side re-walk moves no reservation either. -/
theorem repropagateFromWaiter_replenishQueueOnCore (st : SystemState) (tid : ThreadId)
    (ec : CoreId) (fuel : Nat) (c : CoreId) :
    (repropagateFromWaiter st tid ec fuel).scheduler.replenishQueueOnCore c
      = st.scheduler.replenishQueueOnCore c :=
  repropagateFromWaiter_preserves
    (fun s => s.scheduler.replenishQueueOnCore c = st.scheduler.replenishQueueOnCore c) st tid
    ec fuel (fun server _ => propagatePipChainCrossCore_replenishQueueOnCore st server ec _ c)
    rfl

-- ============================================================================
-- §  WS-RR RR8.12 (Cut 4) — the walk's scheduler frames
-- ============================================================================
--
-- The two facts a consumer needs to say that the chain reversion does not
-- move a thread it is not about: run-queue membership and the `current` slots.
-- They live here, beside the walk, because the suspend pipeline's placement
-- payoff (`suspendThreadOnCore_holder_unplaced`, `v0.35.158`;
-- `suspendThreadOnCore_holder_still_placed` until then) is stated in
-- `IPC/CrossCore/Cancellation.lean`, which `IPC/Invariant/FaultProgress.lean` —
-- where the current-slot frame used to sit — imports transitively.  A shared
-- answer must be reachable from every asker, and the walk's own module is the
-- layer both can see.
--
-- `v0.35.158`: the third fact this section carried — the resolvability of a TCB
-- across the walk (`updatePipBoostOnCore_getTcb?_isSome`,
-- `pipBoostWithWake_getTcb?_isSome`, `propagatePipChainCrossCore_getTcb?_isSome`)
-- — is retired with the placed-direction payoff that was its only consumer: a
-- scheduling point re-enqueues an outgoing thread only when its TCB resolves, so
-- the placed direction had to carry resolvability forward; the unplaced direction
-- never consults the holder's TCB.

/-- **WS-RR RR8.12**: one walk step leaves every thread's run-queue *membership*
exactly where it was, on every core — the lift of
`updatePipBoostOnCore_mem_runQueueOnCore` to the walk's step.  A boost migrates a
bucket; it neither admits nor drops a member. -/
theorem pipBoostWithWake_queuedOn (st : SystemState) (tid x : ThreadId)
    (ec c' : CoreId) (hInv : st.objects.invExt) :
    (pipBoostWithWake st tid ec).1.queuedOn c' x = st.queuedOn c' x := by
  rw [pipBoostWithWake_state]
  exact updatePipBoostOnCore_queuedOn st _ c' tid x hInv

/-- **WS-RR RR8.12**: and so does the whole walk, by induction on its fuel —
read off the threads' own links. -/
theorem propagatePipChainCrossCore_queuedOn :
    ∀ (fuel : Nat) (st : SystemState) (startTid x : ThreadId) (ec c' : CoreId),
      st.objects.invExt →
      (propagatePipChainCrossCore st startTid ec fuel).1.queuedOn c' x = st.queuedOn c' x
  | 0, st, startTid, x, ec, c', _ => by
      rw [propagatePipChainCrossCore_zero]
  | n + 1, st, startTid, x, ec, c', hInv => by
      rw [propagatePipChainCrossCore_step]
      simp only
      cases hb : blockingServer st startTid with
      | none => simpa using pipBoostWithWake_queuedOn st startTid x ec c' hInv
      | some nextServer =>
          have hTail := propagatePipChainCrossCore_queuedOn n
            (pipBoostWithWake st startTid ec).1 nextServer x ec c'
            (pipBoostWithWake_preserves_objects_invExt st startTid ec hInv)
          simp only at hTail ⊢
          rw [hTail]
          exact pipBoostWithWake_queuedOn st startTid x ec c' hInv

/-- **WS-RR RR8.12**: one walk step leaves every thread's run-queue *membership*
exactly where it was, on every core — the lift of
`updatePipBoostOnCore_mem_runQueueOnCore` to the walk's step.  A boost migrates a
bucket; it neither admits nor drops a member. -/
theorem pipBoostWithWake_mem_runQueueOnCore (st : SystemState) (tid x : ThreadId)
    (ec c' : CoreId) :
    x ∈ (pipBoostWithWake st tid ec).1.scheduler.runQueueOnCore c'
      ↔ x ∈ st.scheduler.runQueueOnCore c' := by
  rw [pipBoostWithWake_state]
  exact updatePipBoostOnCore_mem_runQueueOnCore st _ c' tid x

/-- **WS-RR RR8.12**: and so does the whole walk, by induction on its fuel.

Stated as the biconditional rather than as the one direction the fault-progress
theorem needed (*the walk admits no new member*): the suspend pipeline's payoff
needs the other one (*the walk drops none*), and two lemmas for one question is
how they come to disagree. -/
theorem propagatePipChainCrossCore_mem_runQueueOnCore :
    ∀ (fuel : Nat) (st : SystemState) (startTid x : ThreadId) (ec c' : CoreId),
      x ∈ (propagatePipChainCrossCore st startTid ec fuel).1.scheduler.runQueueOnCore c'
        ↔ x ∈ st.scheduler.runQueueOnCore c'
  | 0, st, startTid, x, ec, c' => by
      rw [propagatePipChainCrossCore_zero]
  | n + 1, st, startTid, x, ec, c' => by
      rw [propagatePipChainCrossCore_step]
      simp only
      cases hb : blockingServer st startTid with
      | none => simpa using pipBoostWithWake_mem_runQueueOnCore st startTid x ec c'
      | some nextServer =>
          have hTail := propagatePipChainCrossCore_mem_runQueueOnCore n
            (pipBoostWithWake st startTid ec).1 nextServer x ec c'
          simp only at hTail ⊢
          rw [hTail]
          exact pipBoostWithWake_mem_runQueueOnCore st startTid x ec c'

/-- **WS-RR RR8.12**: the boost never writes any core's `current` slot — the
lift of `updatePipBoostOnCore_currentOnCore` to the walk's step. -/
theorem pipBoostWithWake_currentOnCore (st : SystemState) (tid : ThreadId)
    (ec c' : CoreId) :
    (pipBoostWithWake st tid ec).1.scheduler.currentOnCore c'
      = st.scheduler.currentOnCore c' :=
  updatePipBoostOnCore_currentOnCore st _ c' tid

/-- **WS-RR RR8.12**: the whole chain walk writes no core's `current` slot. -/
theorem propagatePipChainCrossCore_currentOnCore :
    ∀ (fuel : Nat) (st : SystemState) (startTid : ThreadId) (ec c' : CoreId),
      (propagatePipChainCrossCore st startTid ec fuel).1.scheduler.currentOnCore c'
        = st.scheduler.currentOnCore c'
  | 0, st, startTid, ec, c' => by
      rw [propagatePipChainCrossCore_zero]
  | n + 1, st, startTid, ec, c' => by
      rw [propagatePipChainCrossCore_step]
      simp only
      cases hb : blockingServer st startTid with
      | none => simpa using pipBoostWithWake_currentOnCore st startTid ec c'
      | some nextServer =>
          have hTail := propagatePipChainCrossCore_currentOnCore n
            (pipBoostWithWake st startTid ec).1 nextServer ec c'
          simp only at hTail ⊢
          rw [hTail]
          exact pipBoostWithWake_currentOnCore st startTid ec c'

-- ============================================================================
-- WS-RR RR8.16 (`v0.35.197`) — the walk keeps every run queue duplicate-free,
-- and resolves every thread the pre-state resolved
-- ============================================================================
--
-- Register row 85's closure needs `schedulerInvariantBase_smp` across the two
-- cross-core IPC chains, and the walk is the one step of each that writes a run
-- queue.  Two of the base invariant's three conjuncts already have their facts
-- here (`_currentOnCore` gives the current slot, `_mem_runQueueOnCore` gives
-- membership); these are the two that were missing.
--
-- Both are the `wellFormed` family's shape one predicate over, for the same
-- reason: the boost migrates a bucket by a `remove` followed by an `insert`,
-- and every other core's queue is untouched.

/-- WS-RR RR8.16 (`v0.35.197`): the per-core boost keeps every core's run queue
duplicate-free. -/
theorem updatePipBoostOnCore_runQueueUniqueOnCore (st : SystemState)
    (c : CoreId) (tid : ThreadId) (c' : CoreId)
    (h : (st.scheduler.runQueueOnCore c').toList.Nodup) :
    ((updatePipBoostOnCore st c tid).scheduler.runQueueOnCore c').toList.Nodup := by
  simp only [updatePipBoostOnCore]
  split
  · split
    · exact h
    · split
      · split
        · rw [markKeyChangeFor_runQueueOnCore, SystemState.runRequeueOnCore_scheduler,
            SystemState.rewriteObject_scheduler]
          by_cases hcc : c = c'
          · subst hcc
            rw [SchedulerState.setRunQueueOnCore_runQueueOnCore_self]
            exact RunQueue.toList_nodup _
          · rw [SchedulerState.setRunQueueOnCore_runQueueOnCore_ne _ c c' _ hcc,
              SchedulerState.setRunQueueEndsOnCore_runQueueOnCore]
            exact h
        · rw [markKeyChangeFor_runQueueOnCore]; exact h
      · rw [markKeyChangeFor_runQueueOnCore]; exact h
  · exact h

/-- WS-RR RR8.16 (`v0.35.197`): ...and so does the boost-with-wake step. -/
theorem pipBoostWithWake_runQueueUniqueOnCore (st : SystemState)
    (tid : ThreadId) (ec c' : CoreId)
    (h : (st.scheduler.runQueueOnCore c').toList.Nodup) :
    ((pipBoostWithWake st tid ec).1.scheduler.runQueueOnCore c').toList.Nodup := by
  rw [pipBoostWithWake_state]
  exact updatePipBoostOnCore_runQueueUniqueOnCore st _ tid c' h

/-- WS-RR RR8.16 (`v0.35.197`): ...and the whole walk, by induction on its fuel. -/
theorem propagatePipChainCrossCore_runQueueUniqueOnCore :
    ∀ (fuel : Nat) (st : SystemState) (startTid : ThreadId) (ec c' : CoreId),
      (st.scheduler.runQueueOnCore c').toList.Nodup →
      ((propagatePipChainCrossCore st startTid ec fuel).1.scheduler.runQueueOnCore
        c').toList.Nodup
  | 0, st, startTid, ec, c', h => by
      rw [propagatePipChainCrossCore_zero]; exact h
  | n + 1, st, startTid, ec, c', h => by
      rw [propagatePipChainCrossCore_step]
      simp only
      cases hb : blockingServer st startTid with
      | none => simpa using pipBoostWithWake_runQueueUniqueOnCore st startTid ec c' h
      | some nextServer =>
          have hTail := propagatePipChainCrossCore_runQueueUniqueOnCore n
            (pipBoostWithWake st startTid ec).1 nextServer ec c'
            (pipBoostWithWake_runQueueUniqueOnCore st startTid ec c' h)
          simpa using hTail

/-- WS-RR RR8.16 (`v0.35.197`): ...and no derivation tree. -/
theorem updatePipBoostOnCore_cdt (st : SystemState) (c : CoreId) (tid : ThreadId) :
    (updatePipBoostOnCore st c tid).cdt = st.cdt :=
  congrArg (·.cdt) (updatePipBoostOnCore_onlyObjectsSchedulerDiffer st c tid)

/-- WS-RR RR8.16 (`v0.35.197`): ...and so does the boost-with-wake step. -/
theorem pipBoostWithWake_cdt (st : SystemState) (tid : ThreadId) (ec : CoreId) :
    (pipBoostWithWake st tid ec).1.cdt = st.cdt := by
  rw [pipBoostWithWake_state]; exact updatePipBoostOnCore_cdt st _ tid

/-- WS-RR RR8.16 (`v0.35.197`): ...and the whole walk. -/
theorem propagatePipChainCrossCore_cdt :
    ∀ (fuel : Nat) (st : SystemState) (startTid : ThreadId) (ec : CoreId),
      (propagatePipChainCrossCore st startTid ec fuel).1.cdt = st.cdt
  | 0, st, startTid, ec => by rw [propagatePipChainCrossCore_zero]
  | n + 1, st, startTid, ec => by
      rw [propagatePipChainCrossCore_step]
      simp only
      cases hb : blockingServer st startTid with
      | none => simpa using pipBoostWithWake_cdt st startTid ec
      | some nextServer =>
          have hTail := propagatePipChainCrossCore_cdt n
            (pipBoostWithWake st startTid ec).1 nextServer ec
          simp only at hTail ⊢
          rw [hTail]; exact pipBoostWithWake_cdt st startTid ec

/-- WS-RR RR8.16 (`v0.35.197`): what the boost does to the object store, **at
every key**: nothing, or a TCB-for-TCB replacement.

The pointwise form `updatePipBoostOnCore_tcb_backward` cannot supply, and the
one the capability bundle's frame consumes: that frame asks what the post-state
holds at a key the *pre*-state may or may not have written, so a backward
reading (post is a TCB ⟹ pre was) leaves every non-TCB key unaccounted for. -/
theorem updatePipBoostOnCore_objects_pointwise (st : SystemState) (c : CoreId)
    (tid : ThreadId) (hInv : st.objects.invExt) (oid : ObjId) :
    (updatePipBoostOnCore st c tid).objects[oid]? = st.objects[oid]? ∨
      ∃ pre post : TCB, st.objects[oid]? = some (.tcb pre) ∧
        (updatePipBoostOnCore st c tid).objects[oid]? = some (.tcb post) ∧
        post.spaceCells = pre.spaceCells ∧ post.spaceLinks = pre.spaceLinks ∧
          post.boundNotificationCode = pre.boundNotificationCode ∧
          post.taintWords = pre.taintWords := by
  -- The object write is nothing or a TCB-for-TCB rewrite, and the re-key's
  -- link writes are TCB-for-TCB (WS-ZA ZA4.5).
  have hRef : (pipBoostWrite st tid).objects[oid]? = st.objects[oid]? ∨
      ∃ pre post : TCB, st.objects[oid]? = some (.tcb pre) ∧
        (pipBoostWrite st tid).objects[oid]? = some (.tcb post) ∧
        post.spaceCells = pre.spaceCells ∧ post.spaceLinks = pre.spaceLinks ∧
          post.boundNotificationCode = pre.boundNotificationCode ∧
          post.taintWords = pre.taintWords := by
    cases hT : st.getTcb? tid with
    | none => left; rw [pipBoostWrite_eq_self_of_getTcb?_none st tid hT]
    | some tcb =>
        by_cases hEq : oid = tid.toObjId
        · subst hEq
          obtain ⟨p, hAt⟩ := pipBoostWrite_objects_at st tid tcb hT hInv
          rw [SystemState.getTcb?_eq_some_iff] at hAt
          exact Or.inr ⟨tcb, { tcb with pipBoostCode := p },
            (SystemState.getTcb?_eq_some_iff st tid tcb).mp hT, hAt, rfl, rfl, rfl, rfl⟩
        · left
          exact pipBoostWrite_objects_ne st tid oid
            (by simp only [beq_iff_eq]; exact fun e => hEq e.symm) hInv
  have hA := updatePipBoostOnCore_objectsAgreeOffRunLinks st c tid
  rcases hA.pointwise oid with
    hT | ⟨preT, postT, hPreT, hPostT⟩
  · rcases hRef with hH | ⟨preH, postH, hPreH, hPostH, hC, hL, hB, hW⟩
    · left; rw [hT, hH]
    · exact Or.inr ⟨preH, postH, hPreH, by rw [hT]; exact hPostH, hC, hL, hB, hW⟩
  · obtain ⟨t, ht, hw⟩ := hA.get_tcb' hPostT
    rw [hPreT] at ht; cases ht
    have hC : postT.spaceCells = preT.spaceCells := by simpa [TCB.withoutRunLinks] using congrArg TCB.spaceCells hw
    have hL : postT.spaceLinks = preT.spaceLinks := by simpa [TCB.withoutRunLinks] using congrArg TCB.spaceLinks hw
    have hB : postT.boundNotificationCode = preT.boundNotificationCode := by
      simpa [TCB.withoutRunLinks] using congrArg TCB.boundNotificationCode hw
    have hW : postT.taintWords = preT.taintWords := by
      simpa [TCB.withoutRunLinks, TCB.taintWords] using congrArg TCB.taintWords hw
    rcases hRef with hH | ⟨preH, postH, hPreH, hPostH, hC', hL', hB', hW'⟩
    · exact Or.inr ⟨preT, postT, by rw [← hH]; exact hPreT, hPostT, hC, hL, hB, hW⟩
    · rw [hPostH] at hPreT; cases hPreT
      exact Or.inr ⟨preH, postT, hPreH, hPostT, hC.trans hC', hL.trans hL', hB.trans hB',
        hW.trans hW'⟩

/-- WS-RR RR8.16 (`v0.35.197`): ...and so does the boost-with-wake step. -/
theorem pipBoostWithWake_objects_pointwise (st : SystemState) (tid : ThreadId)
    (ec : CoreId) (hInv : st.objects.invExt) (oid : ObjId) :
    (pipBoostWithWake st tid ec).1.objects[oid]? = st.objects[oid]? ∨
      ∃ pre post : TCB, st.objects[oid]? = some (.tcb pre) ∧
        (pipBoostWithWake st tid ec).1.objects[oid]? = some (.tcb post) ∧
        post.spaceCells = pre.spaceCells ∧ post.spaceLinks = pre.spaceLinks ∧
          post.boundNotificationCode = pre.boundNotificationCode ∧
          post.taintWords = pre.taintWords := by
  rw [pipBoostWithWake_state]
  exact updatePipBoostOnCore_objects_pointwise st _ tid hInv oid

/-- WS-RR RR8.16 (`v0.35.197`): ...and the whole walk.  The composition is the
content: a key the head step rewrote and the tail left alone is still a
TCB-for-TCB replacement, and so is one the head left alone and the tail
rewrote. -/
theorem propagatePipChainCrossCore_objects_pointwise :
    ∀ (fuel : Nat) (st : SystemState) (startTid : ThreadId) (ec : CoreId)
      (_hInv : st.objects.invExt) (oid : ObjId),
      (propagatePipChainCrossCore st startTid ec fuel).1.objects[oid]? = st.objects[oid]? ∨
        ∃ pre post : TCB, st.objects[oid]? = some (.tcb pre) ∧
          (propagatePipChainCrossCore st startTid ec fuel).1.objects[oid]?
            = some (.tcb post) ∧
          post.spaceCells = pre.spaceCells ∧ post.spaceLinks = pre.spaceLinks ∧
          post.boundNotificationCode = pre.boundNotificationCode ∧
          post.taintWords = pre.taintWords
  | 0, st, startTid, ec, _hInv, oid => by
      left; rw [propagatePipChainCrossCore_zero]
  | n + 1, st, startTid, ec, hInv, oid => by
      rw [propagatePipChainCrossCore_step]
      simp only
      have hHead := pipBoostWithWake_objects_pointwise st startTid ec hInv oid
      cases hb : blockingServer st startTid with
      | none => simpa using hHead
      | some nextServer =>
          have hTail := propagatePipChainCrossCore_objects_pointwise n
            (pipBoostWithWake st startTid ec).1 nextServer ec
            (pipBoostWithWake_preserves_objects_invExt st startTid ec hInv) oid
          simp only
          rcases hHead with hH | ⟨preH, postH, hPreH, hPostH, hC, hL, hB, hW⟩
          · rcases hTail with hT | ⟨preT, postT, hPreT, hPostT, hC', hL', hB', hW'⟩
            · left; rw [hT, hH]
            · exact Or.inr ⟨preT, postT, by rw [← hH]; exact hPreT, hPostT, hC', hL', hB', hW'⟩
          · rcases hTail with hT | ⟨preT, postT, hPreT, hPostT, hC', hL', hB', hW'⟩
            · exact Or.inr ⟨preH, postH, hPreH, by rw [hT]; exact hPostH, hC, hL, hB, hW⟩
            · rw [hPostH] at hPreT; cases hPreT
              exact Or.inr ⟨preH, postT, hPreH, hPostT, hC'.trans hC, hL'.trans hL,
                hB'.trans hB, hW'.trans hW⟩

/-- **A key whose thread keeps its context binding words** (WS-SX SX13.2): the
slot is unchanged, or a thread rewritten as a thread keeping its context word
and its owner word.  The binding-words reading the pointwise summaries above
leave out. -/
def keepsScBindingAt (st st' : SystemState) (oid : ObjId) : Prop :=
  st'.objects[oid]? = st.objects[oid]? ∨
    ∃ pre post : TCB, st.objects[oid]? = some (.tcb pre) ∧ st'.objects[oid]? = some (.tcb post) ∧
      post.scBindingScCode = pre.scBindingScCode ∧ post.scBindingOwnerCode = pre.scBindingOwnerCode

theorem keepsScBindingAt.trans {a b c : SystemState} {oid : ObjId}
    (h1 : keepsScBindingAt a b oid) (h2 : keepsScBindingAt b c oid) : keepsScBindingAt a c oid := by
  rcases h1 with h1 | ⟨p1, q1, hPre1, hPost1, s1, o1⟩ <;>
    rcases h2 with h2 | ⟨p2, q2, hPre2, hPost2, s2, o2⟩
  · exact .inl (h2.trans h1)
  · exact .inr ⟨p2, q2, by rw [← h1]; exact hPre2, hPost2, s2, o2⟩
  · exact .inr ⟨p1, q1, hPre1, by rw [h2]; exact hPost1, s1, o1⟩
  · rw [hPost1] at hPre2; cases hPre2
    exact .inr ⟨p1, q2, hPre1, hPost2, s2.trans s1, o2.trans o1⟩

/-- **The boost keeps every context binding word**: it rewrites a thread's
boost word, and its run-queue re-key writes run links alone. -/
theorem updatePipBoostOnCore_keepsScBindingAt (st : SystemState) (c : CoreId)
    (tid : ThreadId) (hInv : st.objects.invExt) (oid : ObjId) :
    keepsScBindingAt st (updatePipBoostOnCore st c tid) oid := by
  have hRef : keepsScBindingAt st (pipBoostWrite st tid) oid := by
    cases hT : st.getTcb? tid with
    | none => left; rw [pipBoostWrite_eq_self_of_getTcb?_none st tid hT]
    | some tcb =>
        by_cases hEq : oid = tid.toObjId
        · subst hEq
          obtain ⟨p, hAt⟩ := pipBoostWrite_objects_at st tid tcb hT hInv
          rw [SystemState.getTcb?_eq_some_iff] at hAt
          exact Or.inr ⟨tcb, { tcb with pipBoostCode := p },
            (SystemState.getTcb?_eq_some_iff st tid tcb).mp hT, hAt, rfl, rfl⟩
        · left
          exact pipBoostWrite_objects_ne st tid oid
            (by simp only [beq_iff_eq]; exact fun e => hEq e.symm) hInv
  have hA := updatePipBoostOnCore_objectsAgreeOffRunLinks st c tid
  refine hRef.trans ?_
  rcases hA.pointwise oid with hT | ⟨preT, postT, hPreT, hPostT⟩
  · exact .inl hT
  · obtain ⟨t, ht, hw⟩ := hA.get_tcb' hPostT
    rw [hPreT] at ht; cases ht
    exact .inr ⟨preT, postT, hPreT, hPostT,
      by simpa [TCB.withoutRunLinks] using congrArg TCB.scBindingScCode hw,
      by simpa [TCB.withoutRunLinks] using congrArg TCB.scBindingOwnerCode hw⟩

/-- ...and the whole walk. -/
theorem propagatePipChainCrossCore_keepsScBindingAt :
    ∀ (fuel : Nat) (st : SystemState) (startTid : ThreadId) (ec : CoreId)
      (_hInv : st.objects.invExt) (oid : ObjId),
      keepsScBindingAt st (propagatePipChainCrossCore st startTid ec fuel).1 oid
  | 0, st, startTid, ec, _hInv, oid => by
      left; rw [propagatePipChainCrossCore_zero]
  | n + 1, st, startTid, ec, hInv, oid => by
      rw [propagatePipChainCrossCore_step]
      simp only
      have hHead : keepsScBindingAt st (pipBoostWithWake st startTid ec).1 oid := by
        rw [pipBoostWithWake_state]; exact updatePipBoostOnCore_keepsScBindingAt st _ startTid hInv oid
      cases hb : blockingServer st startTid with
      | none => simpa using hHead
      | some nextServer =>
          exact hHead.trans (propagatePipChainCrossCore_keepsScBindingAt n
            (pipBoostWithWake st startTid ec).1 nextServer ec
            (pipBoostWithWake_preserves_objects_invExt st startTid ec hInv) oid)

/-- WS-RR RR8.16 (`v0.35.197`): the boost resolves every thread the pre-state
resolved.  Its only object write replaces a TCB with a TCB, so no key stops
holding one -- the forward reading of `updatePipBoostOnCore_tcb_backward`, which
`currentThreadValidOnCore` needs and the backward form cannot supply. -/
theorem updatePipBoostOnCore_getTcb?_isSome (st : SystemState) (c : CoreId)
    (tid : ThreadId) (hInv : st.objects.invExt) (t : ThreadId)
    (h : (st.getTcb? t).isSome) :
    ((updatePipBoostOnCore st c tid).getTcb? t).isSome := by
  rw [(updatePipBoostOnCore_objectsAgreeOffRunLinks st c tid).getTcb?_isSome t]
  cases hT : st.getTcb? tid with
  | none => rw [pipBoostWrite_eq_self_of_getTcb?_none st tid hT]; exact h
  | some tcb =>
      by_cases hEq : t.toObjId = tid.toObjId
      · obtain ⟨p, hAt⟩ := pipBoostWrite_objects_at st tid tcb hT hInv
        have : (pipBoostWrite st tid).getTcb? t = (pipBoostWrite st tid).getTcb? tid := by
          unfold SystemState.getTcb?; rw [hEq]
        rw [this, hAt]; rfl
      · have hFrame := pipBoostWrite_objects_ne st tid t.toObjId
          (by simp only [beq_iff_eq]; exact fun e => hEq e.symm) hInv
        unfold SystemState.getTcb? at h ⊢
        rw [hFrame]; exact h

/-- WS-RR RR8.16 (`v0.35.197`): ...and so does the boost-with-wake step. -/
theorem pipBoostWithWake_getTcb?_isSome (st : SystemState) (tid : ThreadId)
    (ec : CoreId) (hInv : st.objects.invExt) (t : ThreadId)
    (h : (st.getTcb? t).isSome) :
    ((pipBoostWithWake st tid ec).1.getTcb? t).isSome := by
  rw [pipBoostWithWake_state]
  exact updatePipBoostOnCore_getTcb?_isSome st _ tid hInv t h

/-- WS-RR RR8.16 (`v0.35.197`): ...and the whole walk, by induction on its fuel --
the `invExt` hypothesis threaded exactly as `_tcb_backward` threads it. -/
theorem propagatePipChainCrossCore_getTcb?_isSome :
    ∀ (fuel : Nat) (st : SystemState) (startTid : ThreadId) (ec : CoreId)
      (_hInv : st.objects.invExt) (t : ThreadId),
      (st.getTcb? t).isSome →
      ((propagatePipChainCrossCore st startTid ec fuel).1.getTcb? t).isSome
  | 0, st, startTid, ec, _hInv, t, h => by
      rw [propagatePipChainCrossCore_zero]; exact h
  | n + 1, st, startTid, ec, hInv, t, h => by
      rw [propagatePipChainCrossCore_step]
      simp only
      cases hb : blockingServer st startTid with
      | none => simpa using pipBoostWithWake_getTcb?_isSome st startTid ec hInv t h
      | some nextServer =>
          have hTail := propagatePipChainCrossCore_getTcb?_isSome n
            (pipBoostWithWake st startTid ec).1 nextServer ec
            (pipBoostWithWake_preserves_objects_invExt st startTid ec hInv) t
            (pipBoostWithWake_getTcb?_isSome st startTid ec hInv t h)
          simpa using hTail

end SeLe4n.Kernel.PriorityInheritance

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)
open SeLe4n.Kernel.PriorityInheritance

/-- SM8.B.2: **the cores a cross-core PIP chain walk may write** — the home core
of every member the walk reaches, computed from the pre-state by mirroring the
walk's own fuel recursion. The state is threaded exactly as
`propagatePipChainCrossCore` threads it, so the two agree member for member. -/
def pipChainWriteSet (st : SystemState) (startTid : SeLe4n.ThreadId)
    (executingCore : CoreId) : Nat → List CoreId
  | 0 => []
  | fuel + 1 =>
      determineTargetCore st startTid ::
        (match blockingServer st startTid with
         | some nextServer =>
             pipChainWriteSet (pipBoostWithWake st startTid executingCore).1 nextServer
               executingCore fuel
         | none => [])

/-- **The cores `repropagateFromWaiter` may write**: the chain walk's cores from
the server the waiter is blocked on, or none when it is blocked on no server. -/
def waiterChainWriteSet (st : SystemState) (tid : SeLe4n.ThreadId) (ec : CoreId)
    (fuel : Nat) : List CoreId :=
  match blockingServer st tid with
  | some server => pipChainWriteSet st server ec fuel
  | none => []

/-- **The priority-inheritance walk writes only the object store and the
scheduler.** -/
theorem propagatePipChainCrossCore_onlyObjectsSchedulerDiffer :
    ∀ (fuel : Nat) (st : SystemState) (s : SeLe4n.ThreadId) (ec : Concurrency.CoreId),
      SystemState.onlyObjectsSchedulerDiffer
        (PriorityInheritance.propagatePipChainCrossCore st s ec fuel).1 st
  | 0, st, _, _ => by rw [PriorityInheritance.propagatePipChainCrossCore_zero]; exact .refl st
  | n + 1, st, s, ec => by
    rw [PriorityInheritance.propagatePipChainCrossCore_step]
    simp only
    have h1 : SystemState.onlyObjectsSchedulerDiffer
        (PriorityInheritance.pipBoostWithWake st s ec).1 st := by
      rw [PriorityInheritance.pipBoostWithWake_state]
      exact PriorityInheritance.updatePipBoostOnCore_onlyObjectsSchedulerDiffer _ _ _
    cases PriorityInheritance.blockingServer st s with
    | none => exact h1
    | some nx => exact (propagatePipChainCrossCore_onlyObjectsSchedulerDiffer n _ nx ec).trans h1

/-- WS-UC UC3: the priority-inheritance walk never shrinks the object store. -/
theorem le_propagatePipChainCrossCore_objects_capacity :
    ∀ (fuel : Nat) (st : SystemState) (s : SeLe4n.ThreadId) (ec : Concurrency.CoreId) {n : Nat},
      n ≤ st.objects.capacity →
      n ≤ (PriorityInheritance.propagatePipChainCrossCore st s ec fuel).1.objects.capacity
  | 0, st, _, _, _, h => by rw [PriorityInheritance.propagatePipChainCrossCore_zero]; exact h
  | k + 1, st, s, ec, _, h => by
    rw [PriorityInheritance.propagatePipChainCrossCore_step]
    simp only
    have h1 := PriorityInheritance.le_updatePipBoostOnCore_objects_capacity st
      (determineTargetCore st s) s h
    rw [← PriorityInheritance.pipBoostWithWake_state] at h1
    cases PriorityInheritance.blockingServer st s with
    | none => exact h1
    | some nx => exact le_propagatePipChainCrossCore_objects_capacity k _ nx ec h1

attribute [simp] le_propagatePipChainCrossCore_objects_capacity

end SeLe4n.Kernel
