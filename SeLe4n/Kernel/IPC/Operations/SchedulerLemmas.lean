-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Operations.Endpoint

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (bootCoreId)

-- ============================================================================
-- WS-E3/H-09: Scheduler lemmas for removeRunnable and ensureRunnable
-- ============================================================================

/-- WS-SM SM4.B phase-2 frame lemma: `removeRunnable` writes core `bootCoreId`'s
run-queue slot to `remove tid`. -/
@[simp] theorem removeRunnable_runQueueOnCore
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    ((removeRunnable st tid).scheduler.runQueueOnCore bootCoreId) =
      (st.scheduler.runQueueOnCore bootCoreId).remove tid := by
  simp [removeRunnable]

theorem removeRunnable_scheduler_current
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    ((removeRunnable st tid).scheduler.currentOnCore bootCoreId) =
      if (st.scheduler.currentOnCore bootCoreId) = some tid then none else (st.scheduler.currentOnCore bootCoreId) := by
  simp [removeRunnable]

theorem removeRunnable_mem
    (st : SystemState) (tid x : SeLe4n.ThreadId) :
    x ∈ ((removeRunnable st tid).scheduler.runQueueOnCore bootCoreId) ↔
    x ∈ (st.scheduler.runQueueOnCore bootCoreId) ∧ x ≠ tid := by
  rw [removeRunnable_runQueueOnCore]
  exact RunQueue.mem_remove (st.scheduler.runQueueOnCore bootCoreId) tid x

/-- WS-G4: Flat-list version of `removeRunnable_mem` for proof compatibility.
    Works with `.runnable` (= `runQueue.toList`) instead of `.runQueue` (HashSet). -/
theorem removeRunnable_runnable_mem
    (st : SystemState) (tid x : SeLe4n.ThreadId) :
    x ∈ (removeRunnable st tid).scheduler.runnable ↔
    x ∈ st.scheduler.runnable ∧ x ≠ tid := by
  simp only [SchedulerState.runnable, removeRunnable_runQueueOnCore, RunQueue.toList_remove,
    List.mem_filter, ne_eq, decide_eq_true_eq]

theorem removeRunnable_nodup
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hNodup : st.scheduler.runnable.Nodup) :
    (removeRunnable st tid).scheduler.runnable.Nodup := by
  simp only [SchedulerState.runnable, removeRunnable_runQueueOnCore, RunQueue.toList_remove] at *
  exact hNodup.sublist List.filter_sublist

theorem ensureRunnable_scheduler_current
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    ((ensureRunnable st tid).scheduler.currentOnCore bootCoreId) = (st.scheduler.currentOnCore bootCoreId) := by
  unfold ensureRunnable
  split
  · rfl
  · split
    · split
      · simp [SystemState.runEnqueueAdmitted_scheduler]
      · rfl
    · rfl

theorem ensureRunnable_mem_self
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hTcb : ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb))
    (hAdm : st.runEnqueueAdmits bootCoreId tid = true) :
    (ensureRunnable st tid).queuedOn bootCoreId tid = true := by
  obtain ⟨tcb, hTcb⟩ := hTcb
  -- AN10-B: post-migration `ensureRunnable` reads via `getTcb?`; bridge
  -- from the raw lookup hypothesis via the iff lemma.
  have hTcbTyped : st.getTcb? tid = some tcb :=
    (SystemState.getTcb?_eq_some_iff st tid tcb).mpr hTcb
  unfold ensureRunnable
  split
  · assumption
  · simp only [hTcbTyped]
    show (st.runEnqueueAdmitted bootCoreId tid tcb.boostedPriority).queuedOn bootCoreId tid = true
    rw [SystemState.runEnqueueAdmitted_queuedOn, if_pos rfl, hTcbTyped]
    simp

theorem ensureRunnable_mem_old
    (st : SystemState) (tid x : SeLe4n.ThreadId)
    (hMem : x ∈ (st.scheduler.runQueueOnCore bootCoreId)) :
    x ∈ ((ensureRunnable st tid).scheduler.runQueueOnCore bootCoreId) := by
  unfold ensureRunnable
  split
  · exact hMem
  · split
    · split
      · simp only [SchedulerState.markReschedulePendingOnCore_runQueueOnCore, SystemState.runEnqueueAdmitted_scheduler, SchedulerState.setRunQueueOnCore_runQueueOnCore_self]
        rw [RunQueue.mem_insert]; exact Or.inl hMem
      · exact hMem
    · exact hMem

/-- WS-G4: Flat-list version of `ensureRunnable_mem_old` for proof compatibility.
    Works with `.runnable` (= `runQueue.toList`) instead of `.runQueue` (HashSet). -/
theorem ensureRunnable_runnable_mem_old
    (st : SystemState) (tid x : SeLe4n.ThreadId)
    (hMem : x ∈ st.scheduler.runnable) :
    x ∈ (ensureRunnable st tid).scheduler.runnable := by
  unfold ensureRunnable
  split
  · exact hMem
  · rename_i hNotMem
    split
    · rename_i tcb hTcb
      split
      · simp only [SchedulerState.runnable, SchedulerState.markReschedulePendingOnCore_runQueueOnCore, SystemState.runEnqueueAdmitted_scheduler, SchedulerState.setRunQueueOnCore_runQueueOnCore_self]
        rw [RunQueue.toList_insert]
        split
        · exact hMem
        · exact List.mem_append_left _ hMem
      · exact hMem
    · exact hMem

theorem ensureRunnable_nodup
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hNodup : st.scheduler.runnable.Nodup) :
    (ensureRunnable st tid).scheduler.runnable.Nodup := by
  unfold ensureRunnable
  split
  · exact hNodup
  · rename_i hNotMem
    split
    · rename_i tcb hTcb
      split
      · simp only [SchedulerState.runnable, SchedulerState.markReschedulePendingOnCore_runQueueOnCore, SystemState.runEnqueueAdmitted_scheduler, SchedulerState.setRunQueueOnCore_runQueueOnCore_self]
        exact RunQueue.toList_nodup _
      · exact hNodup
    · exact hNodup

/-- Alias referencing the canonical `ThreadId.toObjId_injective` in Prelude. -/
theorem threadId_toObjId_injective {a b : SeLe4n.ThreadId}
    (h : a.toObjId = b.toObjId) : a = b :=
  SeLe4n.ThreadId.toObjId_injective a b h

/-- AK1-E (I-M03): `ensureRunnable` inserts `tid` at its PIP-effective
    priority — i.e., `tcb.boostedPriority`, which is
    `max tcb.priority (tcb.pipBoost.getD 0)`. For threads without a PIP
    boost this equals `tcb.priority`; for PIP-boosted threads it uses
    the boosted priority. This is the operational witness that wake
    paths (notification signal, endpoint rendezvous, reply wake) honor
    priority inheritance — matching the AI3-A pattern for
    yield/timer/switch. -/
theorem ensureRunnable_inserts_at_effective_priority
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hNotQ : st.queuedOn bootCoreId tid = false)
    (hTcb : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hAdm : st.runEnqueueAdmits bootCoreId tid = true) :
    ((ensureRunnable st tid).scheduler.runQueueOnCore bootCoreId) =
      (st.scheduler.runQueueOnCore bootCoreId).insert tid tcb.boostedPriority := by
  -- AN10-B: post-migration `ensureRunnable` reads via `getTcb?`.
  have hTcbTyped : st.getTcb? tid = some tcb :=
    (SystemState.getTcb?_eq_some_iff st tid tcb).mpr hTcb
  unfold ensureRunnable
  rw [if_neg (by simp [hNotQ])]
  simp only [hTcbTyped, hAdm, if_true, SchedulerState.markReschedulePendingOnCore_runQueueOnCore, SystemState.runEnqueueAdmitted_scheduler, SchedulerState.setRunQueueOnCore_runQueueOnCore_self]

/-- AK1-E (I-M03): PIP-boosted threads are inserted at their boosted
    priority (not their base priority) when awakened via `ensureRunnable`.
    This is the corollary of `ensureRunnable_inserts_at_effective_priority`
    specialised to the case where `tcb.pipBoost = some boost ∧ tcb.priority < boost`. -/
theorem ensureRunnable_honors_pipBoost
    (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hNotQ : st.queuedOn bootCoreId tid = false)
    (hTcb : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hAdm : st.runEnqueueAdmits bootCoreId tid = true)
    (boost : SeLe4n.Priority)
    (hBoost : tcb.pipBoost = some boost) :
    ((ensureRunnable st tid).scheduler.runQueueOnCore bootCoreId) =
      (st.scheduler.runQueueOnCore bootCoreId).insert tid ⟨Nat.max tcb.priority.val boost.val⟩ := by
  rw [ensureRunnable_inserts_at_effective_priority st tid tcb hNotQ hTcb hAdm]
  congr 1
  -- Since `v0.35.28` the reading goes through `TCB.boostedPriority` and
  -- `Priority.raisedBy`, both transparent to `simp`, so the boost hypothesis
  -- reduces it exactly as `rw [hBoost]` reduced the inline `match`.
  simp [hBoost]

/-- WS-E3/H-09: If `storeTcbIpcState st tid ipc` succeeds and the post-state has a TCB
    at `tid.toObjId`, then that TCB has `ipcState = ipc`. Covers both the case where
    lookupTcb found an existing TCB (which was updated) and the no-op case (which leads
    to contradiction since lookupTcb failing means no TCB at tid). -/
theorem storeTcbIpcState_ipcState_eq
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (ipc : ThreadIpcState)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcState st tid ipc = .ok st')
    (tcb : TCB) (hTcb : st'.objects[tid.toObjId]? = some (.tcb tcb)) :
    tcb.ipcState = ipc := by
  unfold storeTcbIpcState modifyTcb at hStep
  cases hLookup : lookupTcb st tid with
  | none =>
    simp [hLookup] at hStep
  | some tcb' =>
    simp only [hLookup] at hStep
    cases hStore : storeObject tid.toObjId (.tcb ((tcb').setIpcState ipc)) st with
    | error e => simp [hStore] at hStep
    | ok pair =>
      simp only [hStore] at hStep
      have hEq := Except.ok.inj hStep; subst hEq
      have hAt := storeObject_objects_eq' st tid.toObjId _ pair hObjInv hStore
      rw [hAt] at hTcb; cases hTcb; simp

/-- WS-E3/H-09: Reverse membership for ensureRunnable. If a thread is in the runnable
    queue after ensureRunnable, it was either already there or it is the added thread. -/
theorem ensureRunnable_mem_reverse
    (st : SystemState) (tid x : SeLe4n.ThreadId)
    (hMem : x ∈ (ensureRunnable st tid).scheduler.runnable) :
    x ∈ st.scheduler.runnable ∨ x = tid := by
  unfold ensureRunnable at hMem
  split at hMem
  · exact .inl hMem
  · rename_i hNotMem
    split at hMem
    · -- TCB case: runnable = (rq.insert tid prio).toList
      split at hMem
      · simp only [SchedulerState.runnable, SchedulerState.markReschedulePendingOnCore_runQueueOnCore, SystemState.runEnqueueAdmitted_scheduler, SchedulerState.setRunQueueOnCore_runQueueOnCore_self,
          RunQueue.mem_toList_iff_mem, RunQueue.mem_insert] at hMem ⊢
        exact hMem
      · exact .inl hMem
    · exact .inl hMem

/-- WS-E3/H-09: A thread is never in its own removeRunnable result. -/
theorem removeRunnable_not_mem_self
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    tid ∉ (removeRunnable st tid).scheduler.runnable := by
  simp only [SchedulerState.runnable, removeRunnable_runQueueOnCore]
  exact RunQueue.not_mem_remove_toList (st.scheduler.runQueueOnCore bootCoreId) tid

/-- WS-H12b: If a thread is not in the runnable queue, it remains absent after
    `ensureRunnable` on a *different* thread. Contrapositive of `ensureRunnable_mem_reverse`. -/
theorem ensureRunnable_not_mem_of_not_mem
    (st : SystemState) (tid x : SeLe4n.ThreadId)
    (hNotMem : x ∉ st.scheduler.runnable) (hNe : x ≠ tid) :
    x ∉ (ensureRunnable st tid).scheduler.runnable := by
  intro hContra
  rcases ensureRunnable_mem_reverse st tid x hContra with hOld | hEq
  · exact hNotMem hOld
  · exact hNe hEq

-- ============================================================================
-- WS-F1: Supporting lemmas for storeTcbIpcStateAndMessage / storeTcbPendingMessage
-- ============================================================================

/-- WS-H12b: If a thread is not in the runnable queue, it remains absent after
    `removeRunnable` (which only removes threads). -/
theorem removeRunnable_not_mem_of_not_mem
    (st : SystemState) (tid x : SeLe4n.ThreadId)
    (hNotMem : x ∉ st.scheduler.runnable) :
    x ∉ (removeRunnable st tid).scheduler.runnable := by
  intro hContra
  exact hNotMem ((removeRunnable_runnable_mem st tid x).mp hContra).1

/-- WS-E3/H-09: If a TCB exists at `tid.toObjId` in the pre-state, then a TCB still
    exists there after `storeTcbIpcState` (though the ipcState may have changed). -/
theorem storeTcbIpcState_tcb_exists_at_target
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (ipc : ThreadIpcState)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcState st tid ipc = .ok st')
    (_hTcb : ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb)) :
    ∃ tcb', st'.objects[tid.toObjId]? = some (.tcb tcb') := by
  unfold storeTcbIpcState modifyTcb at hStep
  cases hLookup : lookupTcb st tid with
  | none =>
    simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    cases hStore : storeObject tid.toObjId (.tcb (tcb.setIpcState ipc)) st with
    | error e => simp [hStore] at hStep
    | ok pair =>
      simp only [hStore] at hStep
      have := Except.ok.inj hStep; subst this
      exact ⟨(tcb.setIpcState ipc), storeObject_objects_eq' st tid.toObjId _ pair hObjInv hStore⟩

-- ============================================================================
-- WS-F1: Supporting lemmas for storeTcbIpcStateAndMessage / storeTcbPendingMessage
-- ============================================================================

-- WS-RR RR3.5: `storeTcbIpcStateAndMessage_preserves_objects_ne` and
-- `storeTcbIpcStateAndMessage_preserves_notification` moved UP to
-- `IPC/Operations/Endpoint.lean`, beside their `storeTcbIpcState` twins.
-- `notificationWait`'s block path now clears `pendingMessage` atomically with
-- the block, so `Endpoint.lean` itself needs the frames and cannot reach a
-- module that imports it.  Every consumer here resolves them through that
-- import unchanged.

/-- Finding F-1: `storeTcbReceiveComplete` preserves objects at IDs other than
`tid.toObjId`.  Mirror of `storeTcbIpcStateAndMessage_preserves_objects_ne`; the
extra `pendingReceiveReply := none` in the stored TCB is invisible to a
different-ObjId read. -/
theorem storeTcbReceiveComplete_preserves_objects_ne
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (msg : Option IpcMessage)
    (oid : SeLe4n.ObjId) (hNe : oid ≠ tid.toObjId)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbReceiveComplete st tid msg = .ok st') :
    st'.objects[oid]? = st.objects[oid]? :=
  modifyTcb_preserves_objects_ne oid hNe hObjInv hStep

/-- WS-F1: `storeTcbIpcStateAndMessage` does not modify the scheduler. -/
theorem storeTcbIpcStateAndMessage_scheduler_eq
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st') :
    st'.scheduler = st.scheduler :=
  modifyTcb_scheduler_eq hStep

/-- `storeTcbIpcStateAndMessage` leaves the machine registers untouched. -/
theorem storeTcbIpcStateAndMessage_machine_eq
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st') :
    st'.machine = st.machine :=
  modifyTcb_machine_eq hStep

/-- Finding F-1: `storeTcbReceiveComplete` does not modify the scheduler.
Mirror of `storeTcbIpcStateAndMessage_scheduler_eq`. -/
theorem storeTcbReceiveComplete_scheduler_eq
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (msg : Option IpcMessage)
    (hStep : storeTcbReceiveComplete st tid msg = .ok st') :
    st'.scheduler = st.scheduler :=
  modifyTcb_scheduler_eq hStep

/-- WS-SM SM8.B.2: `storeTcbReceiveComplete` does not modify the machine, so no
core's banked `RegisterFile` moves.  Paired with the scheduler frame above, this
is what makes the bound-delivery badge store per-core silent. -/
theorem storeTcbReceiveComplete_machine_eq
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (msg : Option IpcMessage)
    (hStep : storeTcbReceiveComplete st tid msg = .ok st') :
    st'.machine = st.machine :=
  modifyTcb_machine_eq hStep

/-- WS-F1: `storeTcbIpcStateAndMessage` preserves endpoint objects. -/
theorem storeTcbIpcStateAndMessage_preserves_endpoint
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (epId : SeLe4n.ObjId) (ep : Endpoint)
    (hObjInv : st.objects.invExt)
    (hEp : st.objects[epId]? = some (.endpoint ep))
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st') :
    st'.objects[epId]? = some (.endpoint ep) := by
  by_cases hEq : epId = tid.toObjId
  · subst hEq
    unfold storeTcbIpcStateAndMessage modifyTcb at hStep
    have hLookup : lookupTcb st tid = none := by unfold lookupTcb SystemState.getTcb?; simp [hEp]
    simp [hLookup] at hStep
  · rw [storeTcbIpcStateAndMessage_preserves_objects_ne st st' tid ipc msg epId hEq hObjInv hStep]; exact hEp

/-- `storeTcbIpcStateAndMessage_preserves_endpoint` for the store of a thread a signal wakes (`storeTcbSignalWoken`). -/
theorem storeTcbSignalWoken_preserves_endpoint
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (badge : SeLe4n.Badge)
    (epId : SeLe4n.ObjId) (ep : Endpoint)
    (hObjInv : st.objects.invExt)
    (hEp : st.objects[epId]? = some (.endpoint ep))
    (hStep : storeTcbSignalWoken st tid badge = .ok st') :
    st'.objects[epId]? = some (.endpoint ep) := by
  by_cases hEq : epId = tid.toObjId
  · subst hEq
    unfold storeTcbSignalWoken modifyTcb at hStep
    have hLookup : lookupTcb st tid = none := by unfold lookupTcb SystemState.getTcb?; simp [hEp]
    simp [hLookup] at hStep
  · rw [storeTcbSignalWoken_preserves_objects_ne st st' tid badge epId hEq hObjInv hStep]; exact hEp

/-- Finding F-1: `storeTcbReceiveComplete` preserves endpoint objects.
Mirror of `storeTcbIpcStateAndMessage_preserves_endpoint`. -/
theorem storeTcbReceiveComplete_preserves_endpoint
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (msg : Option IpcMessage)
    (epId : SeLe4n.ObjId) (ep : Endpoint)
    (hObjInv : st.objects.invExt)
    (hEp : st.objects[epId]? = some (.endpoint ep))
    (hStep : storeTcbReceiveComplete st tid msg = .ok st') :
    st'.objects[epId]? = some (.endpoint ep) := by
  by_cases hEq : epId = tid.toObjId
  · subst hEq
    unfold storeTcbReceiveComplete modifyTcb at hStep
    have hLookup : lookupTcb st tid = none := by unfold lookupTcb SystemState.getTcb?; simp [hEp]
    simp [hLookup] at hStep
  · rw [storeTcbReceiveComplete_preserves_objects_ne st st' tid msg epId hEq hObjInv hStep]; exact hEp

/-- WS-F1: Backward endpoint preservation for `storeTcbIpcStateAndMessage`. -/
theorem storeTcbIpcStateAndMessage_endpoint_backward
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (oid : SeLe4n.ObjId) (ep : Endpoint)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st')
    (hEp : st'.objects[oid]? = some (.endpoint ep)) :
    st.objects[oid]? = some (.endpoint ep) := by
  by_cases hEq : oid = tid.toObjId
  · subst hEq
    unfold storeTcbIpcStateAndMessage modifyTcb at hStep
    cases hLookup : lookupTcb st tid with
    | none => simp [hLookup] at hStep
    | some tcb =>
      simp only [hLookup] at hStep
      cases hStore : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
      | error e => simp [hStore] at hStep
      | ok pair =>
        simp only [hStore] at hStep
        have := Except.ok.inj hStep; subst this
        rw [storeObject_objects_eq' st tid.toObjId _ pair hObjInv hStore] at hEp; cases hEp
  · rw [storeTcbIpcStateAndMessage_preserves_objects_ne st st' tid ipc msg oid hEq hObjInv hStep] at hEp; exact hEp

/-- WS-F1: Backward notification preservation for `storeTcbIpcStateAndMessage`. -/
theorem storeTcbIpcStateAndMessage_notification_backward
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (oid : SeLe4n.ObjId) (ntfn : Notification)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st')
    (hNtfn : st'.objects[oid]? = some (.notification ntfn)) :
    st.objects[oid]? = some (.notification ntfn) :=
  modifyTcb_notification_backward oid ntfn hObjInv hStep hNtfn

/-- Finding F-1: Backward notification preservation for `storeTcbReceiveComplete`.
Mirror of `storeTcbIpcStateAndMessage_notification_backward`. -/
theorem storeTcbReceiveComplete_notification_backward
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (msg : Option IpcMessage)
    (oid : SeLe4n.ObjId) (ntfn : Notification)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbReceiveComplete st tid msg = .ok st')
    (hNtfn : st'.objects[oid]? = some (.notification ntfn)) :
    st.objects[oid]? = some (.notification ntfn) :=
  modifyTcb_notification_backward oid ntfn hObjInv hStep hNtfn

/-- WS-F1: IPC state read-back for `storeTcbIpcStateAndMessage`. -/
theorem storeTcbIpcStateAndMessage_ipcState_eq
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st')
    (tcb : TCB) (hTcb : st'.objects[tid.toObjId]? = some (.tcb tcb)) :
    tcb.ipcState = ipc := by
  unfold storeTcbIpcStateAndMessage modifyTcb at hStep
  cases hLookup : lookupTcb st tid with
  | none => simp [hLookup] at hStep
  | some tcb' =>
    simp only [hLookup] at hStep
    cases hStore : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb' with pendingMessage := msg } ipc)) st with
    | error e => simp [hStore] at hStep
    | ok pair =>
      simp only [hStore] at hStep
      have hEq := Except.ok.inj hStep; subst hEq
      have hAt := storeObject_objects_eq' st tid.toObjId _ pair hObjInv hStore
      rw [hAt] at hTcb; cases hTcb; simp

/-- Finding F-1: IPC state read-back for `storeTcbReceiveComplete` — the stored
TCB is `.ready`.  Mirror of `storeTcbIpcStateAndMessage_ipcState_eq` with the
`ipc` parameter specialised to the hardcoded `.ready`. -/
theorem storeTcbReceiveComplete_ipcState_eq
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbReceiveComplete st tid msg = .ok st')
    (tcb : TCB) (hTcb : st'.objects[tid.toObjId]? = some (.tcb tcb)) :
    tcb.ipcState = .ready := by
  unfold storeTcbReceiveComplete modifyTcb at hStep
  cases hLookup : lookupTcb st tid with
  | none => simp [hLookup] at hStep
  | some tcb' =>
    simp only [hLookup] at hStep
    cases hStore : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb' with pendingMessage := msg, pendingReceiveReplyCode := 0 } .ready)) st with
    | error e => simp [hStore] at hStep
    | ok pair =>
      simp only [hStore] at hStep
      have hEq := Except.ok.inj hStep; subst hEq
      have hAt := storeObject_objects_eq' st tid.toObjId _ pair hObjInv hStore
      rw [hAt] at hTcb; cases hTcb; rfl

/-- WS-F1: TCB existence at target after `storeTcbIpcStateAndMessage`. -/
theorem storeTcbIpcStateAndMessage_tcb_exists_at_target
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st')
    (_hTcb : ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb)) :
    ∃ tcb', st'.objects[tid.toObjId]? = some (.tcb tcb') := by
  unfold storeTcbIpcStateAndMessage modifyTcb at hStep
  cases hLookup : lookupTcb st tid with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    cases hStore : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
    | error e => simp [hStore] at hStep
    | ok pair =>
      simp only [hStore] at hStep
      have := Except.ok.inj hStep; subst this
      exact ⟨_, storeObject_objects_eq' st tid.toObjId _ pair hObjInv hStore⟩

/-- The thread a signal wakes is stored `.ready` (`TCB.signalWoken`). -/
theorem storeTcbSignalWoken_ipcState_eq
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalWoken st tid badge = .ok st')
    (tcb : TCB) (hTcb : st'.objects[tid.toObjId]? = some (.tcb tcb)) :
    tcb.ipcState = .ready := by
  obtain ⟨t0, _, _, hAt, _⟩ := modifyTcb_objects hObjInv hStep
  rw [hAt] at hTcb; cases hTcb; rfl

/-- The thread a signal wakes is still a TCB after its store. -/
theorem storeTcbSignalWoken_tcb_exists_at_target
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalWoken st tid badge = .ok st')
    (_hTcb : ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb)) :
    ∃ tcb', st'.objects[tid.toObjId]? = some (.tcb tcb') := by
  obtain ⟨t0, _, _, hAt, _⟩ := modifyTcb_objects hObjInv hStep
  exact ⟨_, hAt⟩

/-- The thread a signal wakes is stored `.ready` (`TCB.signalBoundWoken`). -/
theorem storeTcbSignalBoundWoken_ipcState_eq
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalBoundWoken st tid badge = .ok st')
    (tcb : TCB) (hTcb : st'.objects[tid.toObjId]? = some (.tcb tcb)) :
    tcb.ipcState = .ready := by
  obtain ⟨t0, _, _, hAt, _⟩ := modifyTcb_objects hObjInv hStep
  rw [hAt] at hTcb; cases hTcb; rfl

/-- The thread a signal wakes is still a TCB after its store. -/
theorem storeTcbSignalBoundWoken_tcb_exists_at_target
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalBoundWoken st tid badge = .ok st')
    (_hTcb : ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb)) :
    ∃ tcb', st'.objects[tid.toObjId]? = some (.tcb tcb') := by
  obtain ⟨t0, _, _, hAt, _⟩ := modifyTcb_objects hObjInv hStep
  exact ⟨_, hAt⟩

/-- Finding F-1: TCB existence at target after `storeTcbReceiveComplete`.
Mirror of `storeTcbIpcStateAndMessage_tcb_exists_at_target`. -/
theorem storeTcbReceiveComplete_tcb_exists_at_target
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbReceiveComplete st tid msg = .ok st')
    (_hTcb : ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb)) :
    ∃ tcb', st'.objects[tid.toObjId]? = some (.tcb tcb') := by
  unfold storeTcbReceiveComplete modifyTcb at hStep
  cases hLookup : lookupTcb st tid with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    cases hStore : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg, pendingReceiveReplyCode := 0 } .ready)) st with
    | error e => simp [hStore] at hStep
    | ok pair =>
      simp only [hStore] at hStep
      have := Except.ok.inj hStep; subst this
      exact ⟨_, storeObject_objects_eq' st tid.toObjId _ pair hObjInv hStore⟩

/-- WS-F1: `storeTcbPendingMessage` preserves objects at IDs other than `tid.toObjId`. -/
theorem storeTcbPendingMessage_preserves_objects_ne
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (msg : Option IpcMessage) (oid : SeLe4n.ObjId) (hNe : oid ≠ tid.toObjId)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbPendingMessage st tid msg = .ok st') :
    st'.objects[oid]? = st.objects[oid]? :=
  modifyTcb_preserves_objects_ne oid hNe hObjInv hStep

/-- WS-F1: `storeTcbPendingMessage` does not modify the scheduler. -/
theorem storeTcbPendingMessage_scheduler_eq
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (msg : Option IpcMessage)
    (hStep : storeTcbPendingMessage st tid msg = .ok st') :
    st'.scheduler = st.scheduler :=
  modifyTcb_scheduler_eq hStep

/-- WS-F1: `storeTcbPendingMessage` preserves endpoint objects. -/
theorem storeTcbPendingMessage_preserves_endpoint
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (msg : Option IpcMessage) (epId : SeLe4n.ObjId) (ep : Endpoint)
    (hObjInv : st.objects.invExt)
    (hEp : st.objects[epId]? = some (.endpoint ep))
    (hStep : storeTcbPendingMessage st tid msg = .ok st') :
    st'.objects[epId]? = some (.endpoint ep) := by
  by_cases hEq : epId = tid.toObjId
  · subst hEq; unfold storeTcbPendingMessage modifyTcb at hStep
    have hLookup : lookupTcb st tid = none := by unfold lookupTcb SystemState.getTcb?; simp [hEp]
    simp [hLookup] at hStep
  · rw [storeTcbPendingMessage_preserves_objects_ne st st' tid msg epId hEq hObjInv hStep]; exact hEp

/-- WS-F1: Backward endpoint preservation for `storeTcbPendingMessage`. -/
theorem storeTcbPendingMessage_endpoint_backward
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (msg : Option IpcMessage)
    (oid : SeLe4n.ObjId) (ep : Endpoint)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbPendingMessage st tid msg = .ok st')
    (hEp : st'.objects[oid]? = some (.endpoint ep)) :
    st.objects[oid]? = some (.endpoint ep) := by
  by_cases hEq : oid = tid.toObjId
  · subst hEq; unfold storeTcbPendingMessage modifyTcb at hStep
    cases hLookup : lookupTcb st tid with
    | none => simp [hLookup] at hStep
    | some tcb =>
      simp only [hLookup] at hStep
      cases hStore : storeObject tid.toObjId (.tcb { tcb with pendingMessage := msg }) st with
      | error e => simp [hStore] at hStep
      | ok pair =>
        simp only [hStore] at hStep
        have := Except.ok.inj hStep; subst this
        rw [storeObject_objects_eq' st tid.toObjId _ pair hObjInv hStore] at hEp; cases hEp
  · rw [storeTcbPendingMessage_preserves_objects_ne st st' tid msg oid hEq hObjInv hStep] at hEp; exact hEp

/-- WS-F1: Backward notification preservation for `storeTcbPendingMessage`. -/
theorem storeTcbPendingMessage_notification_backward
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (msg : Option IpcMessage)
    (oid : SeLe4n.ObjId) (ntfn : Notification)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbPendingMessage st tid msg = .ok st')
    (hNtfn : st'.objects[oid]? = some (.notification ntfn)) :
    st.objects[oid]? = some (.notification ntfn) :=
  modifyTcb_notification_backward oid ntfn hObjInv hStep hNtfn

/-- AK1-D: storeTcbIpcStateAndMessage forward-preserves TCB existence.
    Mirrors `storeTcbPendingMessage_tcb_forward`: a TCB at any `oid` in the
    pre-state still has a TCB at `oid` in the post-state. Used by
    rendezvous-handshake preservation proofs that forward the current
    thread's TCB witness through the receiver-side store. -/
theorem storeTcbIpcStateAndMessage_tcb_forward
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (oid : SeLe4n.ObjId) (tcb : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st')
    (hTcb : st.objects[oid]? = some (.tcb tcb)) :
    ∃ tcb', st'.objects[oid]? = some (.tcb tcb') := by
  by_cases hEq : oid = tid.toObjId
  · subst hEq
    exact storeTcbIpcStateAndMessage_tcb_exists_at_target st st' tid ipc msg
      hObjInv hStep ⟨tcb, hTcb⟩
  · exact ⟨tcb, by
      rw [storeTcbIpcStateAndMessage_preserves_objects_ne st st' tid ipc msg oid hEq hObjInv hStep]
      exact hTcb⟩

/-- WS-F1: storeTcbPendingMessage forward-preserves TCB existence. -/
theorem storeTcbPendingMessage_tcb_forward
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (msg : Option IpcMessage)
    (oid : SeLe4n.ObjId) (tcb : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbPendingMessage st tid msg = .ok st')
    (hTcb : st.objects[oid]? = some (.tcb tcb)) :
    ∃ tcb', st'.objects[oid]? = some (.tcb tcb') := by
  by_cases hEq : oid = tid.toObjId
  · subst hEq; unfold storeTcbPendingMessage modifyTcb at hStep
    cases hLookup : lookupTcb st tid with
    | none => simp [hLookup] at hStep
    | some origTcb =>
      simp only [hLookup] at hStep
      cases hStore : storeObject tid.toObjId (.tcb { origTcb with pendingMessage := msg }) st with
      | error e => simp [hStore] at hStep
      | ok pair =>
        simp only [hStore] at hStep; have := Except.ok.inj hStep; subst this
        exact ⟨_, storeObject_objects_eq' st tid.toObjId _ pair hObjInv hStore⟩
  · exact ⟨tcb, by rw [storeTcbPendingMessage_preserves_objects_ne st st' tid msg oid hEq hObjInv hStep]; exact hTcb⟩

-- ============================================================================
-- Objects invariant preservation for TCB store operations
-- ============================================================================

/-- WS-F1: storeTcbPendingMessage backward-preserves TCB ipcStates. -/
theorem storeTcbPendingMessage_tcb_ipcState_backward
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (msg : Option IpcMessage)
    (anyTid : SeLe4n.ThreadId) (tcb' : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbPendingMessage st tid msg = .ok st')
    (hTcb' : st'.objects[anyTid.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[anyTid.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState := by
  by_cases hEq : anyTid.toObjId = tid.toObjId
  · unfold storeTcbPendingMessage modifyTcb at hStep
    cases hLookup : lookupTcb st tid with
    | none => simp [hLookup] at hStep
    | some origTcb =>
      simp only [hLookup] at hStep
      cases hStore : storeObject tid.toObjId (.tcb { origTcb with pendingMessage := msg }) st with
      | error e => simp [hStore] at hStep
      | ok pair =>
        simp only [hStore] at hStep; have := Except.ok.inj hStep; subst this
        rw [hEq, storeObject_objects_eq' st tid.toObjId _ pair hObjInv hStore] at hTcb'
        simp at hTcb'; subst hTcb'
        exact ⟨origTcb, hEq ▸ lookupTcb_some_objects st tid origTcb hLookup, rfl⟩
  · rw [storeTcbPendingMessage_preserves_objects_ne st st' tid msg anyTid.toObjId hEq hObjInv hStep] at hTcb'
    exact ⟨tcb', hTcb', rfl⟩

-- ============================================================================
-- Objects invariant preservation for TCB store operations
-- ============================================================================

/-- `storeTcbIpcStateAndMessage` preserves `objects.invExt`. -/
theorem storeTcbIpcStateAndMessage_preserves_objects_invExt
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st') :
    st'.objects.invExt :=
  modifyTcb_preserves_objects_invExt hObjInv hStep

/-- Finding F-1: `storeTcbReceiveComplete` preserves `objects.invExt`.
Mirror of `storeTcbIpcStateAndMessage_preserves_objects_invExt`. -/
theorem storeTcbReceiveComplete_preserves_objects_invExt
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbReceiveComplete st tid msg = .ok st') :
    st'.objects.invExt :=
  modifyTcb_preserves_objects_invExt hObjInv hStep

/-- TPI-D1: storeTcbIpcStateAndMessage preserves objectIndexSetComplete. -/
theorem storeTcbIpcStateAndMessage_preserves_objectIndexSetComplete
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hObjSetInv : st.objectIndexSet.table.invExt)
    (hComplete : objectIndexSetComplete st)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st') :
    objectIndexSetComplete st' := by
  unfold storeTcbIpcStateAndMessage modifyTcb at hStep
  cases hLookup : lookupTcb st tid with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    cases hStore : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
    | error e => simp [hStore] at hStep
    | ok pair =>
      simp only [hStore] at hStep
      have := Except.ok.inj hStep; subst this
      exact storeObject_preserves_objectIndexSetComplete st pair.2 tid.toObjId _ hObjInv hObjSetInv hComplete hStore

/-- TPI-D1: storeTcbIpcStateAndMessage preserves objectIndexSet.table.invExt. -/
theorem storeTcbIpcStateAndMessage_preserves_objectIndexSet_invExt
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hObjSetInv : st.objectIndexSet.table.invExt)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st') :
    st'.objectIndexSet.table.invExt := by
  unfold storeTcbIpcStateAndMessage modifyTcb at hStep
  cases hLookup : lookupTcb st tid with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    cases hStore : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
    | error e => simp [hStore] at hStep
    | ok pair =>
      simp only [hStore] at hStep
      have := Except.ok.inj hStep; subst this
      exact storeObject_preserves_objectIndexSet_invExt st pair.2 tid.toObjId _ hObjSetInv hStore

/-- `storeTcbIpcState` preserves `objects.invExt`. -/
theorem storeTcbIpcState_preserves_objects_invExt
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcState st tid ipc = .ok st') :
    st'.objects.invExt :=
  modifyTcb_preserves_objects_invExt hObjInv hStep

/-- `storeTcbPendingMessage` preserves `objects.invExt`. -/
theorem storeTcbPendingMessage_preserves_objects_invExt
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbPendingMessage st tid msg = .ok st') :
    st'.objects.invExt :=
  modifyTcb_preserves_objects_invExt hObjInv hStep

-- ============================================================================
-- AC3-B / I-02: donateSchedContext atomicity lemmas
-- ============================================================================

-- Note: `donateSchedContext_scheduler_eq` is defined in Donation.lean (Z7-B).
-- The theorems below strengthen the postcondition by extracting witnesses:
--   1. `donateSchedContext_ok_implies_sc_bound` — precondition witness
--      (SchedContext found and bound to client in pre-state)
--   2. `donateSchedContext_ok_server_donated` — postcondition witness
--      (server TCB has donated binding in post-state)

-- ============================================================================
-- AC3-B / I-02: donateSchedContext atomicity lemmas
-- ============================================================================

-- Note: `donateSchedContext_scheduler_eq` is defined in Donation.lean (Z7-B).
-- The theorems below strengthen the postcondition by extracting witnesses:
--   1. `donateSchedContext_ok_implies_sc_bound` — precondition witness
--      (SchedContext found and bound to client in pre-state)
--   2. `donateSchedContext_ok_server_donated` — postcondition witness
--      (server TCB has donated binding in post-state)

/-- AC3-B (precondition witness): On success, the SchedContext existed in the
    pre-state and was bound to the client. -/
theorem donateSchedContext_ok_implies_sc_bound
    (st st' : SystemState) (clientTid serverTid : SeLe4n.ThreadId)
    (clientScId : SeLe4n.SchedContextId)
    (hOk : donateSchedContext st clientTid serverTid clientScId = .ok st') :
    ∃ sc : SchedContext,
      st.objects[clientScId.toObjId]? = some (.schedContext sc) ∧
      sc.boundThread = some clientTid := by
  -- WS-OD OD4.1: the first two components of the operation's own decomposition.
  -- Before the push landed this was a second copy of the case analysis; the
  -- fourth store made that copy non-compiling, which is the shared derivation
  -- doing its job.
  obtain ⟨sc, _, _, _, _, _, _, _, _, _, hObj, hBound, _⟩ :=
    donateSchedContext_ok_storeChain st st' clientTid serverTid clientScId hOk
  exact ⟨sc, (SystemState.getSchedContext?_eq_some_iff st clientScId sc).mp hObj, hBound⟩

/-- AC3-B: On success, `donateSchedContext` establishes the donated binding in
    the post-state: the server TCB has `schedContextBinding = .donated`. This
    proves the internal `storeObject` calls all succeeded (postcondition). -/
theorem donateSchedContext_ok_server_donated
    (st st' : SystemState) (clientTid serverTid : SeLe4n.ThreadId)
    (clientScId : SeLe4n.SchedContextId)
    (hObjInv : st.objects.invExt)
    (hOk : donateSchedContext st clientTid serverTid clientScId = .ok st') :
    ∃ serverTcb : TCB,
      st'.objects[serverTid.toObjId]? = some (.tcb serverTcb) ∧
      serverTcb.schedContextBinding = .donated clientScId clientTid := by
  -- WS-OD OD4.1: the post-state half of the same decomposition.  This is the
  -- `SchedulerLemmas`-visible spelling of `donateSchedContext_server_binding`
  -- (`Donation/Primitives.lean`); neither module imports the other, so the two
  -- names stay, but both are now projections of the single description of the
  -- operation and therefore cannot answer the question differently.
  obtain ⟨_, _, _, serverTcb, _, _, s1, s2, s3, s4, _, _, _, _, hS1, hS2, _, hS3, _, hS4,
      hEq⟩ :=
    donateSchedContext_ok_storeChain st st' clientTid serverTid clientScId hOk
  have hInv1 : s1.objects.invExt := storeObject_preserves_objects_invExt st s1 _ _ hObjInv hS1
  have hInv2 : s2.objects.invExt := storeDonationFramePush_preserves_objects_invExt hInv1 hS2
  have hInv3 : s3.objects.invExt := storeObject_preserves_objects_invExt s2 s3 _ _ hInv2 hS3
  refine ⟨{ serverTcb with scBindingScCode := SeLe4n.Kernel.SchedContextBinding.scCode (.donated clientScId clientTid), scBindingOwnerCode := SeLe4n.Kernel.SchedContextBinding.ownerCode (.donated clientScId clientTid) }, ?_, rfl⟩
  rw [hEq]
  show s4.objects[serverTid.toObjId]? = _
  exact storeObject_objects_eq s3 s4 serverTid.toObjId _ hInv3 hS4

-- ============================================================================
-- AK1-E (I-M03): notificationSignal respects PIP boost
-- ============================================================================

/-- AK1-E (I-M03 / MEDIUM): When `notificationSignal` successfully wakes a
    queued waiter, that waiter is queued on the boot core in the post-state:
    its own run-queue links place it there (WS-ZA ZA4.5).
    Combined with `ensureRunnable_inserts_at_effective_priority`, this
    ensures the waiter is inserted at its PIP-effective priority — i.e.,
    `tcb.boostedPriority`. This is the correctness witness
    that the notification wake path does not regress a PIP-boosted
    server to its base priority bucket until the next scheduler tick,
    matching the AI3-A fix pattern for yield/timer/switch. -/
theorem notificationSignal_respects_pipBoost
    (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (st st' : SystemState)
    (waiter : SeLe4n.ThreadId)
    (ntfn : Notification)
    (hObjInv : st.objects.invExt)
    (hNtfn : st.objects[notificationId]? = some (.notification ntfn))
    (hHead : ntfn.waitHead = some waiter)
    (hAdm : st.runEnqueueAdmits bootCoreId waiter = true)
    (hStep : notificationSignal notificationId badge st = .ok ((), st')) :
    st'.queuedOn bootCoreId waiter = true := by
  -- The transition reads through the kind-agnostic accessor; this proof works
  -- in store terms, so it is unfolded once here.
  unfold notificationSignal SystemState.getObject? at hStep
  simp only [hNtfn, hHead] at hStep
  split at hStep
  · cases hStep
  · next st1 hStore =>
    split at hStep
    · cases hStep
    · next st3 hMsg =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨_, rfl⟩ := hStep
      -- storeTcbIpcStateAndMessage .ok ⇒ the waiter's key holds a TCB after it.
      obtain ⟨tcb, hLk, hS⟩ := modifyTcb_ok_decompose hMsg
      have hInv1 := storeObject_preserves_objects_invExt st st1 _ _ hObjInv hStore
      have h3 := storeObject_objects_eq st1 st3 waiter.toObjId _ hInv1 hS
      -- The pop's link writes rewrite the waiter's notification links only.
      have hR := detachNtfnHead_linksRewritten st3 waiter (ntfnSuccessor? st waiter)
        (storeObject_preserves_objects_invExt _ _ _ _ hInv1 hS)
      obtain ⟨t4, h4, ⟨np, nn, hT4⟩⟩ := hR.tcb_fwd h3
      refine ensureRunnable_mem_self _ _ ⟨_, h4⟩ ?_
      -- Admission reads only the waiter's placement code, which neither store
      -- changes: the notification store is at another key (the waiter's key
      -- holds a TCB in `st1`), and the waiter store rewrites its IPC fields.
      have h1 := lookupTcb_some_objects st1 waiter tcb hLk
      have hNe : waiter.toObjId ≠ notificationId := by
        intro hEq
        have h1' := h1
        rw [hEq, storeObject_objects_eq st st1 notificationId _ hObjInv hStore] at h1'
        cases h1'
      have h0 : st.objects[waiter.toObjId]? = some (.tcb tcb) := by
        rw [← storeObject_objects_ne st st1 notificationId waiter.toObjId _ hNe hObjInv hStore]
        exact h1
      unfold SystemState.runEnqueueAdmits SystemState.runLinksAdmit at hAdm ⊢
      rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr h0] at hAdm
      rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr h4, hT4]
      exact hAdm

end SeLe4n.Kernel
