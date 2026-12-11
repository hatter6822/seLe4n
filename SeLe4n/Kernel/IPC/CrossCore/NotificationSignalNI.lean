-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

-- STATUS: staged for WS-SM SM6.B.7 cross-core IPC (per-core / ∀-core
-- non-interference for the notification signal; see
-- WS-SM SM6).

import SeLe4n.Kernel.IPC.CrossCore.NotificationSignal
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallNiPerCore
import SeLe4n.Kernel.IPC.CrossCore.NotificationBind

/-!
# WS-SM SM6.B.7 — Cross-core notification-signal non-interference

The information-flow slice of SM6.B: a cross-core `notificationSignalOnCore` at a
**non-observable** notification, waking a **non-observable** waiter, is invisible
to a low observer.

* **`notificationSignalOnCore_signal_path_NI`** — the boot-core `projectState`
  form (the cross-core variant of the single-core
  `notificationSignal_projection_preserved`).
* **`notificationSignalOnCore_signal_path_NI_smp`** — the per-core / ∀-core
  `lowEquivalent_smp` strengthening: a high signal is invisible on *every* core,
  including the remote core the waiter is woken onto, not just the boot core.

The new content over the single-core proof is the projection preservation of the
cross-core wake step — `wakeThread` (the waiter wake routed to its home core) —
for a high thread on an *arbitrary* core.  It composes with the existing
single-core `storeObject` / `storeTcbIpcStateAndMessage` projection lemmas (boot
core) and the SM6.A per-core projection family (the `*_preserves_projectionOnCore`
lemmas), plus the new per-core `storeObject_preserves_projectionOnCore` (§1).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId bootCoreId)

-- ============================================================================
-- §1  Per-core projection preservation for the object-store write
-- ============================================================================

/-- SM6.B.7: the per-core form of `storeObject_preserves_projection`.  A
`storeObject` at a **high** id preserves every core's per-core observer
projection: the object-store base projection is preserved (single-core lemma),
and the scheduler / machine registers are untouched (object-store frame), so the
per-core congruence applies on every core.  The notification-object analogue of
the SM6.A `storeTcbIpcStateAndMessage_preserves_projectionOnCore`. -/
theorem storeObject_preserves_projectionOnCore (ctx : LabelingContext)
    (observer : IfObserver) (st st' : SystemState) (oid : SeLe4n.ObjId)
    (obj : KernelObject) (c : CoreId)
    (hOidHigh : objectObservable ctx observer oid = false)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject oid obj st = .ok ((), st')) :
    projectStateOnCore ctx observer st' c = projectStateOnCore ctx observer st c := by
  have hSched := storeObject_scheduler_eq st st' oid obj hStore
  have hMach := storeObject_machine_eq st st' oid obj hStore
  exact projectStateOnCore_congr ctx observer
    (storeObject_preserves_projection ctx observer st st' oid obj hOidHigh hObjInv hStore)
    (by rw [hSched]) (by rw [hSched]) (by rw [hSched]) (by rw [hSched]) (by rw [hSched]) (by rw [hMach])

/-- WS-ZA ZA4.4: the per-core form of `modifyTcb_preserves_projection`. -/
theorem modifyTcb_preserves_projectionOnCore (ctx : LabelingContext) (observer : IfObserver)
    (c : CoreId) {st st' : SystemState} {tid : SeLe4n.ThreadId} {f : TCB → TCB}
    (hHigh : objectObservable ctx observer tid.toObjId = false)
    (hObjInv : st.objects.invExt) (h : modifyTcb st tid f = .ok st') :
    projectStateOnCore ctx observer st' c = projectStateOnCore ctx observer st c := by
  obtain ⟨_, _, hS⟩ := modifyTcb_ok_decompose h
  exact storeObject_preserves_projectionOnCore ctx observer st st' tid.toObjId _ c hHigh hObjInv hS

/-- WS-ZA ZA4.4: the per-core form of `modifyTcbOpt_preserves_projection`. -/
theorem modifyTcbOpt_preserves_projectionOnCore (ctx : LabelingContext) (observer : IfObserver)
    (c : CoreId) {st st' : SystemState} {t? : Option SeLe4n.ThreadId} {f : TCB → TCB}
    (hHigh : ∀ t, t? = some t → objectObservable ctx observer t.toObjId = false)
    (hObjInv : st.objects.invExt) (h : modifyTcbOpt st t? f = .ok st') :
    projectStateOnCore ctx observer st' c = projectStateOnCore ctx observer st c := by
  cases t? with
  | none => unfold modifyTcbOpt at h; cases h; rfl
  | some t => exact modifyTcb_preserves_projectionOnCore ctx observer c (hHigh t rfl) hObjInv h

/-- PR #932 review: the per-core form of `detachNtfnHead_preserves_projection` —
the pop rewrites only TCB links, never a scheduler slot or the machine. -/
theorem detachNtfnHead_preserves_projectionOnCore (ctx : LabelingContext)
    (observer : IfObserver) (c : CoreId) (st : SystemState) (head : SeLe4n.ThreadId)
    (next : Option SeLe4n.ThreadId)
    (hHead : objectObservable ctx observer head.toObjId = false)
    (hNext : ∀ n, next = some n → objectObservable ctx observer n.toObjId = false)
    (hInv : st.objects.invExt) :
    projectStateOnCore ctx observer (detachNtfnHead st head next) c =
      projectStateOnCore ctx observer st c :=
  projectStateOnCore_congr ctx observer
    (detachNtfnHead_preserves_projection ctx observer st head next hHead hNext hInv)
    (by rw [detachNtfnHead_scheduler]) (by rw [detachNtfnHead_scheduler])
    (by rw [detachNtfnHead_scheduler]) (by rw [detachNtfnHead_scheduler])
    (by rw [detachNtfnHead_scheduler]) (by rw [detachNtfnHead_machine])

-- ============================================================================
-- §2  SM6.B.7 — boot-core non-interference (`projectState`)
-- ============================================================================

/-- WS-SM SM6.B.7 (`notificationSignal_perCore_NI`, boot-core form): a cross-core
notification signal at a **non-observable** notification, waking a non-observable
waiter, is invisible to a low observer — `projectState` of the post-state equals
that of the pre-state.  No covert channel is opened: the notification-object write
(badge / waiter-list mutation), the waiter's `ipcState := .ready` write, the
pop's link rewrite on the waiter and its successor (the successor high too,
`hSuccHigh`), and the cross-core waiter wake all touch only high state. -/
theorem notificationSignalOnCore_signal_path_NI
    (ctx : LabelingContext) (observer : IfObserver)
    (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge) (executingCore : CoreId)
    (st : SystemState) (ntfn : Notification)
    (waiter : SeLe4n.ThreadId)
    (st' st'' : SystemState)
    (hObj : st.objects[notificationId]? = some (.notification ntfn))
    (hWaiters : ntfn.waitHead = some waiter)
    (hStore : storeObject notificationId (.notification
        (ntfn.withHeadPopped (ntfnSuccessor? st waiter))) st = .ok ((), st'))
    (hMsg : storeTcbSignalWoken st' waiter badge = .ok st'')
    (hObjInv : st.objects.invExt)
    (hNtfnHigh : objectObservable ctx observer notificationId = false)
    (hWaiterHigh : threadObservable ctx observer waiter = false)
    (hWaiterObjHigh : objectObservable ctx observer waiter.toObjId = false)
    (hSuccHigh : ∀ n, ntfnSuccessor? st waiter = some n →
      objectObservable ctx observer n.toObjId = false) :
    projectState ctx observer (notificationSignalOnCore notificationId badge executingCore st).1
      = projectState ctx observer st := by
  have hInv' : st'.objects.invExt :=
    storeObject_preserves_objects_invExt st st' notificationId _ hObjInv hStore
  have hInv'' : st''.objects.invExt :=
    storeTcbSignalWoken_preserves_objects_invExt st' st'' waiter _ hInv' hMsg
  rw [notificationSignalOnCore_waiter_eq notificationId badge executingCore st ntfn
        waiter st' st'' hObj hWaiters hStore hMsg]
  have hInvD := (detachNtfnHead_linksRewritten st'' waiter (ntfnSuccessor? st waiter) hInv'').2.1
  show projectState ctx observer
      (wakeThread (detachNtfnHead st'' waiter (ntfnSuccessor? st waiter)) waiter executingCore).1
    = projectState ctx observer st
  rw [wakeThread_preserves_projection ctx observer _ waiter executingCore
        hWaiterHigh hWaiterObjHigh hInvD,
      detachNtfnHead_preserves_projection ctx observer st'' waiter _ hWaiterObjHigh hSuccHigh
        hInv'',
      storeTcbSignalWoken_preserves_projection ctx observer st' st'' waiter _
        hWaiterObjHigh hInv' hMsg,
      storeObject_preserves_projection ctx observer st st' notificationId _ hNtfnHigh hObjInv hStore]

-- ============================================================================
-- §3  SM6.B.7 — per-core / ∀-core non-interference (`lowEquivalent_smp`)
-- ============================================================================

/-- WS-SM SM6.B.7 (`notificationSignal_perCore_NI`, ∀-core form): a high
cross-core notification signal is invisible to a low observer on *every* core —
the post-state is `lowEquivalent_smp` to the pre-state.  This is the SMP-faithful
strengthening of `notificationSignalOnCore_signal_path_NI` (which covers only the
boot core): no covert channel is opened on the *remote* core the waiter is woken
onto, nor on any bystander core.  Proof: the same single-step chain as the
boot-core theorem, discharged at an arbitrary observer core `c` — the object
writes are high (object-store frame), the waiter wake's run-queue insert edits
only a *high* thread the observer filters out, and no step touches any core's
current-thread / domain slots or machine registers. -/
theorem notificationSignalOnCore_signal_path_NI_smp
    (ctx : LabelingContext) (observer : IfObserver)
    (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge) (executingCore : CoreId)
    (st : SystemState) (ntfn : Notification)
    (waiter : SeLe4n.ThreadId)
    (st' st'' : SystemState)
    (hObj : st.objects[notificationId]? = some (.notification ntfn))
    (hWaiters : ntfn.waitHead = some waiter)
    (hStore : storeObject notificationId (.notification
        (ntfn.withHeadPopped (ntfnSuccessor? st waiter))) st = .ok ((), st'))
    (hMsg : storeTcbSignalWoken st' waiter badge = .ok st'')
    (hObjInv : st.objects.invExt)
    (hNtfnHigh : objectObservable ctx observer notificationId = false)
    (hWaiterHigh : threadObservable ctx observer waiter = false)
    (hWaiterObjHigh : objectObservable ctx observer waiter.toObjId = false)
    (hSuccHigh : ∀ n, ntfnSuccessor? st waiter = some n →
      objectObservable ctx observer n.toObjId = false) :
    lowEquivalent_smp ctx observer
      (notificationSignalOnCore notificationId badge executingCore st).1 st := by
  intro c
  have hInv' : st'.objects.invExt :=
    storeObject_preserves_objects_invExt st st' notificationId _ hObjInv hStore
  have hInv'' : st''.objects.invExt :=
    storeTcbSignalWoken_preserves_objects_invExt st' st'' waiter _ hInv' hMsg
  show projectStateOnCore ctx observer
      (notificationSignalOnCore notificationId badge executingCore st).1 c
    = projectStateOnCore ctx observer st c
  rw [notificationSignalOnCore_waiter_eq notificationId badge executingCore st ntfn
        waiter st' st'' hObj hWaiters hStore hMsg]
  have hInvD := (detachNtfnHead_linksRewritten st'' waiter (ntfnSuccessor? st waiter) hInv'').2.1
  show projectStateOnCore ctx observer
      (wakeThread (detachNtfnHead st'' waiter (ntfnSuccessor? st waiter)) waiter executingCore).1 c
    = projectStateOnCore ctx observer st c
  rw [wakeThread_preserves_projectionOnCore ctx observer _ waiter executingCore c
        hWaiterHigh hWaiterObjHigh hInvD,
      detachNtfnHead_preserves_projectionOnCore ctx observer c st'' waiter _ hWaiterObjHigh
        hSuccHigh hInv'',
      storeTcbSignalWoken_preserves_projectionOnCore ctx observer st' st'' waiter _ c
        hWaiterObjHigh hInv' hMsg,
      storeObject_preserves_projectionOnCore ctx observer st st' notificationId _ c
        hNtfnHigh hObjInv hStore]

-- ============================================================================
-- §4  SM6.B.7 (wait) — `notificationWaitOnCore` block-path non-interference
-- ============================================================================

/-- SM6.B.7: the per-core form of `storeTcbIpcState_preserves_projection` — a
`storeTcbIpcState` at a **high** thread preserves every core's per-core observer
projection (object-store base preserved; scheduler + machine untouched). -/
theorem storeTcbIpcState_preserves_projectionOnCore (ctx : LabelingContext)
    (observer : IfObserver) (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (c : CoreId)
    (hTidObjHigh : objectObservable ctx observer tid.toObjId = false)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcState st tid ipc = .ok st') :
    projectStateOnCore ctx observer st' c = projectStateOnCore ctx observer st c := by
  have hSched := storeTcbIpcState_scheduler_eq st st' tid ipc hStep
  have hMach := storeTcbIpcState_machine_eq st st' tid ipc hStep
  exact projectStateOnCore_congr ctx observer
    (storeTcbIpcState_preserves_projection ctx observer st st' tid ipc hTidObjHigh hObjInv hStep)
    (by rw [hSched]) (by rw [hSched]) (by rw [hSched]) (by rw [hSched]) (by rw [hSched]) (by rw [hMach])

/-- WS-SM SM6.B.7 (`notificationWait_perCore_NI`, boot-core form): a cross-core
notification wait that *blocks* on a **non-observable** notification, by a
non-observable caller, is invisible to a low observer — `projectState` is
preserved.  The block path's notification-store, caller-block, and per-core
deschedule all touch only high state. -/
theorem notificationWaitOnCore_block_path_NI
    (ctx : LabelingContext) (observer : IfObserver)
    (notificationId : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId) (executingCore : CoreId)
    (st : SystemState) (ntfn : Notification) (tcb : TCB)
    (st' st2 st'' : SystemState)
    (hObj : st.objects[notificationId]? = some (.notification ntfn))
    (hBadge : ntfn.pendingBadge = none)
    (hLk : lookupTcb st waiter = some tcb)
    (hNotWaiting : ¬ (tcb.ipcState = .blockedOnNotification notificationId))
    (hStore : storeObject notificationId (.notification (ntfn.withWaiterAppended waiter)) st
        = .ok ((), st'))
    (hTcb : storeTcbIpcStateAndMessage_fromTcb st' waiter tcb
        (.blockedOnNotification notificationId) none = .ok st2)
    (hLink : linkNtfnWaiter st2 waiter ntfn.waitTail = .ok st'')
    (hObjInv : st.objects.invExt)
    (hNtfnHigh : objectObservable ctx observer notificationId = false)
    (hWaiterHigh : threadObservable ctx observer waiter = false)
    (hWaiterObjHigh : objectObservable ctx observer waiter.toObjId = false)
    (hTailObjHigh : ∀ t, ntfn.waitTail = some t → objectObservable ctx observer t.toObjId = false) :
    projectState ctx observer (notificationWaitOnCore notificationId waiter executingCore st).1
      = projectState ctx observer st := by
  have hLk' : lookupTcb st' waiter = some tcb :=
    lookupTcb_preserved_by_storeObject_notification hLk hObj hObjInv hStore
  have hTcb' : storeTcbIpcStateAndMessage st' waiter (.blockedOnNotification notificationId) none
      = .ok st2 := by
    rw [← storeTcbIpcStateAndMessage_fromTcb_eq hLk']; exact hTcb
  have hInv' := storeObject_preserves_objects_invExt st st' notificationId _ hObjInv hStore
  have hInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt st' st2 waiter _ _ hInv' hTcb'
  obtain ⟨st3, hL, hR⟩ := linkNtfnWaiter_ok_cases hLink
  have hInv3 := modifyTcb_preserves_objects_invExt hInv2 hL
  rw [notificationWaitOnCore_block_eq notificationId waiter executingCore st ntfn tcb st' st2
        st'' hObj hBadge hLk hNotWaiting hStore hTcb hLink]
  show projectState ctx observer (removeRunnableOnCore st'' waiter executingCore)
    = projectState ctx observer st
  rw [removeRunnableOnCore_preserves_projection ctx observer st'' waiter executingCore hWaiterHigh,
      modifyTcbOpt_preserves_projection ctx observer hTailObjHigh hInv3 hR,
      modifyTcb_preserves_projection ctx observer hWaiterObjHigh hInv2 hL,
      storeTcbIpcStateAndMessage_preserves_projection ctx observer st' st2 waiter _ _ hWaiterObjHigh hInv' hTcb',
      storeObject_preserves_projection ctx observer st st' notificationId _ hNtfnHigh hObjInv hStore]

/-- WS-SM SM6.B.7 (`notificationWait_perCore_NI`, ∀-core form): the blocking wait
is invisible to a low observer on *every* core (the deschedule edits only the
high caller's slots on the executing core; every other core is untouched). -/
theorem notificationWaitOnCore_block_path_NI_smp
    (ctx : LabelingContext) (observer : IfObserver)
    (notificationId : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId) (executingCore : CoreId)
    (st : SystemState) (ntfn : Notification) (tcb : TCB)
    (st' st2 st'' : SystemState)
    (hObj : st.objects[notificationId]? = some (.notification ntfn))
    (hBadge : ntfn.pendingBadge = none)
    (hLk : lookupTcb st waiter = some tcb)
    (hNotWaiting : ¬ (tcb.ipcState = .blockedOnNotification notificationId))
    (hStore : storeObject notificationId (.notification (ntfn.withWaiterAppended waiter)) st
        = .ok ((), st'))
    (hTcb : storeTcbIpcStateAndMessage_fromTcb st' waiter tcb
        (.blockedOnNotification notificationId) none = .ok st2)
    (hLink : linkNtfnWaiter st2 waiter ntfn.waitTail = .ok st'')
    (hObjInv : st.objects.invExt)
    (hNtfnHigh : objectObservable ctx observer notificationId = false)
    (hWaiterHigh : threadObservable ctx observer waiter = false)
    (hWaiterObjHigh : objectObservable ctx observer waiter.toObjId = false)
    (hTailObjHigh : ∀ t, ntfn.waitTail = some t → objectObservable ctx observer t.toObjId = false) :
    lowEquivalent_smp ctx observer
      (notificationWaitOnCore notificationId waiter executingCore st).1 st := by
  intro c
  have hLk' : lookupTcb st' waiter = some tcb :=
    lookupTcb_preserved_by_storeObject_notification hLk hObj hObjInv hStore
  have hTcb' : storeTcbIpcStateAndMessage st' waiter (.blockedOnNotification notificationId) none
      = .ok st2 := by
    rw [← storeTcbIpcStateAndMessage_fromTcb_eq hLk']; exact hTcb
  have hInv' := storeObject_preserves_objects_invExt st st' notificationId _ hObjInv hStore
  have hInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt st' st2 waiter _ _ hInv' hTcb'
  obtain ⟨st3, hL, hR⟩ := linkNtfnWaiter_ok_cases hLink
  have hInv3 := modifyTcb_preserves_objects_invExt hInv2 hL
  show projectStateOnCore ctx observer
      (notificationWaitOnCore notificationId waiter executingCore st).1 c
    = projectStateOnCore ctx observer st c
  rw [notificationWaitOnCore_block_eq notificationId waiter executingCore st ntfn tcb st' st2
        st'' hObj hBadge hLk hNotWaiting hStore hTcb hLink]
  show projectStateOnCore ctx observer (removeRunnableOnCore st'' waiter executingCore) c
    = projectStateOnCore ctx observer st c
  rw [removeRunnableOnCore_preserves_projectionOnCore ctx observer st'' waiter executingCore c hWaiterHigh,
      modifyTcbOpt_preserves_projectionOnCore ctx observer c hTailObjHigh hInv3 hR,
      modifyTcb_preserves_projectionOnCore ctx observer c hWaiterObjHigh hInv2 hL,
      storeTcbIpcStateAndMessage_preserves_projectionOnCore ctx observer st' st2 waiter _ _ c hWaiterObjHigh hInv' hTcb',
      storeObject_preserves_projectionOnCore ctx observer st st' notificationId _ c
        hNtfnHigh hObjInv hStore]

-- ============================================================================
-- §5  WS-RR RR7.22 — the bound-delivery path's non-interference
-- ============================================================================
--
-- `notificationSignalBoundOnCore` is a **live** `.notificationSignal` path (a
-- notification whose bound TCB is `BlockedOnReceive` and whose waiter list is
-- empty delivers the badge directly to it), and it had no non-interference
-- theorem: §3 covers the *waiter* path and §2's fall-through covers the
-- unbound one, so the arm SM6.B added was the one arm the NI surface never
-- reached.
--
-- The missing engine is the endpoint **splice**.  Every other write on this
-- path already has its projection lemma — the receive-complete store, the
-- cross-core wake — but `endpointQueueRemoveDual` had none, and it is what
-- dequeues the bound TCB from its endpoint.

-- WS-RR RR8.8: `endpointSpliceHigh` moved to
-- `SeLe4n/Kernel/InformationFlow/Invariant/Operations.lean`, beside
-- `objects_insert_preserves_projection_high` -- the lemma its every clause is
-- consumed by.  The cancellation reclaim's abort prefix asks the *same*
-- question of the *same* removal's write set, and this module is not in that
-- module's import closure, so the predicate had one owner that one of its two
-- askers could not reach.  The predicate moves; its consumers below stay.

/-- **WS-RR RR7.22**: an endpoint splice confined to high objects is invisible,
and leaves the object store's external invariant intact.

The theorem the SM6 plan's tracked-debt item 1 names as its engine and the
register's finding 3 names as the engine of the bound-delivery
non-interference.  Both halves are proved together because the chain needs
them together: each projection step's hypothesis is the *previous* state's
`invExt`, so carrying the projection alone would leave every step but the first
unprovable.

The case analysis mirrors `endpointQueueRemoveDual_frame`'s — deliberately, so
the two stay comparable — but cannot reuse it: that combinator's store
hypotheses are unconditional in the key, and a projection is preserved only at
a **high** key.  That difference is the whole content of this lemma. -/
theorem endpointQueueRemoveDual_preserves_projection_and_invExt
    (ctx : LabelingContext) (observer : IfObserver)
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (hHigh : endpointSpliceHigh ctx observer st endpointId tid)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st
      ∧ st'.objects.invExt := by
  obtain ⟨hEp, hTid, hNbr⟩ := hHigh
  -- The two step shapes, packaged so each leaf is a chain rather than a
  -- re-derivation.  `hS` is an endpoint store (always at `endpointId`, always
  -- high); `hL` is a queue-link write at a thread the caller has labelled.
  have hS : ∀ (s s' : SystemState) (obj : KernelObject), s.objects.invExt →
      storeObject endpointId obj s = .ok ((), s') →
      projectState ctx observer s' = projectState ctx observer s ∧ s'.objects.invExt :=
    fun s s' obj hi h =>
      ⟨storeObject_preserves_projection ctx observer s s' endpointId obj hEp hi h,
       storeObject_preserves_objects_invExt s s' endpointId obj hi h⟩
  have hL : ∀ (s s' : SystemState) (t : SeLe4n.ThreadId)
      (qp : Option SeLe4n.ThreadId) (qpp : Option QueuePPrev) (qn : Option SeLe4n.ThreadId),
      objectObservable ctx observer t.toObjId = false → s.objects.invExt →
      storeTcbQueueLinks s t qp qpp qn = .ok s' →
      projectState ctx observer s' = projectState ctx observer s ∧ s'.objects.invExt :=
    fun s s' t qp qpp qn ht hi h =>
      ⟨storeTcbQueueLinks_preserves_projection ctx observer s s' t qp qpp qn ht hi h,
       storeTcbQueueLinks_preserves_objects_invExt s s' t qp qpp qn hi h⟩
  unfold endpointQueueRemoveDual dualQueueRemovalEnabled dualQueueRemovalGuard SystemState.getObject? at hStep
  revert hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp
    | endpoint ep =>
      simp only []
      cases hLookup : lookupTcb st tid with
      | none => simp
      | some tcb =>
        obtain ⟨hPrevHigh, hNextHigh⟩ := hNbr tcb hLookup
        simp only []
        cases hPPrev : tcb.queuePPrev with
        | none => simp
        | some pprev =>
          simp only []
          generalize (if isReceiveQ then ep.receiveQ else ep.sendQ) = q
          -- `v0.35.59`: `cases pprev` precedes the `split`.  `dualQueueRemovalEnabled`
          -- carries the guard, whose own `match pprev` the unfold puts inside the
          -- `if` condition, so `split` would take it before the `if`.
          cases pprev with
            | endpointHead =>
              simp only []
              split
              · simp
              · cases hStore1 : storeObject endpointId _ st with
                | error e => simp
                | ok pair1 =>
                simp only []; cases hNext : tcb.queueNext with
                | none =>
                  simp only []
                  cases hStore2 : storeObject endpointId _ pair1.2 with
                  | error e => simp
                  | ok pair2 =>
                  simp only []
                  cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                  | error e => simp
                  | ok st4 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, hEq⟩; subst hEq
                    obtain ⟨e1, i1⟩ := hS _ _ _ hObjInv hStore1
                    obtain ⟨e2, i2⟩ := hS _ _ _ i1 hStore2
                    obtain ⟨e3, i3⟩ := hL _ _ _ _ _ _ hTid i2 hFinal
                    exact ⟨e3.trans (e2.trans e1), i3⟩
                | some nextTid =>
                  simp only []
                  cases hLookupN : lookupTcb pair1.2 nextTid with
                  | none => simp
                  | some nextTcb =>
                  simp only []
                  cases hLink : storeTcbQueueLinks pair1.2 nextTid _ _ nextTcb.queueNext with
                  | error e => simp
                  | ok st2 =>
                  simp only []; cases hStore2 : storeObject endpointId _ st2 with
                  | error e => simp
                  | ok pair2 =>
                  simp only []
                  cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                  | error e => simp
                  | ok st4 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, hEq⟩; subst hEq
                    obtain ⟨e1, i1⟩ := hS _ _ _ hObjInv hStore1
                    obtain ⟨e2, i2⟩ := hL _ _ _ _ _ _ (hNextHigh nextTid hNext) i1 hLink
                    obtain ⟨e3, i3⟩ := hS _ _ _ i2 hStore2
                    obtain ⟨e4, i4⟩ := hL _ _ _ _ _ _ hTid i3 hFinal
                    exact ⟨e4.trans (e3.trans (e2.trans e1)), i4⟩
            | tcbNext prevTid =>
              dsimp only
              split
              · simp
              · cases hLookupP : lookupTcb st prevTid with
                | none => simp
                | some prevTcb =>
                dsimp only [hLookupP]; split
                · simp
                · rename_i _ _ stAp heqAp
                  split at heqAp
                  · simp at heqAp
                  · cases hLink0 : storeTcbQueueLinks st prevTid prevTcb.queuePrev
                        prevTcb.queuePPrev tcb.queueNext with
                    | error e => simp [hLink0] at heqAp
                    | ok stPrev =>
                    simp [hLink0] at heqAp; subst heqAp
                    have hPrev : objectObservable ctx observer prevTid.toObjId = false :=
                      hPrevHigh prevTid (by rw [hPPrev])
                    cases hNext : tcb.queueNext with
                    | none =>
                      dsimp only [hNext]
                      cases hStore2 : storeObject endpointId _ stPrev with
                      | error e => simp
                      | ok pair2 =>
                      dsimp only [hStore2]
                      cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                      | error e => simp
                      | ok st4 =>
                        simp only [Except.ok.injEq, Prod.mk.injEq]
                        intro ⟨_, hEq⟩; subst hEq
                        obtain ⟨e1, i1⟩ := hL _ _ _ _ _ _ hPrev hObjInv hLink0
                        obtain ⟨e2, i2⟩ := hS _ _ _ i1 hStore2
                        obtain ⟨e3, i3⟩ := hL _ _ _ _ _ _ hTid i2 hFinal
                        exact ⟨e3.trans (e2.trans e1), i3⟩
                    | some nextTid =>
                      dsimp only [hNext]
                      cases hLookupN : lookupTcb stPrev nextTid with
                      | none => simp
                      | some nextTcb =>
                      dsimp only [hLookupN]
                      cases hLink : storeTcbQueueLinks stPrev nextTid _ _ nextTcb.queueNext with
                      | error e => simp
                      | ok st2 =>
                      dsimp only [hLink]
                      cases hStore2 : storeObject endpointId _ st2 with
                      | error e => simp
                      | ok pair2 =>
                      dsimp only [hStore2]
                      cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                      | error e => simp
                      | ok st4 =>
                        simp only [Except.ok.injEq, Prod.mk.injEq]
                        intro ⟨_, hEq⟩; subst hEq
                        obtain ⟨e1, i1⟩ := hL _ _ _ _ _ _ hPrev hObjInv hLink0
                        obtain ⟨e2, i2⟩ := hL _ _ _ _ _ _ (hNextHigh nextTid hNext) i1 hLink
                        obtain ⟨e3, i3⟩ := hS _ _ _ i2 hStore2
                        obtain ⟨e4, i4⟩ := hL _ _ _ _ _ _ hTid i3 hFinal
                        exact ⟨e4.trans (e3.trans (e2.trans e1)), i4⟩

/-- **WS-RR RR7.22**: the projection half on its own — the name the SM6 plan
and the register both cite. -/
theorem endpointQueueRemoveDual_preserves_projection
    (ctx : LabelingContext) (observer : IfObserver)
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (hHigh : endpointSpliceHigh ctx observer st endpointId tid)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st :=
  (endpointQueueRemoveDual_preserves_projection_and_invExt ctx observer st st'
    endpointId isReceiveQ tid hHigh hObjInv hStep).1

/-- **WS-RR RR7.22 — `notificationSignalBound_perCore_NI`, the theorem the live
bound-delivery path did not have.**

A cross-core notification signal that delivers its badge **directly to a bound
TCB** — the arm SM6.B added, taken when the notification has no waiters and its
bound thread is `BlockedOnReceive` — is invisible to a low observer, provided
every object it writes is high: the endpoint it splices the bound TCB out of,
that TCB, and the TCB's two queue neighbours.

Three writes, three existing lemmas, and the one this row had to build.  The
splice (`endpointQueueRemoveDual_preserves_projection_and_invExt`) is the piece
that did not exist, which is why this arm had no NI theorem while the waiter
path (§3) and the unbound fall-through (§2) both did.

The notification object itself is *not* written on this path — the badge goes
to the thread, not to the notification — so it needs no label hypothesis, which
is the one place this statement is weaker than §3's and correctly so. -/
theorem notificationSignalBoundOnCore_bound_path_NI
    (ctx : LabelingContext) (observer : IfObserver)
    (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge) (executingCore : CoreId)
    (st st1 st2 : SystemState) (t : SeLe4n.ThreadId) (epId : SeLe4n.ObjId)
    (hTarget : boundDeliveryTarget? st notificationId = some (t, epId))
    (hRemove : endpointQueueRemoveDual epId true t st = .ok ((), st1))
    (hRecv : storeTcbSignalBoundWoken st1 t badge = .ok st2)
    (hSplice : endpointSpliceHigh ctx observer st epId t)
    (hObjInv : st.objects.invExt)
    (hBoundHigh : threadObservable ctx observer t = false)
    (hBoundObjHigh : objectObservable ctx observer t.toObjId = false) :
    projectState ctx observer
        (notificationSignalBoundOnCore notificationId badge executingCore st).1
      = projectState ctx observer st := by
  obtain ⟨eSplice, iSplice⟩ :=
    endpointQueueRemoveDual_preserves_projection_and_invExt ctx observer st st1
      epId true t hSplice hObjInv hRemove
  have iRecv : st2.objects.invExt :=
    storeTcbSignalBoundWoken_preserves_objects_invExt st1 st2 t _ iSplice hRecv
  have eRecv : projectState ctx observer st2 = projectState ctx observer st1 :=
    storeTcbSignalBoundWoken_preserves_projection ctx observer st1 st2 t _
      hBoundObjHigh iSplice hRecv
  show projectState ctx observer
      (notificationSignalBoundOnCore notificationId badge executingCore st).1
    = projectState ctx observer st
  unfold notificationSignalBoundOnCore
  rw [hTarget]
  simp only [hRemove, hRecv]
  exact (wakeThread_preserves_projection ctx observer st2 t executingCore
      hBoundHigh hBoundObjHigh iRecv).trans (eRecv.trans eSplice)

/-- **WS-RR RR7.22**: the per-core form of the splice's projection lemma.  The
splice writes only the object store, so the scheduler slots and every core's
register bank are framed and the per-core congruence applies on every core. -/
theorem endpointQueueRemoveDual_preserves_projectionOnCore
    (ctx : LabelingContext) (observer : IfObserver)
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (c : CoreId)
    (hHigh : endpointSpliceHigh ctx observer st endpointId tid)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st')) :
    projectStateOnCore ctx observer st' c = projectStateOnCore ctx observer st c := by
  have hSched := endpointQueueRemoveDual_scheduler_eq st st' endpointId isReceiveQ tid hStep
  have hMach := endpointQueueRemoveDual_machine_eq st st' endpointId isReceiveQ tid hStep
  exact projectStateOnCore_congr ctx observer
    (endpointQueueRemoveDual_preserves_projection ctx observer st st' endpointId
      isReceiveQ tid hHigh hObjInv hStep)
    (by rw [hSched]) (by rw [hSched]) (by rw [hSched]) (by rw [hSched]) (by rw [hSched])
    (by rw [hMach])

/-- **WS-RR RR7.22**: the per-core form of the receive-complete store's
projection lemma — the badge delivery, framed on every core. -/
theorem storeTcbReceiveComplete_preserves_projectionOnCore
    (ctx : LabelingContext) (observer : IfObserver)
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (msg : Option IpcMessage) (c : CoreId)
    (hTidObjHigh : objectObservable ctx observer tid.toObjId = false)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbReceiveComplete st tid msg = .ok st') :
    projectStateOnCore ctx observer st' c = projectStateOnCore ctx observer st c := by
  have hSched := storeTcbReceiveComplete_scheduler_eq st st' tid msg hStep
  have hMach := storeTcbReceiveComplete_machine_eq st st' tid msg hStep
  exact projectStateOnCore_congr ctx observer
    (storeTcbReceiveComplete_preserves_projection ctx observer st st' tid msg
      hTidObjHigh hObjInv hStep)
    (by rw [hSched]) (by rw [hSched]) (by rw [hSched]) (by rw [hSched]) (by rw [hSched])
    (by rw [hMach])

/-- `storeTcbReceiveComplete_preserves_projectionOnCore` for the store of a thread a signal wakes (`storeTcbSignalBoundWoken`). -/
theorem storeTcbSignalBoundWoken_preserves_projectionOnCore
    (ctx : LabelingContext) (observer : IfObserver)
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (badge : SeLe4n.Badge) (c : CoreId)
    (hTidObjHigh : objectObservable ctx observer tid.toObjId = false)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalBoundWoken st tid badge = .ok st') :
    projectStateOnCore ctx observer st' c = projectStateOnCore ctx observer st c := by
  have hSched := storeTcbSignalBoundWoken_scheduler_eq st st' tid badge hStep
  have hMach := storeTcbSignalBoundWoken_machine_eq st st' tid badge hStep
  exact projectStateOnCore_congr ctx observer
    (storeTcbSignalBoundWoken_preserves_projection ctx observer st st' tid badge
      hTidObjHigh hObjInv hStep)
    (by rw [hSched]) (by rw [hSched]) (by rw [hSched]) (by rw [hSched]) (by rw [hSched])
    (by rw [hMach])

/-- **WS-RR RR7.22 — `notificationSignalBound_perCore_NI`, the ∀-core form.**

The SMP-faithful strengthening of the boot-core theorem above: the bound
delivery is invisible on **every** core, not only on the one that signalled.
That is the statement the SMP claim needs — the bound TCB is woken on its
*home* core, which may be remote, so a boot-core-only result says nothing about
the core the wake actually lands on. -/
theorem notificationSignalBoundOnCore_bound_path_NI_smp
    (ctx : LabelingContext) (observer : IfObserver)
    (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge) (executingCore : CoreId)
    (st st1 st2 : SystemState) (t : SeLe4n.ThreadId) (epId : SeLe4n.ObjId)
    (hTarget : boundDeliveryTarget? st notificationId = some (t, epId))
    (hRemove : endpointQueueRemoveDual epId true t st = .ok ((), st1))
    (hRecv : storeTcbSignalBoundWoken st1 t badge = .ok st2)
    (hSplice : endpointSpliceHigh ctx observer st epId t)
    (hObjInv : st.objects.invExt)
    (hBoundHigh : threadObservable ctx observer t = false)
    (hBoundObjHigh : objectObservable ctx observer t.toObjId = false) :
    lowEquivalent_smp ctx observer
      (notificationSignalBoundOnCore notificationId badge executingCore st).1 st := by
  intro c
  have iSplice : st1.objects.invExt :=
    (endpointQueueRemoveDual_preserves_projection_and_invExt ctx observer st st1
      epId true t hSplice hObjInv hRemove).2
  have iRecv : st2.objects.invExt :=
    storeTcbSignalBoundWoken_preserves_objects_invExt st1 st2 t _ iSplice hRecv
  show projectStateOnCore ctx observer
      (notificationSignalBoundOnCore notificationId badge executingCore st).1 c
    = projectStateOnCore ctx observer st c
  unfold notificationSignalBoundOnCore
  rw [hTarget]
  simp only [hRemove, hRecv]
  rw [wakeThread_preserves_projectionOnCore ctx observer st2 t executingCore c
        hBoundHigh hBoundObjHigh iRecv,
      storeTcbSignalBoundWoken_preserves_projectionOnCore ctx observer st1 st2 t _ c
        hBoundObjHigh iSplice hRecv,
      endpointQueueRemoveDual_preserves_projectionOnCore ctx observer st st1 epId true t c
        hSplice hObjInv hRemove]

-- ============================================================================
-- §5  WS-ZA ZA6.32 — the bound-aware signal on every path, hidden
-- ============================================================================

/-- WS-ZA ZA6.32: **what the bound-aware signal writes, hidden**: the
notification; on the bound-delivery path the bound thread and the endpoint
splice; on the waiter path the woken waiter and its successor; and the
scheduling context bound to the notification, which seL4's `sendSignal`
donates to the thread the signal wakes (`sendSignalOnCore_lowEquivalent`). -/
structure boundSignalHidden (ctx : LabelingContext) (observer : IfObserver)
    (st : SystemState) (notificationId : SeLe4n.ObjId) : Prop where
  notification : objectObservable ctx observer notificationId = false
  bound : ∀ t epId, boundDeliveryTarget? st notificationId = some (t, epId) →
    endpointSpliceHigh ctx observer st epId t ∧ threadObservable ctx observer t = false ∧
      objectObservable ctx observer t.toObjId = false
  waiter : ∀ ntfn w, st.getNotification? notificationId = some ntfn → ntfn.waitHead = some w →
    threadObservable ctx observer w = false ∧ objectObservable ctx observer w.toObjId = false ∧
      ∀ n, ntfnSuccessor? st w = some n → objectObservable ctx observer n.toObjId = false
  context : ∀ s, notificationContext? st notificationId = some s →
    objectObservable ctx observer s.toObjId = false

/-- WS-ZA ZA6.32: **the bound-aware signal is invisible on every core** when
what it writes is hidden: the bound delivery
(`notificationSignalBoundOnCore_bound_path_NI_smp`), the waiter's wake
(`notificationSignalOnCore_signal_path_NI_smp`), the badge accumulated into a
notification with no waiter (a store at a hidden object), and every refused
path, which returns the state it was given. -/
theorem notificationSignalBoundOnCore_lowEquivalent (ctx : LabelingContext)
    (observer : IfObserver) (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (executingCore : CoreId) (st : SystemState) (hObjInv : st.objects.invExt)
    (h : boundSignalHidden ctx observer st notificationId) :
    lowEquivalent_smp ctx observer
      (notificationSignalBoundOnCore notificationId badge executingCore st).1 st := by
  cases hT : boundDeliveryTarget? st notificationId with
  | some p =>
    obtain ⟨t, epId⟩ := p
    obtain ⟨hSp, hTh, hTo⟩ := h.bound t epId hT
    cases hR : endpointQueueRemoveDual epId true t st with
    | error e =>
      have hE : (notificationSignalBoundOnCore notificationId badge executingCore st).1 = st := by
        simp [notificationSignalBoundOnCore, hT, hR]
      rw [hE]; exact fun _ => rfl
    | ok u =>
      obtain ⟨⟨⟩, st1⟩ := u
      cases hRc : storeTcbSignalBoundWoken st1 t badge with
      | error e =>
        have hE : (notificationSignalBoundOnCore notificationId badge executingCore st).1 = st := by
          simp [notificationSignalBoundOnCore, hT, hR, hRc]
        rw [hE]; exact fun _ => rfl
      | ok st2 =>
        exact notificationSignalBoundOnCore_bound_path_NI_smp ctx observer notificationId badge
          executingCore st st1 st2 t epId hT hR hRc hSp hObjInv hTh hTo
  | none =>
    rw [notificationSignalBoundOnCore_fallthrough_eq _ _ _ _ hT]
    unfold notificationSignalOnCore
    cases hN : st.getNotification? notificationId with
    | none => simp only []; split <;> exact fun _ => rfl
    | some ntfn =>
      have hObj := (SystemState.getNotification?_eq_some_iff st notificationId ntfn).mp hN
      simp only []
      cases hW : ntfn.waitHead with
      | some w =>
        obtain ⟨hWt, hWo, hSucc⟩ := h.waiter ntfn w hN hW
        simp only []
        cases hS : storeObject notificationId
            (.notification (ntfn.withHeadPopped (ntfnSuccessor? st w))) st with
        | error e => simp only []; exact fun _ => rfl
        | ok u =>
          obtain ⟨⟨⟩, st'⟩ := u
          simp only []
          cases hM : storeTcbSignalWoken st' w badge with
          | error e => simp only []; exact fun _ => rfl
          | ok st'' =>
            have := notificationSignalOnCore_signal_path_NI_smp ctx observer notificationId badge
              executingCore st ntfn w st' st'' hObj hW hS hM hObjInv h.notification hWt hWo hSucc
            unfold notificationSignalOnCore at this
            simpa [hN, hW, hS, hM] using this
      | none =>
        simp only []
        split
        · exact fun _ => rfl
        · rename_i st' hS
          exact fun c => storeObject_preserves_projectionOnCore ctx observer st st' notificationId
            _ c h.notification hObjInv hS

end SeLe4n.Kernel
