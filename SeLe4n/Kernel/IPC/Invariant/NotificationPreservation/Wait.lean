-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Invariant.EndpointPreservation
import SeLe4n.Kernel.IPC.Invariant.WaitingThreadHelpers
import SeLe4n.Kernel.IPC.Invariant.NotificationQueue

import SeLe4n.Kernel.IPC.Invariant.NotificationPreservation.Signal

/-! # Notification Preservation — Badge, Waiter & Pending (AN3-D)

Extracted from `NotificationPreservation.lean` as part of AN3-D
(IPC-M03 / Theme 4.7).  Contains preservation theorems for
`badgeWellFormed`, `notificationWaiterConsistent`,
`blockedThreadsPendingMessageConsistent` covering both
`notificationSignal` / `notificationWait` and their frame
lemmas.  Declarations are unchanged in order, content, and
proof; only the file boundary has moved.
-/


namespace SeLe4n.Kernel

open SeLe4n.Model

/-- WS-ZA ZA4.4: badges live in notifications and object slots, which a rewrite
of notification-queue links leaves alone. -/
theorem badgeWellFormed_of_ntfnLinksRewritten {st s : SystemState}
    (hD : ntfnLinksRewritten st s) (h : badgeWellFormed st) : badgeWellFormed s :=
  ⟨fun oid ntfn b hN hB =>
    h.1 oid ntfn b ((hD.obj_iff _ _ (fun _ e => by cases e)).mp hN) hB,
   capabilityBadgesWellFormed_of_slotCap_back h.2 fun oid o' hO => by
    cases o' with
    | tcb t' =>
      obtain ⟨t, ht, he⟩ := hD.field_bwd (fun t => (t.spaceCells, t.spaceLinks))
        (fun _ _ _ => rfl) hO
      exact ⟨.tcb t, ht, (KernelObject.slots_eq_of_tcbSlots (o := .tcb t) (o' := .tcb t') rfl
        (by simp [KernelObject.objectType]) (congrArg some he)).1⟩
    | _ => exact ⟨_, (hD.obj_iff _ _ (fun _ e => by cases e)).mp hO, rfl⟩⟩

/-- WS-ZA ZA4.4: a rewrite of notification-queue links keeps every TCB's IPC
state and pending message. -/
theorem blockedThreadsPendingMessageConsistent_of_ntfnLinksRewritten {st s : SystemState}
    (hD : ntfnLinksRewritten st s) (h : blockedThreadsPendingMessageConsistent st) :
    blockedThreadsPendingMessageConsistent s := by
  intro tid tcb hT
  ntfn_links_back hD at tcb hT
  have hC := h tid _ hT
  exact hC

-- ============================================================================
-- WS-F5/D1d: Badge well-formedness preservation
-- ============================================================================

/-- WS-F5/D1d: Storing a notification with a valid (or absent) pending badge
preserves `notificationBadgesWellFormed`. -/
theorem storeObject_notification_preserves_notificationBadgesWellFormed
    (st st' : SystemState) (targetId : SeLe4n.ObjId) (ntfn' : Notification)
    (hInv : notificationBadgesWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject targetId (.notification ntfn') st = .ok ((), st'))
    (hValid : ∀ b, ntfn'.pendingBadge = some b → b.valid) :
    notificationBadgesWellFormed st' := by
  intro oid ntfn b hObj hPending
  by_cases hEq : oid = targetId
  · subst hEq; rw [storeObject_objects_eq st st' oid _ hObjInv hStore] at hObj
    cases hObj; exact hValid b hPending
  · exact hInv oid ntfn b ((storeObject_objects_ne st st' targetId oid _ hEq hObjInv hStore).symm.trans hObj) hPending

/-- WS-F5/D1d: Storing a non-notification object preserves `notificationBadgesWellFormed`. -/
theorem storeObject_nonNotification_preserves_notificationBadgesWellFormed
    (st st' : SystemState) (targetId : SeLe4n.ObjId) (obj : KernelObject)
    (hInv : notificationBadgesWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject targetId obj st = .ok ((), st'))
    (hNotNtfn : ∀ ntfn, obj ≠ .notification ntfn) :
    notificationBadgesWellFormed st' := by
  intro oid ntfn b hObj hPending
  by_cases hEq : oid = targetId
  · subst hEq; rw [storeObject_objects_eq st st' oid obj hObjInv hStore] at hObj
    have := Option.some.inj hObj
    cases obj with
    | notification n => exact absurd rfl (hNotNtfn n)
    | _ => cases this
  · exact hInv oid ntfn b ((storeObject_objects_ne st st' targetId oid obj hEq hObjInv hStore).symm.trans hObj) hPending

/-- WS-F5/D1d: Storing an object every capability of whose slots the key already
held preserves `capabilityBadgesWellFormed`: an object holding no slot (neither a
CNode nor a thread), or a thread whose space slots the store keeps. -/
theorem storeObject_preserves_capabilityBadgesWellFormed
    (st st' : SystemState) (targetId : SeLe4n.ObjId) (obj : KernelObject)
    (hInv : capabilityBadgesWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject targetId obj st = .ok ((), st'))
    (hSlots : ∀ s cap, obj.slotCap s = some cap →
      ∃ o, st.objects[targetId]? = some o ∧ o.slotCap s = some cap) :
    capabilityBadgesWellFormed st' := by
  intro oid o slot cap badge hObj hLookup hBadge
  by_cases hEq : oid = targetId
  · subst hEq; rw [storeObject_objects_eq st st' oid obj hObjInv hStore] at hObj
    cases hObj
    obtain ⟨o0, h0, hc⟩ := hSlots slot cap hLookup
    exact hInv oid o0 slot cap badge h0 hc hBadge
  · exact hInv oid o slot cap badge ((storeObject_objects_ne st st' targetId oid obj hEq hObjInv hStore).symm.trans hObj) hLookup hBadge

/-- WS-F5/D1d: `ensureRunnable` preserves `badgeWellFormed`.
It writes only the scheduler and run-queue links; badges live in notifications
and CNodes. -/
theorem ensureRunnable_preserves_badgeWellFormed
    (st : SystemState) (tid : SeLe4n.ThreadId) (hInv : badgeWellFormed st) :
    badgeWellFormed (ensureRunnable st tid) :=
  have h := ensureRunnable_objectsAgreeOffRunLinks st tid
  ⟨fun oid ntfn badge hN => hInv.1 oid ntfn badge (h.get_notification_iff.mp hN),
   capabilityBadgesWellFormed_of_slotCap_back hInv.2 fun _ _ hO =>
     let ⟨o, ho, hs, _⟩ := h.slots_back hO; ⟨o, ho, hs⟩⟩

/-- WS-F5/D1d: `removeRunnable` preserves `badgeWellFormed`.
It writes only the scheduler and run-queue links; badges live in notifications
and CNodes. -/
theorem removeRunnable_preserves_badgeWellFormed
    (st : SystemState) (tid : SeLe4n.ThreadId) (hInv : badgeWellFormed st) :
    badgeWellFormed (removeRunnable st tid) :=
  have h := removeRunnable_objectsAgreeOffRunLinks st tid
  ⟨fun oid ntfn badge hN => hInv.1 oid ntfn badge (h.get_notification_iff.mp hN),
   capabilityBadgesWellFormed_of_slotCap_back hInv.2 fun _ _ hO =>
     let ⟨o, ho, hs, _⟩ := h.slots_back hO; ⟨o, ho, hs⟩⟩

/-- **Audit IPC-5 (`v0.36.49`)**: any TCB field write preserves
`badgeWellFormed` that keeps the thread's space slots — it stores a `.tcb`,
which is not a notification, holding the slots it held.  The five writer lemmas
below are instances. -/
theorem modifyTcb_preserves_badgeWellFormed
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB)
    (hInv : badgeWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStep : modifyTcb st tid f = .ok st')
    (hf : ∀ t, (f t).spaceCells = t.spaceCells := by intro _; rfl) :
    badgeWellFormed st' := by
  obtain ⟨hNtfn, hCap⟩ := hInv
  obtain ⟨tcb, hLk, hStore⟩ := modifyTcb_ok_decompose hStep
  exact ⟨storeObject_nonNotification_preserves_notificationBadgesWellFormed
           st st' tid.toObjId _ hNtfn hObjInv hStore (fun ntfn h => by cases h),
         storeObject_preserves_capabilityBadgesWellFormed
           st st' tid.toObjId _ hCap hObjInv hStore fun s cap h =>
             ⟨.tcb tcb, lookupTcb_some_objects st tid tcb hLk, by
               simpa only [KernelObject.slotCap, TCB.spaceSlotCap, hf tcb] using h⟩⟩

/-- WS-F5/D1d: `storeTcbIpcState` preserves `badgeWellFormed`.
Stores a `.tcb` object (not notification, not CNode). -/
theorem storeTcbIpcState_preserves_badgeWellFormed
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (ipcState : ThreadIpcState)
    (hInv : badgeWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcState st tid ipcState = .ok st') :
    badgeWellFormed st' :=
  modifyTcb_preserves_badgeWellFormed st st' tid _ hInv hObjInv hStep

/-- R3-A: `storeTcbIpcStateAndMessage` preserves `badgeWellFormed`.
Stores a `.tcb` object (not notification, not CNode). -/
theorem storeTcbIpcStateAndMessage_preserves_badgeWellFormed
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (ipcState : ThreadIpcState)
    (msg : Option IpcMessage)
    (hInv : badgeWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage st tid ipcState msg = .ok st') :
    badgeWellFormed st' :=
  modifyTcb_preserves_badgeWellFormed st st' tid _ hInv hObjInv hStep

/-- The store of a thread a signal wakes preserves `badgeWellFormed`. -/
theorem storeTcbSignalWoken_preserves_badgeWellFormed
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hInv : badgeWellFormed st) (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalWoken st tid badge = .ok st') :
    badgeWellFormed st' :=
  modifyTcb_preserves_badgeWellFormed st st' tid _ hInv hObjInv hStep

/-- The store of a bound thread a signal wakes preserves `badgeWellFormed`. -/
theorem storeTcbSignalBoundWoken_preserves_badgeWellFormed
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hInv : badgeWellFormed st) (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalBoundWoken st tid badge = .ok st') :
    badgeWellFormed st' :=
  modifyTcb_preserves_badgeWellFormed st st' tid _ hInv hObjInv hStep

/-- Finding F-1: `storeTcbReceiveComplete` preserves `badgeWellFormed`.
Stores a `.tcb` object (not notification, not CNode).  Mirror of
`storeTcbIpcStateAndMessage_preserves_badgeWellFormed`. -/
theorem storeTcbReceiveComplete_preserves_badgeWellFormed
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (msg : Option IpcMessage)
    (hInv : badgeWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbReceiveComplete st tid msg = .ok st') :
    badgeWellFormed st' :=
  modifyTcb_preserves_badgeWellFormed st st' tid _ hInv hObjInv hStep

/-- U4-K: `storeTcbQueueLinks` preserves `badgeWellFormed`.
Stores a `.tcb` object (not notification, not CNode). -/
theorem storeTcbQueueLinks_preserves_badgeWellFormed
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (prev : Option SeLe4n.ThreadId) (pprev : Option QueuePPrev)
    (next : Option SeLe4n.ThreadId)
    (hInv : badgeWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbQueueLinks st tid prev pprev next = .ok st') :
    badgeWellFormed st' :=
  modifyTcb_preserves_badgeWellFormed st st' tid _ hInv hObjInv hStep

/-- U4-K: Storing an endpoint preserves `badgeWellFormed`.
Endpoints are neither notifications nor CNodes. -/
theorem storeObject_endpoint_preserves_badgeWellFormed
    (st st' : SystemState) (oid : SeLe4n.ObjId) (ep : Endpoint)
    (hInv : badgeWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject oid (.endpoint ep) st = .ok ((), st')) :
    badgeWellFormed st' := by
  obtain ⟨hNtfn, hCap⟩ := hInv
  exact ⟨storeObject_nonNotification_preserves_notificationBadgesWellFormed
           st st' oid _ hNtfn hObjInv hStore (fun ntfn h => by cases h),
         storeObject_preserves_capabilityBadgesWellFormed
           st st' oid _ hCap hObjInv hStore (fun _ _ h => by simp [KernelObject.slotCap] at h)⟩

/-- WS-F5/D1d: `notificationSignal` preserves `badgeWellFormed`.
Wake path: stores `hasPendingBadge := false, pendingWord := SeLe4n.Badge.zero`. Merge path: stores `Badge.bor` or
`Badge.ofNatMasked` — both word-bounded. -/
theorem notificationSignal_preserves_badgeWellFormed
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (hInv : badgeWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStep : notificationSignal notificationId badge st = .ok ((), st')) :
    badgeWellFormed st' := by
  obtain ⟨hNtfn, hCap⟩ := hInv
  unfold notificationSignal SystemState.getObject? at hStep
  cases hObjSrc : st.objects[notificationId]? with
  | none => simp [hObjSrc] at hStep
  | some obj =>
    cases obj with
    | notification ntfnSrc =>
      simp only [hObjSrc] at hStep
      -- WS-ZA ZA4.4: signal wakes the queue head.
      cases hWaiters : ntfnSrc.waitHead with
      | some waiter =>
        simp only [hWaiters] at hStep; revert hStep
        cases hStore1 : storeObject notificationId _ st with
        | error e => simp
        | ok pair1 =>
          simp only []; intro hStep; revert hStep
          -- R3-A/M-16: storeTcbIpcStateAndMessage replaces storeTcbIpcState
          cases hStoreTcb : storeTcbSignalWoken pair1.2 waiter badge with
          | error e => simp
          | ok st2 => simp only []; intro hEq; cases hEq
                      apply ensureRunnable_preserves_badgeWellFormed
                      have hObjInv1 := storeObject_preserves_objects_invExt' st notificationId _ pair1 hObjInv hStore1
                      refine badgeWellFormed_of_ntfnLinksRewritten (detachNtfnHead_linksRewritten _ _ _
                        (storeTcbSignalWoken_preserves_objects_invExt _ _ _ _ hObjInv1 hStoreTcb)) ?_
                      exact storeTcbSignalWoken_preserves_badgeWellFormed pair1.2 st2 waiter _
                        ⟨storeObject_notification_preserves_notificationBadgesWellFormed
                          st pair1.2 notificationId _ hNtfn hObjInv hStore1 (fun b hb => by cases hb),
                         storeObject_preserves_capabilityBadgesWellFormed
                          st pair1.2 notificationId _ hCap hObjInv hStore1 (fun _ _ h => by simp [KernelObject.slotCap] at h)⟩
                        hObjInv1 hStoreTcb
      | none =>
        simp only [hWaiters] at hStep
        exact ⟨storeObject_notification_preserves_notificationBadgesWellFormed
                 st st' notificationId _ hNtfn hObjInv hStep
                 (fun b hb => by
                   simp only [Notification.pendingBadge_mk_true, Option.some.injEq] at hb; subst hb
                   cases hPending : ntfnSrc.pendingBadge with
                   | some existing => exact SeLe4n.Badge.bor_valid existing badge
                   | none => exact SeLe4n.Badge.ofNatMasked_valid badge.toNat),
               storeObject_preserves_capabilityBadgesWellFormed
                 st st' notificationId _ hCap hObjInv hStep (fun _ _ h => by simp [KernelObject.slotCap] at h)⟩
    | _ => simp [hObjSrc] at hStep

/-- WS-F5/D1d: `notificationWait` preserves `badgeWellFormed`.
Consume path: stores `hasPendingBadge := false, pendingWord := SeLe4n.Badge.zero`. Block path: stores notification
with waiter prepended (badges unchanged). -/
theorem notificationWaitPark_preserves_badgeWellFormed
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId)
    (result : Option SeLe4n.Badge) (hInv : badgeWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStep : notificationWaitPark notificationId waiter st = .ok (result, st')) :
    badgeWellFormed st' := by
  obtain ⟨hNtfn, hCap⟩ := hInv
  unfold notificationWaitPark SystemState.getObject? at hStep
  cases hObjSrc : st.objects[notificationId]? with
  | none => simp [hObjSrc] at hStep
  | some obj =>
    cases obj with
    | notification ntfnSrc =>
      simp only [hObjSrc] at hStep
      cases hPending : ntfnSrc.pendingBadge with
      | some pendBadge =>
        simp only [hPending] at hStep; revert hStep
        cases hStore1 : storeObject notificationId _ st with
        | error e => simp
        | ok pair1 => simp only []; intro hStep; revert hStep
                      cases hStoreTcb : storeTcbIpcState pair1.2 waiter .ready with
                      | error e => simp
                      | ok st2 => simp only [Except.ok.injEq, Prod.mk.injEq]
                                  intro ⟨_, hEq⟩; subst hEq
                                  have hObjInv1 := storeObject_preserves_objects_invExt' st notificationId _ pair1 hObjInv hStore1
                                  exact storeTcbIpcState_preserves_badgeWellFormed pair1.2 st2 waiter .ready
                                    ⟨storeObject_notification_preserves_notificationBadgesWellFormed
                                      st pair1.2 notificationId _ hNtfn hObjInv hStore1 (fun b hb => by cases hb),
                                     storeObject_preserves_capabilityBadgesWellFormed
                                      st pair1.2 notificationId _ hCap hObjInv hStore1 (fun _ _ h => by simp [KernelObject.slotCap] at h)⟩
                                    hObjInv1 hStoreTcb
      | none =>
        simp only [hPending] at hStep; revert hStep
        cases hLk : lookupTcb st waiter with
        | none => simp
        | some tcb =>
          simp only []; split
          · simp
          · intro hStep; revert hStep
            cases hStore1 : storeObject notificationId _ st with
            | error e => simp
            | ok pair1 =>
              simp only []
              have hLk' := lookupTcb_preserved_by_storeObject_notification hLk hObjSrc hObjInv hStore1
              simp only [storeTcbIpcStateAndMessage_fromTcb_eq hLk']
              intro hStep; revert hStep
              cases hStoreTcb : storeTcbIpcStateAndMessage pair1.2 waiter _ _ with
              | error e => simp
              | ok st2 =>
                simp only [Except.ok.injEq, Prod.mk.injEq]
                intro ⟨_, hEq⟩; subst hEq
                apply removeRunnable_preserves_badgeWellFormed
                have hObjInv1 := storeObject_preserves_objects_invExt' st notificationId _ pair1 hObjInv hStore1
                exact storeTcbIpcStateAndMessage_preserves_badgeWellFormed pair1.2 st2 waiter _ _
                  ⟨storeObject_notification_preserves_notificationBadgesWellFormed
                    st pair1.2 notificationId _ hNtfn hObjInv hStore1
                    (fun b hb => by cases hb),
                   storeObject_preserves_capabilityBadgesWellFormed
                    st pair1.2 notificationId _ hCap hObjInv hStore1 (fun _ _ h => by simp [KernelObject.slotCap] at h)⟩
                  hObjInv1 hStoreTcb
    | _ => simp [hObjSrc] at hStep


-- ============================================================================
-- V3-G2/G3 (M-PRF-5): blockedThreadsPendingMessageConsistent preservation
-- for notification operations
-- ============================================================================
--
-- These theorems were previously located in Structural.lean due to a circular
-- import (Structural imports NotificationPreservation). The primitive helpers
-- they depend on now live in WaitingThreadHelpers.lean, which both files can
-- import, enabling these proofs to live in their semantic home.

/-- V3-G3 (M-PRF-5): `notificationSignal` preserves `blockedThreadsPendingMessageConsistent`.
    Wake path: sets `.ready` (out of scope). Merge path: non-TCB store only. -/
theorem notificationSignal_preserves_blockedThreadsPendingMessageConsistent
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hInv : blockedThreadsPendingMessageConsistent st)
    (hStep : notificationSignal notificationId badge st = .ok ((), st')) :
    blockedThreadsPendingMessageConsistent st' := by
  simp only [notificationSignal, SystemState.getObject?] at hStep
  split at hStep
  · -- some (.notification ntfn)
    rename_i ntfn hObj
    -- WS-ZA ZA4.4: signal wakes the queue head.
    cases hWaiters : ntfn.waitHead with
    | some waiter =>
      -- Wake path: storeObject → storeTcbIpcStateAndMessage (.ready) → ensureRunnable
      simp only [hWaiters] at hStep
      split at hStep
      next => contradiction  -- storeObject error
      next st1 hSO =>
        have hInv1 := storeObject_nonTcb_preserves_blockedThreadsPendingMessageConsistent
          st st1 notificationId (.notification _) (fun tcb => by simp) hObjInv hSO hInv
        have hObjInv1 := storeObject_preserves_objects_invExt st st1 notificationId _ hObjInv hSO
        split at hStep
        next => contradiction  -- storeTcbIpcStateAndMessage error
        next st2 hSM =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          have hInv2 := storeTcbSignalWoken_preserves_blockedThreadsPendingMessageConsistent
            st1 st2 waiter _ hObjInv1 hSM hInv1
          exact ensureRunnable_preserves_blockedThreadsPendingMessageConsistent _ waiter
            (blockedThreadsPendingMessageConsistent_of_ntfnLinksRewritten
              (detachNtfnHead_linksRewritten _ _ _
                (storeTcbSignalWoken_preserves_objects_invExt _ _ _ _ hObjInv1 hSM)) hInv2)
    | none =>
      -- Merge path: storeObject only
      simp only [hWaiters] at hStep
      -- pendingBadge match produces two sub-cases, both are storeObject
      split at hStep
      all_goals (
        exact storeObject_nonTcb_preserves_blockedThreadsPendingMessageConsistent
          st st' notificationId (.notification _) (fun tcb => by simp) hObjInv hStep hInv)
  · contradiction
  · contradiction

/-- V3-G2 (M-PRF-5): `notificationWait` preserves `blockedThreadsPendingMessageConsistent`.
    Deliver path: `storeTcbIpcState` to `.ready` exits scope.
    Block path: `storeTcbIpcStateAndMessage_fromTcb` to `.blockedOnNotification`
    with `pendingMessage := none` + `removeRunnable`.

    **WS-RR RR3.5**: this used to take `hWaiterMsg`, a precondition that the
    waiter holds no pending message, and nothing established it — a thread that
    has just collected a message stays `.ready` holding it, so the hypothesis is
    FALSE in reachable states and the `ipcInvariantFull` bundles threaded the
    conjunct as a post-state hypothesis rather than discharging it.  The
    transition now clears `pendingMessage` atomically with the block, exactly as
    `endpointReceiveDual` already did, so the block path establishes the conjunct
    outright and the precondition is gone. -/
theorem notificationWaitPark_preserves_blockedThreadsPendingMessageConsistent
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId)
    (badge : Option SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hInv : blockedThreadsPendingMessageConsistent st)
    (hStep : notificationWaitPark notificationId waiter st = .ok (badge, st')) :
    blockedThreadsPendingMessageConsistent st' := by
  simp only [notificationWaitPark, SystemState.getObject?] at hStep
  split at hStep
  · -- some (.notification ntfn)
    rename_i ntfn hObj
    split at hStep
    · -- Deliver path: pendingBadge = some badge
      split at hStep
      next => contradiction
      next st1 hSO =>
        have hInv1 := storeObject_nonTcb_preserves_blockedThreadsPendingMessageConsistent
          st st1 notificationId (.notification _) (fun tcb => by simp) hObjInv hSO hInv
        have hObjInv1 := storeObject_preserves_objects_invExt st st1 notificationId _ hObjInv hSO
        split at hStep
        next => contradiction
        next st2 hSI =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          exact storeTcbIpcState_preserves_blockedThreadsPendingMessageConsistent
            st1 st2 waiter .ready hObjInv1 hSI hInv1 (fun _ _ => trivial)
    · -- Block path: pendingBadge = none
      split at hStep
      · contradiction -- lookupTcb = none
      · rename_i waiterTcb hLookup
        split at hStep
        · contradiction -- already waiting
        · split at hStep
          next => contradiction -- storeObject error
          next st1 hSO =>
          have hInv1 := storeObject_nonTcb_preserves_blockedThreadsPendingMessageConsistent
            st st1 notificationId (.notification _) (fun tcb => by simp) hObjInv hSO hInv
          have hObjInv1 := storeObject_preserves_objects_invExt st st1 notificationId _ hObjInv hSO
          -- Split on storeTcbIpcState_fromTcb result
          split at hStep
          next => contradiction -- storeTcbIpcState_fromTcb error
          next st2 hSI =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, rfl⟩ := hStep
            apply removeRunnable_preserves_blockedThreadsPendingMessageConsistent
            -- Unfold the atomic block store to extract the underlying storeObject
            simp only [storeTcbIpcStateAndMessage_fromTcb] at hSI
            split at hSI
            next => contradiction -- storeObject error
            next pair hSO2 =>
              simp only [Except.ok.injEq] at hSI
              -- hSI : pair = st2, pair : Unit × SystemState
              subst hSI
              -- Goal is now about pair.2
              intro tid' tcb' hObj'
              by_cases hTidEq : tid'.toObjId = waiter.toObjId
              · -- Same thread: the stored TCB is `.blockedOnNotification` with
                -- `pendingMessage := none` — the conjunct's obligation for that
                -- state, discharged by the store itself (WS-RR RR3.5).
                have hSelf := storeObject_objects_eq st1 pair waiter.toObjId _ hObjInv1 hSO2
                rw [hTidEq] at hObj'; rw [hSelf] at hObj'
                simp only [Option.some.injEq, KernelObject.tcb.injEq] at hObj'; subst hObj'
                simp only [TCB.ipcState_setIpcState]
              · -- Different thread: frame
                have hFrame := storeObject_objects_ne st1 pair waiter.toObjId tid'.toObjId
                  _ hTidEq hObjInv1 hSO2
                rw [hFrame] at hObj'
                exact hInv1 tid' tcb' hObj'
  · contradiction
  · contradiction

end SeLe4n.Kernel
