-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Operations.Endpoint
import SeLe4n.Kernel.IPC.DualQueue.Transport

/-!
# WS-SM SM6.B — Bound notifications (`NotificationBind`)

The seL4 *bound notification* relation: a notification can be bound to a single
TCB so that, when the notification is signalled while that TCB is
`BlockedOnReceive`, the signal is delivered **directly** to the bound TCB (the
badge becomes the TCB's receive result) instead of being stored as a pending
badge.  The binding is bidirectional — `Notification.boundTCB` ⇄
`TCB.boundNotification`.

This module adds:

* `bindNotification` / `unbindNotification` — establish / tear down the binding
  (both directions, with the seL4 "not already bound" / "is bound" preconditions).
* `boundDeliveryTarget?` — the pre-resolution: the bound TCB to deliver to, iff
  the notification has no waiters and its bound TCB is `BlockedOnReceive`.
* `notificationSignalBound` — the **canonical** notification signal: a thin
  wrapper that takes the bound-delivery path when applicable (dequeue the bound
  TCB from its endpoint, deliver the badge, wake it) and otherwise falls through
  to the unchanged `notificationSignal`.  The fall-through keeps every existing
  `notificationSignal` proof intact; the bound-delivery branch is fail-safe (a
  dangling or non-`BlockedOnReceive` binding simply falls through).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- §0  `endpointQueueRemoveDual` preserves object-store integrity
-- ============================================================================

/-- WS-SM SM6.B: `endpointQueueRemoveDual` preserves `objects.invExt` — it is
built solely from `storeObject` / `storeTcbQueueLinks`, each of which preserves
the RobinHood object-store invariant.  The structural lemma the bound-delivery
path (which dequeues the bound TCB from its endpoint) needs; mirrors the case
structure of `endpointQueueRemoveDual_scheduler_eq`, threading `invExt` forward
through every branch. -/
theorem endpointQueueRemoveDual_preserves_objects_invExt
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st')) :
    st'.objects.invExt := by
  unfold endpointQueueRemoveDual dualQueueRemovalEnabled dualQueueRemovalGuard SystemState.getObject? at hStep; revert hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp
    | endpoint ep =>
      simp only
      cases hLookup : lookupTcb st tid with
      | none => simp
      | some tcb =>
        simp only
        cases hPPrev : tcb.queuePPrev with
        | none => simp
        | some pprev =>
          simp only
          generalize (if isReceiveQ then ep.receiveQ else ep.sendQ) = q
          -- `v0.35.59`: `cases pprev` precedes the `split`.  `dualQueueRemovalEnabled`
          -- carries the guard, whose own `match pprev` the unfold puts inside the
          -- `if` condition, so `split` would take it before the `if`.
          cases pprev with
            | endpointHead =>
              simp only
              split
              · simp
              · cases hStore1 : storeObject endpointId _ st with
                | error e => simp
                | ok pair1 =>
                  simp only
                  have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair1 hObjInv hStore1
                  cases hNext : tcb.queueNext with
                  | none =>
                    simp only
                    cases hStore2 : storeObject endpointId _ pair1.2 with
                    | error e => simp
                    | ok pair2 =>
                      simp only
                      have hInv2 := storeObject_preserves_objects_invExt' pair1.2 endpointId _ pair2 hInv1 hStore2
                      cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                      | error e => simp
                      | ok st4 =>
                        simp only [Except.ok.injEq, Prod.mk.injEq]
                        intro ⟨_, hEq⟩; subst hEq
                        exact storeTcbQueueLinks_preserves_objects_invExt _ _ tid _ _ _ hInv2 hFinal
                  | some nextTid =>
                    simp only
                    cases hLookupN : lookupTcb pair1.2 nextTid with
                    | none => simp
                    | some nextTcb =>
                      simp only
                      cases hLink : storeTcbQueueLinks pair1.2 nextTid _ _ nextTcb.queueNext with
                      | error e => simp
                      | ok st2 =>
                        have hInv2 := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid _ _ _ hInv1 hLink
                        simp only
                        cases hStore2 : storeObject endpointId _ st2 with
                        | error e => simp
                        | ok pair2 =>
                          simp only
                          have hInv3 := storeObject_preserves_objects_invExt' st2 endpointId _ pair2 hInv2 hStore2
                          cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                          | error e => simp
                          | ok st4 =>
                            simp only [Except.ok.injEq, Prod.mk.injEq]
                            intro ⟨_, hEq⟩; subst hEq
                            exact storeTcbQueueLinks_preserves_objects_invExt _ _ tid _ _ _ hInv3 hFinal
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
                    · cases hLink0 : storeTcbQueueLinks st prevTid prevTcb.queuePrev prevTcb.queuePPrev tcb.queueNext with
                      | error e => simp [hLink0] at heqAp
                      | ok stPrev =>
                        simp [hLink0] at heqAp; subst heqAp
                        have hInv1 := storeTcbQueueLinks_preserves_objects_invExt _ _ prevTid _ _ _ hObjInv hLink0
                        cases hNext : tcb.queueNext with
                        | none =>
                          dsimp only [hNext]
                          cases hStore2 : storeObject endpointId _ stPrev with
                          | error e => simp
                          | ok pair2 =>
                            dsimp only [hStore2]
                            have hInv2 := storeObject_preserves_objects_invExt' stPrev endpointId _ pair2 hInv1 hStore2
                            cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                            | error e => simp
                            | ok st4 =>
                              simp only [Except.ok.injEq, Prod.mk.injEq]
                              intro ⟨_, hEq⟩; subst hEq
                              exact storeTcbQueueLinks_preserves_objects_invExt _ _ tid _ _ _ hInv2 hFinal
                        | some nextTid =>
                          dsimp only [hNext]
                          cases hLookupN : lookupTcb stPrev nextTid with
                          | none => simp
                          | some nextTcb =>
                            dsimp only [hLookupN]
                            cases hLink1 : storeTcbQueueLinks stPrev nextTid _ _ nextTcb.queueNext with
                            | error e => simp
                            | ok st2 =>
                              have hInv2 := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid _ _ _ hInv1 hLink1
                              dsimp only [hLink1]
                              cases hStore2 : storeObject endpointId _ st2 with
                              | error e => simp
                              | ok pair2 =>
                                dsimp only [hStore2]
                                have hInv3 := storeObject_preserves_objects_invExt' st2 endpointId _ pair2 hInv2 hStore2
                                cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                                | error e => simp
                                | ok st4 =>
                                  simp only [Except.ok.injEq, Prod.mk.injEq]
                                  intro ⟨_, hEq⟩; subst hEq
                                  exact storeTcbQueueLinks_preserves_objects_invExt _ _ tid _ _ _ hInv3 hFinal

-- ============================================================================
-- §1  Bind / unbind operations
-- ============================================================================

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- WS-SM SM6.B (`NotificationBind`): bind notification `notificationId` to TCB
`tcbId`, setting **both** directions of the relation (`Notification.boundTCB` and
`TCB.boundNotification`).  Fails with `.illegalState` if either end is already
bound (the seL4 single-binding discipline) or if a thread waits on the
notification (seL4's `decodeBindNotification`: "Notification cannot be bound"
when its queue head or bound TCB is set), and with `.illegalState` if the
object is not a notification (seL4's `decodeBindNotification` answers a
capability that is not a notification capability `seL4_IllegalOperation`). -/
def bindNotification (notificationId : SeLe4n.ObjId) (tcbId : SeLe4n.ThreadId) :
    Kernel Unit :=
  fun st =>
    match st.getNotification? notificationId with
    | some ntfn =>
        match lookupTcb st tcbId with
        | none => .error .objectNotFound
        | some tcb =>
            if ntfn.boundTCB.isSome || tcb.boundNotification.isSome || ntfn.waitHeadCode != 0 then
              .error .illegalState
            else
              match storeObject notificationId
                  (.notification { ntfn with boundTCBCode := SeLe4n.ThreadId.optCode (some tcbId) }) st with
              | .error e => .error e
              | .ok ((), st1) =>
                  match storeObject tcbId.toObjId
                      (.tcb { tcb with boundNotificationCode := SeLe4n.ObjId.optCode (some notificationId) }) st1 with
                  | .error e => .error e
                  | .ok ((), st2) => .ok ((), st2)
    | none =>
        if (st.getObject? notificationId).isSome then .error .illegalState
        else .error .objectNotFound

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- WS-SM SM6.B (`UnbindNotification`): unbind TCB `tcbId` from its bound
notification, clearing **both** directions.  Fails with `.illegalState` if the TCB
is not bound.  Fail-safe: if the notification record has vanished, the TCB side is
still cleared. -/
def unbindNotification (tcbId : SeLe4n.ThreadId) : Kernel Unit :=
  fun st =>
    match lookupTcb st tcbId with
    | none => .error .objectNotFound
    | some tcb =>
        match tcb.boundNotification with
        | none => .error .illegalState
        | some notificationId =>
            match storeObject tcbId.toObjId
                (.tcb { tcb with boundNotificationCode := 0 }) st with
            | .error e => .error e
            | .ok ((), st1) =>
                match st1.getNotification? notificationId with
                | some ntfn =>
                    match storeObject notificationId
                        (.notification { ntfn with boundTCBCode := 0 }) st1 with
                    | .error e => .error e
                    | .ok ((), st2) => .ok ((), st2)
                | none => .ok ((), st1)

-- ============================================================================
-- §1a  Bind / unbind in their slots (WS-ZA ZA5.2)
-- ============================================================================

/-- WS-ZA ZA5.2: a notification object updated through `f`; any other object is
left as it is. -/
@[inline] def mapNotificationObject (f : Notification → Notification) :
    KernelObject → KernelObject
  | .notification n => .notification (f n)
  | o => o

/-- WS-ZA ZA5.2: the bind's two writes, each in its slot: the notification's
bound-thread code, then the thread's bound-notification code. -/
@[inline] def storeBindNotification (st : SystemState) (notificationId : SeLe4n.ObjId)
    (tcbId : SeLe4n.ThreadId) : SystemState :=
  (st.modifyObject notificationId
      (mapNotificationObject fun n => { n with boundTCBCode := tcbId.val + 1 })).updateTcb
    tcbId (fun t => { t with boundNotificationCode := notificationId.val + 1 })

/-- The notification object with its bound-thread code set to `code`; any
other object as it is: `mapNotificationObject` of that write, as a mapper of
the code alone, so the compiled store specialises `modifyObject` on it and
builds no closure. -/
@[inline] def mapNotificationBoundTcb (code : Nat) : KernelObject → KernelObject
  | .notification n => .notification { n with boundTCBCode := code }
  | o => o

/-- **`storeBindNotification` as compiled**: the notification's write through
`mapNotificationBoundTcb`, out of line, so no closure is allocated for it. -/
def storeBindNotificationImpl (st : SystemState) (notificationId : SeLe4n.ObjId)
    (tcbId : SeLe4n.ThreadId) : SystemState :=
  (st.modifyObject notificationId (mapNotificationBoundTcb (tcbId.val + 1))).updateTcb
    tcbId (fun t => { t with boundNotificationCode := notificationId.val + 1 })

@[csimp] theorem storeBindNotification_eq_impl :
    @storeBindNotification = @storeBindNotificationImpl := by
  funext st notificationId tcbId
  have e : mapNotificationObject (fun n => { n with boundTCBCode := tcbId.val + 1 }) =
      mapNotificationBoundTcb (tcbId.val + 1) := by
    funext o; cases o <;> rfl
  unfold storeBindNotification storeBindNotificationImpl
  rw [e]

/-- WS-ZA ZA5.2: **a bind that writes only its slots**: both ends present and
unbound (`bindNotification`'s own checks), the thread unreserved, and both
stores changing only `objects` (`storeLeavesIndexAndTypes`).  The notification
is held, so it is rewritten where it stands at any load (`RHTable.findsKey`) and
the thread's store after it still finds its slot. -/
@[inline] def bindNotificationInPlace (st : SystemState) (notificationId : SeLe4n.ObjId)
    (tcbId : SeLe4n.ThreadId) : Bool :=
  !tcbId.isReserved &&
  (match st.getNotification? notificationId with
   | some n => n.boundTCBCode == 0 && n.waitHeadCode == 0
   | none => false) &&
  (match st.getTcb? tcbId with
   | some t => t.boundNotificationCode == 0
   | none => false) &&
  storeLeavesIndexAndTypes st notificationId .notification &&
  storeLeavesIndexAndTypes st tcbId.toObjId .tcb

/-- WS-ZA ZA5.2: **a bind admitted in place is the specification's.** -/
theorem bindNotification_of_inPlace (st : SystemState) (notificationId : SeLe4n.ObjId)
    (tcbId : SeLe4n.ThreadId) (h : bindNotificationInPlace st notificationId tcbId = true) :
    bindNotification notificationId tcbId st =
      .ok ((), storeBindNotification st notificationId tcbId) := by
  unfold bindNotificationInPlace at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hR, hN⟩, hT⟩, hLN⟩, hLT⟩ := h
  cases hn : st.getNotification? notificationId with
  | none => simp [hn] at hN
  | some n =>
  cases ht : st.getTcb? tcbId with
  | none => simp [ht] at hT
  | some t =>
  simp only [hn, ht, beq_iff_eq, Bool.and_eq_true] at hN hT
  obtain ⟨hN, hW⟩ := hN
  have hW' : (n.waitHeadCode != 0) = false := by simp [hW]
  have hnObj := (SystemState.getNotification?_eq_some_iff st _ n).mp hn
  have hF := SeLe4n.Kernel.RobinHood.RHTable.findsKey_of_get? hnObj
  have htObj := (SystemState.getTcb?_eq_some_iff st tcbId t).mp ht
  have hNe : notificationId ≠ tcbId.toObjId := by
    intro hEq; rw [hEq] at hnObj; rw [hnObj] at htObj; cases htObj
  let n' : KernelObject := .notification { n with boundTCBCode := tcbId.val + 1 }
  have hT1 : ({ st with objects := st.objects.insert notificationId n' } : SystemState).getTcb?
      tcbId = some t := by
    rw [SystemState.getTcb?_eq_some_iff]
    exact (SeLe4n.Kernel.RobinHood.RHTable.get?_insert_ne_of_findsKey _ _ hF hNe).trans htObj
  have hLT1 := storeLeavesIndexAndTypes_insert_of_leaves
    (v := .notification { n with boundTCBCode := tcbId.val + 1 })
    (by simpa only [KernelObject.objectType] using hLN) hLT
  unfold bindNotification
  simp only [hn, lookupTcb, hR, Bool.false_eq_true, ↓reduceIte, ht, Notification.boundTCB,
    TCB.boundNotification, hN, hW', hT, SeLe4n.ThreadId.ofOptCode, SeLe4n.ObjId.ofOptCode,
    Option.isSome_none, Bool.or_self, SeLe4n.ThreadId.optCode_some, SeLe4n.ObjId.optCode_some]
  rw [storeObject_eq_of_leaves (obj := .notification _) hLN]
  simp only
  rw [storeObject_eq_of_leaves (obj := .tcb _) hLT1]
  unfold storeBindNotification SystemState.modifyObject
  rw [SeLe4n.Kernel.RobinHood.RHTable.modify_of_get? hnObj]
  simp only [mapNotificationObject]
  rw [SystemState.updateTcb_eq_of_some hT1]

/-- WS-ZA ZA5.2: the notification a thread is bound to, as its code (`0` for
none), read before the unbind writes. -/
@[inline] def boundNotificationCodeOf (st : SystemState) (tcbId : SeLe4n.ThreadId) : Nat :=
  match st.getTcb? tcbId with
  | some t => t.boundNotificationCode
  | none => 0

/-- WS-ZA ZA5.2: the unbind's two writes, each in its slot: the thread's
bound-notification code, then the notification's bound-thread code. -/
@[inline] def storeUnbindNotification (st : SystemState) (tcbId : SeLe4n.ThreadId)
    (notificationId : SeLe4n.ObjId) : SystemState :=
  (st.updateTcb tcbId (fun t => { t with boundNotificationCode := 0 })).modifyObject
    notificationId (mapNotificationObject fun n => { n with boundTCBCode := 0 })

/-- WS-ZA ZA5.2: **an unbind that writes only its slots**: the thread
unreserved and bound, its notification present, both stores changing only
`objects`, and the thread rewritten where it stands, so the notification's store
after it still finds its slot.  A dangling binding (the notification gone) is
the specification's fail-safe branch and is not admitted here. -/
@[inline] def unbindNotificationInPlace (st : SystemState) (tcbId : SeLe4n.ThreadId) : Bool :=
  let c := boundNotificationCodeOf st tcbId
  !tcbId.isReserved && c != 0 &&
  storeLeavesIndexAndTypes st tcbId.toObjId .tcb &&
  st.objects.findsInPlace tcbId.toObjId &&
  (st.getNotification? ⟨c - 1⟩).isSome &&
  storeLeavesIndexAndTypes st ⟨c - 1⟩ .notification

/-- WS-ZA ZA5.2: **an unbind admitted in place is the specification's.** -/
theorem unbindNotification_of_inPlace (st : SystemState) (tcbId : SeLe4n.ThreadId)
    (h : unbindNotificationInPlace st tcbId = true) :
    unbindNotification tcbId st =
      .ok ((), storeUnbindNotification st tcbId ⟨boundNotificationCodeOf st tcbId - 1⟩) := by
  unfold unbindNotificationInPlace at h
  cases ht : st.getTcb? tcbId with
  | none => simp [boundNotificationCodeOf, ht] at h
  | some t =>
  simp only [boundNotificationCodeOf, ht, Bool.and_eq_true, Bool.not_eq_true',
    bne_iff_ne, ne_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨hR, hC⟩, hLT⟩, hF⟩, hN⟩, hLN⟩ := h
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hC
  simp only [hk, Nat.succ_sub_one] at hN hLN ⊢
  cases hn : st.getNotification? ⟨k⟩ with
  | none => simp [hn] at hN
  | some n =>
  have hnObj := (SystemState.getNotification?_eq_some_iff st _ n).mp hn
  have htObj := (SystemState.getTcb?_eq_some_iff st tcbId t).mp ht
  have hNe : tcbId.toObjId ≠ ⟨k⟩ := by
    intro hEq; rw [hEq] at htObj; rw [htObj] at hnObj; cases hnObj
  have hn1 : (st.updateTcb tcbId (fun t => { t with boundNotificationCode := 0 })).objects[
      (⟨k⟩ : SeLe4n.ObjId)]? = some (.notification n) :=
    (updateTcb_get?_ne_of_findsInPlace _ ht hF hNe).trans hnObj
  have hLN1 := updateTcb_storeLeaves (fun t => { t with boundNotificationCode := 0 }) ht hF hLN
  unfold unbindNotification
  simp only [lookupTcb, hR, Bool.false_eq_true, ↓reduceIte, ht, TCB.boundNotification, hk,
    SeLe4n.ObjId.ofOptCode]
  rw [storeObject_eq_of_leaves (obj := .tcb _) hLT,
    ← SystemState.updateTcb_eq_of_some ht (fun t => { t with boundNotificationCode := 0 })]
  simp only
  rw [(SystemState.getNotification?_eq_some_iff _ _ n).mpr hn1]
  simp only
  rw [storeObject_eq_of_leaves (obj := .notification _) hLN1]
  unfold storeUnbindNotification SystemState.modifyObject
  rw [SeLe4n.Kernel.RobinHood.RHTable.modify_of_get? hn1]
  rfl

/-- **seL4's `UnbindNotification` checks**, read before any write: the thread
unreserved and bound.  Exactly the unbind's refusals
(`unbindNotificationAdmitted_of_refusalAt_none`): a bound thread is held, so its
store rewrites it in its slot at any load, and the notification's store after it
rewrites the notification in its slot, or, on a dangling binding (no
notification at the bound id), leaves the table as it is, the specification's
fail-safe branch. -/
@[inline] def unbindNotificationAdmitted (st : SystemState) (tcbId : SeLe4n.ThreadId) : Bool :=
  !tcbId.isReserved && boundNotificationCodeOf st tcbId != 0

/-- **An admitted unbind is its writes**, a dangling binding among them. -/
theorem unbindNotification_of_admitted (st : SystemState) (tcbId : SeLe4n.ThreadId)
    (h : unbindNotificationAdmitted st tcbId = true) :
    unbindNotification tcbId st =
      .ok ((), storeUnbindNotification st tcbId ⟨boundNotificationCodeOf st tcbId - 1⟩) := by
  unfold unbindNotificationAdmitted at h
  cases ht : st.getTcb? tcbId with
  | none => simp [boundNotificationCodeOf, ht] at h
  | some t =>
  simp only [boundNotificationCodeOf, ht, Bool.and_eq_true, Bool.not_eq_true',
    bne_iff_ne, ne_eq] at h ⊢
  obtain ⟨hR, hC⟩ := h
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hC
  simp only [hk, Nat.succ_sub_one]
  have htObj := (SystemState.getTcb?_eq_some_iff st tcbId t).mp ht
  have hLT : storeLeavesIndexAndTypes st tcbId.toObjId .tcb = true := by
    unfold storeLeavesIndexAndTypes storeKeepsKind; rw [htObj]; rfl
  unfold unbindNotification
  simp only [lookupTcb, hR, Bool.false_eq_true, ↓reduceIte, ht, TCB.boundNotification, hk,
    SeLe4n.ObjId.ofOptCode]
  rw [storeObject_eq_of_leaves (obj := .tcb _) hLT,
    ← SystemState.updateTcb_eq_of_some ht (fun t => { t with boundNotificationCode := 0 })]
  simp only
  cases hn : (st.updateTcb tcbId (fun t => { t with boundNotificationCode := 0 })).getNotification?
      ⟨k⟩ with
  | some n =>
    have hn1 := (SystemState.getNotification?_eq_some_iff _ _ n).mp hn
    have hLN1 : storeLeavesIndexAndTypes (st.updateTcb tcbId
        (fun t => { t with boundNotificationCode := 0 })) ⟨k⟩ .notification = true := by
      unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hn1]; rfl
    simp only
    rw [storeObject_eq_of_leaves (obj := .notification _) hLN1]
    unfold storeUnbindNotification SystemState.modifyObject
    rw [SeLe4n.Kernel.RobinHood.RHTable.modify_of_get? hn1]
    rfl
  | none =>
    simp only
    unfold storeUnbindNotification SystemState.modifyObject
    congr 2
    cases ho : (st.updateTcb tcbId (fun t => { t with boundNotificationCode := 0 })).objects.get?
        ⟨k⟩ with
    | none => unfold SeLe4n.Kernel.RobinHood.RHTable.modify; rw [ho]
    | some o =>
      have hfo : mapNotificationObject (fun n => { n with boundTCBCode := 0 }) o = o := by
        cases o with
        | notification n0 =>
          have : (st.updateTcb tcbId (fun t => { t with boundNotificationCode := 0 })).objects[
              (⟨k⟩ : SeLe4n.ObjId)]? = some (.notification n0) := ho
          rw [(SystemState.getNotification?_eq_some_iff _ _ n0).mpr this] at hn
          cases hn
        | _ => rfl
      rw [SeLe4n.Kernel.RobinHood.RHTable.modify_of_get? ho, hfo,
        SeLe4n.Kernel.RobinHood.RHTable.insert_of_findsKey _ _
          (SeLe4n.Kernel.RobinHood.RHTable.findsKey_of_get? ho),
        SeLe4n.Kernel.RobinHood.RHTable.insertNoResize_eq_self_of_get? _ _ _ ho]

-- ============================================================================
-- §2  Bound-delivery pre-resolution
-- ============================================================================

/-- WS-SM SM6.B: the bound-delivery target of a signal to `notificationId` — the
bound TCB `t` together with the endpoint `epId` it is blocked on, iff the
notification has **no waiters** and its bound TCB is currently `BlockedOnReceive`.
`none` otherwise (fall through to the normal signal).  Pure, fail-safe (a dangling
binding or a non-receiving bound TCB resolves to `none`). -/
noncomputable def boundDeliveryTarget? (st : SystemState) (notificationId : SeLe4n.ObjId) :
    Option (SeLe4n.ThreadId × SeLe4n.ObjId) :=
  match st.getNotification? notificationId with
  | some ntfn =>
      -- WS-ZA ZA4.4: an empty queue is a zero head code (`waitHeadCode_eq_zero_iff`).
      if ntfn.waitHeadCode = 0 then
        match ntfn.boundTCB with
        | some t =>
            match st.getTcb? t with
            | some tcb =>
                match tcb.ipcState with
                | .blockedOnReceive epId => some (t, epId)
                | _ => none
            | none => none
        | none => none
      else none
  | none => none

/-- `boundDeliveryTarget?` as compiled (WS-ZA ZA6.35): the same definition,
inlined into each caller, so a caller that only tests or takes apart the
answer builds neither the pair nor its `some`. -/
@[inline] def boundDeliveryTargetImpl? (st : SystemState) (notificationId : SeLe4n.ObjId) :
    Option (SeLe4n.ThreadId × SeLe4n.ObjId) :=
  match st.getNotification? notificationId with
  | some ntfn =>
      if ntfn.waitHeadCode = 0 then
        match ntfn.boundTCB with
        | some t =>
            match st.getTcb? t with
            | some tcb =>
                match tcb.ipcState with
                | .blockedOnReceive epId => some (t, epId)
                | _ => none
            | none => none
        | none => none
      else none
  | none => none

@[csimp] theorem boundDeliveryTarget?_eq_impl :
    @boundDeliveryTarget? = @boundDeliveryTargetImpl? := rfl

/-- WS-SM SM6.B: what a resolved bound-delivery target says about the state —
the bound TCB exists and is blocked on exactly the endpoint the resolution
names.

Read off the definition once.  Every proof of the delivery path needs both
halves (the splice needs the endpoint, the receive-completing store needs the
blocking state), and re-running the four-deep match at each of them is the
enumeration-instead-of-derivation shape. -/
theorem boundDeliveryTarget?_some (st : SystemState) (notificationId : SeLe4n.ObjId)
    (t : SeLe4n.ThreadId) (epId : SeLe4n.ObjId)
    (h : boundDeliveryTarget? st notificationId = some (t, epId)) :
    ∃ tcb, st.getTcb? t = some tcb ∧ tcb.ipcState = .blockedOnReceive epId := by
  unfold boundDeliveryTarget? at h
  repeat' split at h
  all_goals simp_all

-- ============================================================================
-- §3  Bound-aware notification signal (single-core canonical)
-- ============================================================================

/-- WS-SM SM6.B: the canonical notification signal.  When `boundDeliveryTarget?`
applies, deliver the badge directly to the bound TCB — dequeue it from its
endpoint receive queue (`endpointQueueRemoveDual`), write the badge into its
badge register and mark it `.ready` (`storeTcbSignalBoundWoken`, seL4's
`sendSignal`), then make it runnable.  Otherwise fall
through to the unchanged single-core `notificationSignal` (so every existing
`notificationSignal` proof carries over verbatim). -/
def notificationSignalBound (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge) :
    Kernel Unit :=
  fun st =>
    match boundDeliveryTarget? st notificationId with
    | some (t, epId) =>
        match endpointQueueRemoveDual epId true t st with
        | .error e => .error e
        | .ok ((), st1) =>
            -- IPC de-threading D3 (Finding F-1): the bound TCB was
            -- `.blockedOnReceive`; a non-`Call` badge delivery clears its
            -- server-first `pendingReceiveReply` stash (no `Call` arrived).
            match storeTcbSignalBoundWoken st1 t badge with
            | .error e => .error e
            | .ok st2 => .ok ((), ensureRunnable st2 t)
    | none => notificationSignal notificationId badge st

end SeLe4n.Kernel
