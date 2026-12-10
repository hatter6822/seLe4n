-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.API

/-!
# The notification bind and unbind under the projection

The live `.tcbBindNotification` arm (`tcbBindNotificationArm` with the checked
bind, `bindNotificationChecked`) and the `.tcbUnbindNotification` arm
(`unbindNotification`) each write two objects: the target thread's TCB and
the notification it is bound to.  Their projection theorems are stated over
the operation's step (WS-SX SX52, D78/D80):

* the unbind is invisible when the target's TCB and its bound notification
  are hidden;
* the checked bind is invisible when the target thread is hidden: the bind's
  two-way gate admits only a notification with the thread's label, so the
  notification is hidden with it.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

section NotificationBindProjection

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **`unbindNotification` is invisible** when the target's TCB and the
notification it is bound to are hidden. -/
theorem unbindNotification_preserves_projection {st st' : SystemState}
    {tcbId : SeLe4n.ThreadId}
    (hTcbHigh : objectObservable ctx observer tcbId.toObjId = false)
    (hNtfnHigh : ∀ tcb n, lookupTcb st tcbId = some tcb → tcb.boundNotification = some n →
        objectObservable ctx observer n = false)
    (hObjInv : st.objects.invExt)
    (hStep : unbindNotification tcbId st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold unbindNotification at hStep
  split at hStep
  · cases hStep
  · next tcb hT =>
    split at hStep
    · cases hStep
    · next n hB =>
      split at hStep
      · cases hStep
      · next st1 hS1 =>
        have h1 := storeObject_preserves_projection ctx observer st st1 _ _ hTcbHigh hObjInv hS1
        have hInv1 := storeObject_preserves_objects_invExt' st _ _ _ hObjInv hS1
        split at hStep
        · split at hStep
          · cases hStep
          · next st2 hS2 =>
            cases hStep
            exact (storeObject_preserves_projection ctx observer st1 _ _ _
              (hNtfnHigh tcb n hT hB) hInv1 hS2).trans h1
        · cases hStep; exact h1

/-- **`bindNotification` is invisible** when the notification and the
target's TCB are hidden. -/
theorem bindNotification_preserves_projection {st st' : SystemState}
    {notificationId : SeLe4n.ObjId} {tcbId : SeLe4n.ThreadId}
    (hNtfnHigh : objectObservable ctx observer notificationId = false)
    (hTcbHigh : objectObservable ctx observer tcbId.toObjId = false)
    (hObjInv : st.objects.invExt)
    (hStep : bindNotification notificationId tcbId st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold bindNotification at hStep
  split at hStep
  · split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · split at hStep
        · cases hStep
        · next st1 hS1 =>
          have h1 := storeObject_preserves_projection ctx observer st st1 _ _ hNtfnHigh hObjInv hS1
          have hInv1 := storeObject_preserves_objects_invExt' st _ _ _ hObjInv hS1
          split at hStep
          · cases hStep
          · next st2 hS2 =>
            cases hStep
            exact (storeObject_preserves_projection ctx observer st1 _ _ _ hTcbHigh hInv1
              hS2).trans h1
  · split at hStep <;> cases hStep

/-- **The checked bind is invisible** when the target thread is hidden, both
its identity and its TCB. -/
theorem bindNotificationChecked_preserves_projection {st st' : SystemState}
    {notificationId : SeLe4n.ObjId} {tcbId : SeLe4n.ThreadId}
    (hThreadHigh : threadObservable ctx observer tcbId = false)
    (hTcbHigh : objectObservable ctx observer tcbId.toObjId = false)
    (hObjInv : st.objects.invExt)
    (hStep : bindNotificationChecked ctx notificationId tcbId st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold bindNotificationChecked at hStep
  split at hStep
  · next hGate =>
    exact bindNotification_preserves_projection
      (notificationObjectHigh_of_admittedThreadHigh ctx observer _ _ hGate hThreadHigh)
      hTcbHigh hObjInv hStep
  · cases hStep

/-- **The live `.tcbBindNotification` arm is invisible** when the thread its
capability names is hidden: the arm resolves the caller's notification
capability, reads, and runs the checked bind on that thread. -/
theorem tcbBindNotificationArm_checked_preserves_projection {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {xc : Nat} {tcbObjId : SeLe4n.ObjId}
    (hThreadHigh : threadObservable ctx observer (SeLe4n.ThreadId.ofNat tcbObjId.toNat) = false)
    (hTcbHigh : objectObservable ctx observer (SeLe4n.ThreadId.ofNat tcbObjId.toNat).toObjId = false)
    (hObjInv : st.objects.invExt)
    (hStep : tcbBindNotificationArm (bindNotificationChecked ctx) tid xc tcbObjId st =
      .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold tcbBindNotificationArm at hStep
  split at hStep
  · cases hStep
  · split at hStep
    · dsimp only at hStep
      split at hStep
      · cases hStep
      · exact bindNotificationChecked_preserves_projection hThreadHigh hTcbHigh hObjInv hStep
    · cases hStep

end NotificationBindProjection

end SeLe4n.Kernel
