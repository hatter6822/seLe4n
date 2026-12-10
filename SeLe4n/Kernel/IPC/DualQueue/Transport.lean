-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.DualQueue.Core
import SeLe4n.Kernel.IPC.DualQueue.SenderMessage

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- WS-F1: Transport lemmas for endpointQueuePopHead
-- ============================================================================

/-- WS-F1: endpointQueuePopHead does not modify the scheduler. -/
theorem endpointQueuePopHead_scheduler_eq
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (tid : SeLe4n.ThreadId)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, _headTcb, st')) :
    st'.scheduler = st.scheduler := by
  unfold endpointQueuePopHead SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep; revert hStep
      cases hHead : (if isReceiveQ then ep.receiveQ else ep.sendQ).head with
      | none => simp
      | some headTid =>
        simp only []
        cases hLookup : lookupTcb st headTid with
        | none => simp
        | some headTcb =>
          simp only []
          cases hStore : storeObject endpointId _ st with
          | error e => simp
          | ok pair => simp only []; cases hNext : headTcb.queueNext with
            | none =>
              simp only []
              cases hFinal : storeTcbQueueLinks pair.2 headTid none none none with
              | error e => simp
              | ok st3 =>
                simp only [Except.ok.injEq, Prod.mk.injEq]
                intro ⟨_, _, hEq⟩; subst hEq
                exact (storeTcbQueueLinks_scheduler_eq _ _ headTid none none none hFinal).trans
                  (storeObject_scheduler_eq _ _ endpointId _ hStore)
            | some nextTid =>
              simp only []
              cases hLookupNext : lookupTcb pair.2 nextTid with
              | none => simp
              | some nextTcb =>
                simp only []
                cases hLink : storeTcbQueueLinks pair.2 nextTid none (some QueuePPrev.endpointHead) nextTcb.queueNext with
                | error e => simp
                | ok st2 =>
                  simp only []
                  cases hFinal : storeTcbQueueLinks st2 headTid none none none with
                  | error e => simp
                  | ok st3 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, _, hEq⟩; subst hEq
                    exact (storeTcbQueueLinks_scheduler_eq _ _ headTid none none none hFinal).trans
                      ((storeTcbQueueLinks_scheduler_eq _ _ nextTid none (some QueuePPrev.endpointHead) nextTcb.queueNext hLink).trans
                        (storeObject_scheduler_eq _ _ endpointId _ hStore))

/-- `endpointQueuePopHead` leaves the machine registers untouched. -/
theorem endpointQueuePopHead_machine_eq
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (tid : SeLe4n.ThreadId)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, _headTcb, st')) :
    st'.machine = st.machine := by
  unfold endpointQueuePopHead SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep; revert hStep
      cases hHead : (if isReceiveQ then ep.receiveQ else ep.sendQ).head with
      | none => simp
      | some headTid =>
        simp only []
        cases hLookup : lookupTcb st headTid with
        | none => simp
        | some headTcb =>
          simp only []
          cases hStore : storeObject endpointId _ st with
          | error e => simp
          | ok pair => simp only []; cases hNext : headTcb.queueNext with
            | none =>
              simp only []
              cases hFinal : storeTcbQueueLinks pair.2 headTid none none none with
              | error e => simp
              | ok st3 =>
                simp only [Except.ok.injEq, Prod.mk.injEq]
                intro ⟨_, _, hEq⟩; subst hEq
                exact (storeTcbQueueLinks_machine_eq _ _ headTid none none none hFinal).trans
                  (storeObject_machine_eq _ _ endpointId _ hStore)
            | some nextTid =>
              simp only []
              cases hLookupNext : lookupTcb pair.2 nextTid with
              | none => simp
              | some nextTcb =>
                simp only []
                cases hLink : storeTcbQueueLinks pair.2 nextTid none (some QueuePPrev.endpointHead) nextTcb.queueNext with
                | error e => simp
                | ok st2 =>
                  simp only []
                  cases hFinal : storeTcbQueueLinks st2 headTid none none none with
                  | error e => simp
                  | ok st3 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, _, hEq⟩; subst hEq
                    exact (storeTcbQueueLinks_machine_eq _ _ headTid none none none hFinal).trans
                      ((storeTcbQueueLinks_machine_eq _ _ nextTid none (some QueuePPrev.endpointHead) nextTcb.queueNext hLink).trans
                        (storeObject_machine_eq _ _ endpointId _ hStore))

/-- WS-F1: endpointQueuePopHead backward-preserves endpoints at oid ≠ endpointId. -/
theorem endpointQueuePopHead_endpoint_backward_ne
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (oid : SeLe4n.ObjId) (ep : Endpoint)
    (hNe : oid ≠ endpointId)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, _headTcb, st'))
    (hEp : st'.objects[oid]? = some (.endpoint ep)) :
    st.objects[oid]? = some (.endpoint ep) := by
  unfold endpointQueuePopHead SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint epOrig =>
      simp only [hObj] at hStep; revert hStep
      cases hHead : (if isReceiveQ then epOrig.receiveQ else epOrig.sendQ).head with
      | none => simp
      | some headTid =>
        simp only []
        cases hLookup : lookupTcb st headTid with
        | none => simp
        | some headTcb =>
          simp only []
          cases hStore : storeObject endpointId _ st with
          | error e => simp
          | ok pair => simp only []; cases hNext : headTcb.queueNext with
            | none =>
              simp only []
              cases hFinal : storeTcbQueueLinks pair.2 headTid none none none with
              | error e => simp
              | ok st3 =>
                simp only [Except.ok.injEq, Prod.mk.injEq]
                intro ⟨_, _, hEq⟩; subst hEq
                have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                have h1 := storeTcbQueueLinks_endpoint_backward _ _ headTid none none none oid ep hInv1 hFinal hEp
                rwa [storeObject_objects_ne st pair.2 endpointId oid _ hNe hObjInv hStore] at h1
            | some nextTid =>
              simp only []
              cases hLookupNext : lookupTcb pair.2 nextTid with
              | none => simp
              | some nextTcb =>
                simp only []
                cases hLink : storeTcbQueueLinks pair.2 nextTid none (some QueuePPrev.endpointHead) nextTcb.queueNext with
                | error e => simp
                | ok st2 =>
                  simp only []
                  cases hFinal : storeTcbQueueLinks st2 headTid none none none with
                  | error e => simp
                  | ok st3 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, _, hEq⟩; subst hEq
                    have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                    have hInv2 := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid none (some QueuePPrev.endpointHead) nextTcb.queueNext hInv1 hLink
                    have h3 := storeTcbQueueLinks_endpoint_backward _ _ headTid none none none oid ep hInv2 hFinal hEp
                    have h2 := storeTcbQueueLinks_endpoint_backward _ _ nextTid none (some QueuePPrev.endpointHead) nextTcb.queueNext oid ep hInv1 hLink h3
                    rwa [storeObject_objects_ne st pair.2 endpointId oid _ hNe hObjInv hStore] at h2

/-- WS-L3/L3-C: endpointQueuePopHead forward-preserves endpoints. If an endpoint
exists at oid before popHead, some endpoint still exists there after. -/
theorem endpointQueuePopHead_endpoint_forward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (headTcb : TCB) (oid : SeLe4n.ObjId) (ep : Endpoint)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, headTcb, st'))
    (hEp : st.objects[oid]? = some (.endpoint ep)) :
    ∃ ep', st'.objects[oid]? = some (.endpoint ep') := by
  unfold endpointQueuePopHead SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint epOrig =>
      simp only [hObj] at hStep; revert hStep
      cases hHead : (if isReceiveQ then epOrig.receiveQ else epOrig.sendQ).head with
      | none => simp
      | some headTid =>
        simp only []; cases hLookup : lookupTcb st headTid with
        | none => simp
        | some headTcbR =>
          simp only []
          cases headTcbR.queueNext with
          | none =>
            simp only []
            cases hStore : storeObject endpointId _ st with
            | error e => simp
            | ok pair =>
              dsimp only [hStore]; cases hLink : storeTcbQueueLinks pair.2 headTid none none none with
              | error e => simp
              | ok st3 =>
                simp only [Except.ok.injEq, Prod.mk.injEq]
                intro ⟨_, _, hEq⟩; subst hEq
                -- Endpoint at oid survives storeObject (at endpointId) then storeTcbQueueLinks (at headTid)
                have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                have hEpSt1 : ∃ ep1, pair.2.objects[oid]? = some (.endpoint ep1) := by
                  by_cases h : oid = endpointId
                  · subst h; exact ⟨_, storeObject_objects_eq' st oid _ pair hObjInv hStore⟩
                  · exact ⟨ep, by rw [storeObject_objects_ne st pair.2 endpointId oid _ h hObjInv hStore]; exact hEp⟩
                obtain ⟨ep1, hEp1⟩ := hEpSt1
                exact storeTcbQueueLinks_endpoint_forward _ _ headTid none none none oid ep1 hInv1 hLink hEp1
          | some nextTid =>
            simp only []
            cases hStore : storeObject endpointId _ st with
            | error e => simp
            | ok pair =>
              dsimp only [hStore]
              cases hLookupN : lookupTcb pair.2 nextTid with
              | none => simp
              | some nextTcb =>
                dsimp only [hLookupN]
                cases hLink1 : storeTcbQueueLinks pair.2 nextTid none (some QueuePPrev.endpointHead) nextTcb.queueNext with
                | error e => simp
                | ok st2 =>
                  dsimp only [hLink1]
                  cases hLink2 : storeTcbQueueLinks st2 headTid none none none with
                  | error e => simp
                  | ok st3 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, _, hEq⟩; subst hEq
                    -- Chain: storeObject → storeTcbQueueLinks (nextTid) → storeTcbQueueLinks (headTid)
                    have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                    have hEpSt1 : ∃ ep1, pair.2.objects[oid]? = some (.endpoint ep1) := by
                      by_cases h : oid = endpointId
                      · subst h; exact ⟨_, storeObject_objects_eq' st oid _ pair hObjInv hStore⟩
                      · exact ⟨ep, by rw [storeObject_objects_ne st pair.2 endpointId oid _ h hObjInv hStore]; exact hEp⟩
                    obtain ⟨ep1, hEp1⟩ := hEpSt1
                    have hInv2 := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid none _ nextTcb.queueNext hInv1 hLink1
                    obtain ⟨ep2, hEp2⟩ := storeTcbQueueLinks_endpoint_forward _ _ nextTid none _ nextTcb.queueNext oid ep1 hInv1 hLink1 hEp1
                    exact storeTcbQueueLinks_endpoint_forward _ _ headTid none none none oid ep2 hInv2 hLink2 hEp2

/-- WS-F1: endpointQueuePopHead backward-preserves notifications. -/
theorem endpointQueuePopHead_notification_backward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (oid : SeLe4n.ObjId) (ntfn : Notification)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, _headTcb, st'))
    (hNtfn : st'.objects[oid]? = some (.notification ntfn)) :
    st.objects[oid]? = some (.notification ntfn) := by
  unfold endpointQueuePopHead SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep; revert hStep
      cases hHead : (if isReceiveQ then ep.receiveQ else ep.sendQ).head with
      | none => simp
      | some headTid =>
        simp only []
        cases hLookup : lookupTcb st headTid with
        | none => simp
        | some headTcb =>
          simp only []
          cases hStore : storeObject endpointId _ st with
          | error e => simp
          | ok pair => simp only []; cases hNext : headTcb.queueNext with
            | none =>
              simp only []
              cases hFinal : storeTcbQueueLinks pair.2 headTid none none none with
              | error e => simp
              | ok st3 =>
                simp only [Except.ok.injEq, Prod.mk.injEq]
                intro ⟨_, _, hEq⟩; subst hEq
                have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                have h1 := storeTcbQueueLinks_notification_backward _ _ headTid none none none oid ntfn hInv1 hFinal hNtfn
                by_cases hEqId : oid = endpointId
                · subst hEqId; rw [storeObject_objects_eq' st oid _ pair hObjInv hStore] at h1; cases h1
                · rwa [storeObject_objects_ne st pair.2 endpointId oid _ hEqId hObjInv hStore] at h1
            | some nextTid =>
              simp only []
              cases hLookupNext : lookupTcb pair.2 nextTid with
              | none => simp
              | some nextTcb =>
                simp only []
                cases hLink : storeTcbQueueLinks pair.2 nextTid none (some QueuePPrev.endpointHead) nextTcb.queueNext with
                | error e => simp
                | ok st2 =>
                  simp only []
                  cases hFinal : storeTcbQueueLinks st2 headTid none none none with
                  | error e => simp
                  | ok st3 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, _, hEq⟩; subst hEq
                    have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                    have hInv2 := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid none (some QueuePPrev.endpointHead) nextTcb.queueNext hInv1 hLink
                    have h3 := storeTcbQueueLinks_notification_backward _ _ headTid none none none oid ntfn hInv2 hFinal hNtfn
                    have h2 := storeTcbQueueLinks_notification_backward _ _ nextTid none (some QueuePPrev.endpointHead) nextTcb.queueNext oid ntfn hInv1 hLink h3
                    by_cases hEqId : oid = endpointId
                    · subst hEqId; rw [storeObject_objects_eq' st oid _ pair hObjInv hStore] at h2; cases h2
                    · rwa [storeObject_objects_ne st pair.2 endpointId oid _ hEqId hObjInv hStore] at h2

/-- WS-F1: endpointQueuePopHead forward-preserves TCB existence. If a TCB exists
at oid in the pre-state, some TCB exists at oid in the post-state. -/
theorem endpointQueuePopHead_tcb_forward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (oid : SeLe4n.ObjId) (tcb : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, _headTcb, st'))
    (hTcb : st.objects[oid]? = some (.tcb tcb)) :
    ∃ tcb', st'.objects[oid]? = some (.tcb tcb') := by
  unfold endpointQueuePopHead SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep; revert hStep
      have hNe : oid ≠ endpointId := by intro h; subst h; rw [hTcb] at hObj; cases hObj
      cases hHead : (if isReceiveQ then ep.receiveQ else ep.sendQ).head with
      | none => simp
      | some headTid =>
        simp only []
        cases hLookup : lookupTcb st headTid with
        | none => simp
        | some headTcb =>
          simp only []
          cases hStore : storeObject endpointId _ st with
          | error e => simp
          | ok pair =>
            simp only []
            have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
            have hTcb1 : pair.2.objects[oid]? = some (.tcb tcb) := by
              rw [storeObject_objects_ne st pair.2 endpointId oid _ hNe hObjInv hStore]; exact hTcb
            cases hNext : headTcb.queueNext with
            | none =>
              simp only []
              cases hFinal : storeTcbQueueLinks pair.2 headTid none none none with
              | error e => simp
              | ok st3 =>
                simp only [Except.ok.injEq, Prod.mk.injEq]
                intro ⟨_, _, hEq⟩; subst hEq
                exact storeTcbQueueLinks_tcb_forward pair.2 st3 headTid none none none oid tcb hInv1 hFinal hTcb1
            | some nextTid =>
              simp only []
              cases hLookupNext : lookupTcb pair.2 nextTid with
              | none => simp
              | some nextTcb =>
                simp only []
                cases hLink : storeTcbQueueLinks pair.2 nextTid none (some QueuePPrev.endpointHead) nextTcb.queueNext with
                | error e => simp
                | ok st2 =>
                  simp only []
                  have hInv2 := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid _ _ _ hInv1 hLink
                  obtain ⟨tcb2, hTcb2⟩ := storeTcbQueueLinks_tcb_forward pair.2 st2 nextTid _ _ _ oid tcb hInv1 hLink hTcb1
                  cases hFinal : storeTcbQueueLinks st2 headTid none none none with
                  | error e => simp
                  | ok st3 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, _, hEq⟩; subst hEq
                    exact storeTcbQueueLinks_tcb_forward st2 st3 headTid none none none oid tcb2 hInv2 hFinal hTcb2

/-- WS-F1: endpointQueuePopHead backward-preserves TCB ipcStates. For any TCB
in the post-state, a TCB with the same ipcState exists in the pre-state. -/
theorem endpointQueuePopHead_tcb_ipcState_backward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (anyTid : SeLe4n.ThreadId) (tcb' : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, _headTcb, st'))
    (hTcb' : st'.objects[anyTid.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[anyTid.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState := by
  unfold endpointQueuePopHead SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep; revert hStep
      cases hHead : (if isReceiveQ then ep.receiveQ else ep.sendQ).head with
      | none => simp
      | some headTid =>
        simp only []
        cases hLookup : lookupTcb st headTid with
        | none => simp
        | some headTcb =>
          simp only []
          cases hStore : storeObject endpointId _ st with
          | error e => simp
          | ok pair =>
            simp only []
            cases hNext : headTcb.queueNext with
            | none =>
              simp only []
              cases hFinal : storeTcbQueueLinks pair.2 headTid none none none with
              | error e => simp
              | ok st3 =>
                simp only [Except.ok.injEq, Prod.mk.injEq]
                intro ⟨_, _, hEq⟩; subst hEq
                have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                obtain ⟨tcb1, hTcb1, hIpc1⟩ := storeTcbQueueLinks_tcb_ipcState_backward _ _ headTid none none none hInv1 hFinal anyTid tcb' hTcb'
                by_cases hEqEp : anyTid.toObjId = endpointId
                · rw [hEqEp] at hTcb1; rw [storeObject_objects_eq' st endpointId _ pair hObjInv hStore] at hTcb1; cases hTcb1
                · rw [storeObject_objects_ne st pair.2 endpointId anyTid.toObjId _ hEqEp hObjInv hStore] at hTcb1
                  exact ⟨tcb1, hTcb1, hIpc1⟩
            | some nextTid =>
              simp only []
              cases hLookupNext : lookupTcb pair.2 nextTid with
              | none => simp
              | some nextTcb =>
                simp only []
                cases hLink : storeTcbQueueLinks pair.2 nextTid none (some QueuePPrev.endpointHead) nextTcb.queueNext with
                | error e => simp
                | ok st2 =>
                  simp only []
                  cases hFinal : storeTcbQueueLinks st2 headTid none none none with
                  | error e => simp
                  | ok st3 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, _, hEq⟩; subst hEq
                    have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                    have hInv2 := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid _ _ _ hInv1 hLink
                    obtain ⟨tcb2, hTcb2, hIpc2⟩ := storeTcbQueueLinks_tcb_ipcState_backward _ _ headTid none none none hInv2 hFinal anyTid tcb' hTcb'
                    obtain ⟨tcb1, hTcb1, hIpc1⟩ := storeTcbQueueLinks_tcb_ipcState_backward _ _ nextTid _ _ _ hInv1 hLink anyTid tcb2 hTcb2
                    by_cases hEqEp : anyTid.toObjId = endpointId
                    · rw [hEqEp] at hTcb1; rw [storeObject_objects_eq' st endpointId _ pair hObjInv hStore] at hTcb1; cases hTcb1
                    · rw [storeObject_objects_ne st pair.2 endpointId anyTid.toObjId _ hEqEp hObjInv hStore] at hTcb1
                      exact ⟨tcb1, hTcb1, hIpc1.trans hIpc2⟩

/-- IPC de-threading D3: `endpointQueuePopHead` exact-preserves `.reply` objects
(it writes only the endpoint object + queue-link TCBs).  Mirror of
`endpointQueuePopHead_notification_backward`, but in the forward direction (a
present pre-state reply survives unchanged): the rendezvous-branch reply-freshness
transport reads this. -/
theorem endpointQueuePopHead_preserves_reply
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (_headTcb : TCB) (oid : SeLe4n.ObjId) (r : SeLe4n.Kernel.Reply)
    (hReply : st.objects[oid]? = some (.reply r))
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, _headTcb, st')) :
    st'.objects[oid]? = some (.reply r) := by
  unfold endpointQueuePopHead SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep; revert hStep
      have hNe : oid ≠ endpointId := by intro h; subst h; rw [hReply] at hObj; cases hObj
      cases hHead : (if isReceiveQ then ep.receiveQ else ep.sendQ).head with
      | none => simp
      | some headTid =>
        simp only []
        cases hLookup : lookupTcb st headTid with
        | none => simp
        | some headTcb =>
          simp only []
          cases hStore : storeObject endpointId _ st with
          | error e => simp
          | ok pair =>
            simp only []
            have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
            have hReply1 : pair.2.objects[oid]? = some (.reply r) := by
              rw [storeObject_objects_ne st pair.2 endpointId oid _ hNe hObjInv hStore]; exact hReply
            cases hNext : headTcb.queueNext with
            | none =>
              simp only []
              cases hFinal : storeTcbQueueLinks pair.2 headTid none none none with
              | error e => simp
              | ok st3 =>
                simp only [Except.ok.injEq, Prod.mk.injEq]
                intro ⟨_, _, hEq⟩; subst hEq
                exact storeTcbQueueLinks_reply_forward pair.2 st3 headTid none none none oid r hInv1 hFinal hReply1
            | some nextTid =>
              simp only []
              cases hLookupNext : lookupTcb pair.2 nextTid with
              | none => simp
              | some nextTcb =>
                simp only []
                cases hLink : storeTcbQueueLinks pair.2 nextTid none (some QueuePPrev.endpointHead) nextTcb.queueNext with
                | error e => simp
                | ok st2 =>
                  simp only []
                  have hInv2 := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid _ _ _ hInv1 hLink
                  have hReply2 := storeTcbQueueLinks_reply_forward pair.2 st2 nextTid _ _ _ oid r hInv1 hLink hReply1
                  cases hFinal : storeTcbQueueLinks st2 headTid none none none with
                  | error e => simp
                  | ok st3 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, _, hEq⟩; subst hEq
                    exact storeTcbQueueLinks_reply_forward st2 st3 headTid none none none oid r hInv2 hFinal hReply2

/-- IPC de-threading D3: `endpointQueuePopHead` preserves `pendingReceiveReply`
backward (writes only the endpoint object + queue-link TCBs).  Mirror of
`endpointQueuePopHead_tcb_ipcState_backward`. -/
theorem endpointQueuePopHead_tcb_pendingReceiveReply_backward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (_headTcb : TCB) (anyTid : SeLe4n.ThreadId) (tcb' : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, _headTcb, st'))
    (hTcb' : st'.objects[anyTid.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[anyTid.toObjId]? = some (.tcb tcb) ∧
      tcb.pendingReceiveReply = tcb'.pendingReceiveReply := by
  unfold endpointQueuePopHead SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep; revert hStep
      cases hHead : (if isReceiveQ then ep.receiveQ else ep.sendQ).head with
      | none => simp
      | some headTid =>
        simp only []
        cases hLookup : lookupTcb st headTid with
        | none => simp
        | some headTcb =>
          simp only []
          cases hStore : storeObject endpointId _ st with
          | error e => simp
          | ok pair =>
            simp only []
            cases hNext : headTcb.queueNext with
            | none =>
              simp only []
              cases hFinal : storeTcbQueueLinks pair.2 headTid none none none with
              | error e => simp
              | ok st3 =>
                simp only [Except.ok.injEq, Prod.mk.injEq]
                intro ⟨_, _, hEq⟩; subst hEq
                have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                obtain ⟨tcb1, hTcb1, hPrr1⟩ := storeTcbQueueLinks_tcb_pendingReceiveReply_backward _ _ headTid none none none hInv1 hFinal anyTid tcb' hTcb'
                by_cases hEqEp : anyTid.toObjId = endpointId
                · rw [hEqEp] at hTcb1; rw [storeObject_objects_eq' st endpointId _ pair hObjInv hStore] at hTcb1; cases hTcb1
                · rw [storeObject_objects_ne st pair.2 endpointId anyTid.toObjId _ hEqEp hObjInv hStore] at hTcb1
                  exact ⟨tcb1, hTcb1, hPrr1⟩
            | some nextTid =>
              simp only []
              cases hLookupNext : lookupTcb pair.2 nextTid with
              | none => simp
              | some nextTcb =>
                simp only []
                cases hLink : storeTcbQueueLinks pair.2 nextTid none (some QueuePPrev.endpointHead) nextTcb.queueNext with
                | error e => simp
                | ok st2 =>
                  simp only []
                  cases hFinal : storeTcbQueueLinks st2 headTid none none none with
                  | error e => simp
                  | ok st3 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, _, hEq⟩; subst hEq
                    have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                    have hInv2 := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid _ _ _ hInv1 hLink
                    obtain ⟨tcb2, hTcb2, hPrr2⟩ := storeTcbQueueLinks_tcb_pendingReceiveReply_backward _ _ headTid none none none hInv2 hFinal anyTid tcb' hTcb'
                    obtain ⟨tcb1, hTcb1, hPrr1⟩ := storeTcbQueueLinks_tcb_pendingReceiveReply_backward _ _ nextTid _ _ _ hInv1 hLink anyTid tcb2 hTcb2
                    by_cases hEqEp : anyTid.toObjId = endpointId
                    · rw [hEqEp] at hTcb1; rw [storeObject_objects_eq' st endpointId _ pair hObjInv hStore] at hTcb1; cases hTcb1
                    · rw [storeObject_objects_ne st pair.2 endpointId anyTid.toObjId _ hEqEp hObjInv hStore] at hTcb1
                      exact ⟨tcb1, hTcb1, hPrr1.trans hPrr2⟩

-- ============================================================================
-- WS-F1: Transport lemmas for endpointQueueEnqueue
-- ============================================================================

/-- WS-F1: endpointQueueEnqueue does not modify the scheduler. -/
theorem endpointQueueEnqueue_scheduler_eq
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : SystemState)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    st'.scheduler = st.scheduler := by
  unfold endpointQueueEnqueue SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hLookup : lookupTcb st tid with
      | none => simp [hLookup] at hStep
      | some tcb =>
        simp only [hLookup] at hStep
        split at hStep
        · simp at hStep
        · split at hStep
          · simp at hStep
          · revert hStep
            cases hTail : (if isReceiveQ then ep.receiveQ else ep.sendQ).tail with
            | none =>
              cases hStore : storeObject endpointId _ st with
              | error e => simp
              | ok pair =>
                simp only []
                intro hStep
                exact (storeTcbQueueLinks_scheduler_eq _ _ tid _ _ _ hStep).trans
                  (storeObject_scheduler_eq _ _ endpointId _ hStore)
            | some tailTid =>
              cases hLookupTail : lookupTcb st tailTid with
              | none => simp [hLookupTail]
              | some tailTcb =>
                simp only [hLookupTail]
                cases hStore : storeObject endpointId _ st with
                | error e => simp
                | ok pair =>
                  simp only []
                  cases hLink1 : storeTcbQueueLinks pair.2 tailTid tailTcb.queuePrev tailTcb.queuePPrev (some tid) with
                  | error e => simp
                  | ok st2 =>
                    simp only []
                    intro hStep
                    exact (storeTcbQueueLinks_scheduler_eq _ _ tid _ _ _ hStep).trans
                      ((storeTcbQueueLinks_scheduler_eq _ _ tailTid _ _ _ hLink1).trans
                        (storeObject_scheduler_eq _ _ endpointId _ hStore))


/-- `endpointQueueEnqueue` leaves the machine registers untouched. -/
theorem endpointQueueEnqueue_machine_eq
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : SystemState)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    st'.machine = st.machine := by
  unfold endpointQueueEnqueue SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hLookup : lookupTcb st tid with
      | none => simp [hLookup] at hStep
      | some tcb =>
        simp only [hLookup] at hStep
        split at hStep
        · simp at hStep
        · split at hStep
          · simp at hStep
          · revert hStep
            cases hTail : (if isReceiveQ then ep.receiveQ else ep.sendQ).tail with
            | none =>
              cases hStore : storeObject endpointId _ st with
              | error e => simp
              | ok pair =>
                simp only []
                intro hStep
                exact (storeTcbQueueLinks_machine_eq _ _ tid _ _ _ hStep).trans
                  (storeObject_machine_eq _ _ endpointId _ hStore)
            | some tailTid =>
              cases hLookupTail : lookupTcb st tailTid with
              | none => simp [hLookupTail]
              | some tailTcb =>
                simp only [hLookupTail]
                cases hStore : storeObject endpointId _ st with
                | error e => simp
                | ok pair =>
                  simp only []
                  cases hLink1 : storeTcbQueueLinks pair.2 tailTid tailTcb.queuePrev tailTcb.queuePPrev (some tid) with
                  | error e => simp
                  | ok st2 =>
                    simp only []
                    intro hStep
                    exact (storeTcbQueueLinks_machine_eq _ _ tid _ _ _ hStep).trans
                      ((storeTcbQueueLinks_machine_eq _ _ tailTid _ _ _ hLink1).trans
                        (storeObject_machine_eq _ _ endpointId _ hStore))

/-- WS-F1: endpointQueueEnqueue backward-preserves endpoints at oid ≠ endpointId. -/
theorem endpointQueueEnqueue_endpoint_backward_ne
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (enqueueTid : SeLe4n.ThreadId) (st st' : SystemState)
    (oid : SeLe4n.ObjId) (ep : Endpoint) (hNe : oid ≠ endpointId)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st')
    (hEp : st'.objects[oid]? = some (.endpoint ep)) :
    st.objects[oid]? = some (.endpoint ep) := by
  unfold endpointQueueEnqueue SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint epOrig =>
      simp only [hObj] at hStep
      cases hLookup : lookupTcb st enqueueTid with
      | none => simp [hLookup] at hStep
      | some tcb =>
        simp only [hLookup] at hStep
        split at hStep
        · simp at hStep
        · split at hStep
          · simp at hStep
          · revert hStep
            cases hTail : (if isReceiveQ then epOrig.receiveQ else epOrig.sendQ).tail with
            | none =>
              cases hStore : storeObject endpointId _ st with
              | error e => simp
              | ok pair =>
                simp only []
                intro hStep
                have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                have h1 := storeTcbQueueLinks_endpoint_backward _ _ enqueueTid _ _ _ oid ep hInv1 hStep hEp
                rwa [storeObject_objects_ne st pair.2 endpointId oid _ hNe hObjInv hStore] at h1
            | some tailTid =>
              cases hLookupTail : lookupTcb st tailTid with
              | none => simp [hLookupTail]
              | some tailTcb =>
                simp only [hLookupTail]
                cases hStore : storeObject endpointId _ st with
                | error e => simp
                | ok pair =>
                  simp only []
                  cases hLink1 : storeTcbQueueLinks pair.2 tailTid tailTcb.queuePrev tailTcb.queuePPrev (some enqueueTid) with
                  | error e => simp
                  | ok st2 =>
                    simp only []
                    intro hStep
                    have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                    have hInv2 := storeTcbQueueLinks_preserves_objects_invExt _ _ tailTid _ _ _ hInv1 hLink1
                    have h3 := storeTcbQueueLinks_endpoint_backward _ _ enqueueTid _ _ _ oid ep hInv2 hStep hEp
                    have h2 := storeTcbQueueLinks_endpoint_backward _ _ tailTid _ _ _ oid ep hInv1 hLink1 h3
                    rwa [storeObject_objects_ne st pair.2 endpointId oid _ hNe hObjInv hStore] at h2

/-- WS-L3/L3-C: endpointQueueEnqueue forward-preserves endpoints. -/
theorem endpointQueueEnqueue_endpoint_forward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (enqueueTid : SeLe4n.ThreadId) (st st' : SystemState)
    (oid : SeLe4n.ObjId) (ep : Endpoint)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st')
    (hEp : st.objects[oid]? = some (.endpoint ep)) :
    ∃ ep', st'.objects[oid]? = some (.endpoint ep') := by
  unfold endpointQueueEnqueue SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint epOrig =>
      simp only [hObj] at hStep; revert hStep
      cases hLookup : lookupTcb st enqueueTid with
      | none => simp
      | some tcb =>
        simp only []
        -- The function checks ipcState = .ready and queue fields; split on the if branches
        split
        · simp -- ipcState ≠ .ready → error
        · split
          · simp -- queue links present → error
          ·
            cases (if isReceiveQ then epOrig.receiveQ else epOrig.sendQ).tail with
            | none =>
              simp only []
              cases hStore : storeObject endpointId _ st with
              | error e => simp
              | ok pair =>
                simp only []; intro hLink
                have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                have hEpSt1 : ∃ ep1, pair.2.objects[oid]? = some (.endpoint ep1) := by
                  by_cases h : oid = endpointId
                  · subst h; exact ⟨_, storeObject_objects_eq' st oid _ pair hObjInv hStore⟩
                  · exact ⟨ep, by rw [storeObject_objects_ne st pair.2 endpointId oid _ h hObjInv hStore]; exact hEp⟩
                obtain ⟨ep1, hEp1⟩ := hEpSt1
                exact storeTcbQueueLinks_endpoint_forward _ _ enqueueTid none _ none oid ep1 hInv1 hLink hEp1
            | some tailTid =>
              simp only []
              cases hLookupT : lookupTcb st tailTid with
              | none => simp
              | some tailTcb =>
                simp only []
                cases hStore : storeObject endpointId _ st with
                | error e => simp
                | ok pair =>
                  simp only []
                  cases hLink1 : storeTcbQueueLinks pair.2 tailTid _ _ (some enqueueTid) with
                  | error e => simp
                  | ok st2 =>
                    simp only []; intro hLink2
                    have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                    have hEpSt1 : ∃ ep1, pair.2.objects[oid]? = some (.endpoint ep1) := by
                      by_cases h : oid = endpointId
                      · subst h; exact ⟨_, storeObject_objects_eq' st oid _ pair hObjInv hStore⟩
                      · exact ⟨ep, by rw [storeObject_objects_ne st pair.2 endpointId oid _ h hObjInv hStore]; exact hEp⟩
                    obtain ⟨ep1, hEp1⟩ := hEpSt1
                    have hInv2 := storeTcbQueueLinks_preserves_objects_invExt _ _ tailTid _ _ _ hInv1 hLink1
                    obtain ⟨ep2, hEp2⟩ := storeTcbQueueLinks_endpoint_forward _ _ tailTid _ _ _ oid ep1 hInv1 hLink1 hEp1
                    exact storeTcbQueueLinks_endpoint_forward _ _ enqueueTid _ _ none oid ep2 hInv2 hLink2 hEp2

/-- WS-F1: endpointQueueEnqueue backward-preserves notifications. -/
theorem endpointQueueEnqueue_notification_backward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (enqueueTid : SeLe4n.ThreadId) (st st' : SystemState)
    (oid : SeLe4n.ObjId) (ntfn : Notification)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st')
    (hNtfn : st'.objects[oid]? = some (.notification ntfn)) :
    st.objects[oid]? = some (.notification ntfn) := by
  unfold endpointQueueEnqueue SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hLookup : lookupTcb st enqueueTid with
      | none => simp [hLookup] at hStep
      | some tcb =>
        simp only [hLookup] at hStep
        split at hStep
        · simp at hStep
        · split at hStep
          · simp at hStep
          · revert hStep
            cases hTail : (if isReceiveQ then ep.receiveQ else ep.sendQ).tail with
            | none =>
              cases hStore : storeObject endpointId _ st with
              | error e => simp
              | ok pair =>
                simp only []
                intro hStep
                have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                have h1 := storeTcbQueueLinks_notification_backward _ _ enqueueTid _ _ _ oid ntfn hInv1 hStep hNtfn
                by_cases hEqId : oid = endpointId
                · subst hEqId; rw [storeObject_objects_eq' st oid _ pair hObjInv hStore] at h1; cases h1
                · rwa [storeObject_objects_ne st pair.2 endpointId oid _ hEqId hObjInv hStore] at h1
            | some tailTid =>
              cases hLookupTail : lookupTcb st tailTid with
              | none => simp [hLookupTail]
              | some tailTcb =>
                simp only [hLookupTail]
                cases hStore : storeObject endpointId _ st with
                | error e => simp
                | ok pair =>
                  simp only []
                  cases hLink1 : storeTcbQueueLinks pair.2 tailTid tailTcb.queuePrev tailTcb.queuePPrev (some enqueueTid) with
                  | error e => simp
                  | ok st2 =>
                    simp only []
                    intro hStep
                    have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                    have hInv2 := storeTcbQueueLinks_preserves_objects_invExt _ _ tailTid _ _ _ hInv1 hLink1
                    have h3 := storeTcbQueueLinks_notification_backward _ _ enqueueTid _ _ _ oid ntfn hInv2 hStep hNtfn
                    have h2 := storeTcbQueueLinks_notification_backward _ _ tailTid _ _ _ oid ntfn hInv1 hLink1 h3
                    by_cases hEqId : oid = endpointId
                    · subst hEqId; rw [storeObject_objects_eq' st oid _ pair hObjInv hStore] at h2; cases h2
                    · rwa [storeObject_objects_ne st pair.2 endpointId oid _ hEqId hObjInv hStore] at h2

/-- WS-F1: endpointQueueEnqueue forward-preserves TCB existence. -/
theorem endpointQueueEnqueue_tcb_forward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (enqueueTid : SeLe4n.ThreadId) (st st' : SystemState)
    (oid : SeLe4n.ObjId) (tcb : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st')
    (hTcb : st.objects[oid]? = some (.tcb tcb)) :
    ∃ tcb', st'.objects[oid]? = some (.tcb tcb') := by
  unfold endpointQueueEnqueue SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      have hNe : oid ≠ endpointId := by intro h; subst h; rw [hTcb] at hObj; cases hObj
      cases hLookup : lookupTcb st enqueueTid with
      | none => simp [hLookup] at hStep
      | some tcbE =>
        simp only [hLookup] at hStep
        split at hStep
        · simp at hStep
        · split at hStep
          · simp at hStep
          · revert hStep
            cases hTail : (if isReceiveQ then ep.receiveQ else ep.sendQ).tail with
            | none =>
              cases hStore : storeObject endpointId _ st with
              | error e => simp
              | ok pair =>
                simp only []; intro hStep
                have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                have hTcb1 : pair.2.objects[oid]? = some (.tcb tcb) := by
                  rw [storeObject_objects_ne st pair.2 endpointId oid _ hNe hObjInv hStore]; exact hTcb
                exact storeTcbQueueLinks_tcb_forward pair.2 st' enqueueTid _ _ _ oid tcb hInv1 hStep hTcb1
            | some tailTid =>
              cases hLookupTail : lookupTcb st tailTid with
              | none => simp [hLookupTail]
              | some tailTcb =>
                simp only [hLookupTail]
                cases hStore : storeObject endpointId _ st with
                | error e => simp
                | ok pair =>
                  simp only []
                  have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                  have hTcb1 : pair.2.objects[oid]? = some (.tcb tcb) := by
                    rw [storeObject_objects_ne st pair.2 endpointId oid _ hNe hObjInv hStore]; exact hTcb
                  cases hLink1 : storeTcbQueueLinks pair.2 tailTid tailTcb.queuePrev tailTcb.queuePPrev (some enqueueTid) with
                  | error e => simp
                  | ok st2 =>
                    simp only []; intro hStep
                    have hInv2 := storeTcbQueueLinks_preserves_objects_invExt _ _ tailTid _ _ _ hInv1 hLink1
                    obtain ⟨tcb2, hTcb2⟩ := storeTcbQueueLinks_tcb_forward pair.2 st2 tailTid _ _ _ oid tcb hInv1 hLink1 hTcb1
                    exact storeTcbQueueLinks_tcb_forward st2 st' enqueueTid _ _ _ oid tcb2 hInv2 hStep hTcb2

/-- WS-F1: endpointQueueEnqueue backward-preserves TCB ipcStates. -/
theorem endpointQueueEnqueue_tcb_ipcState_backward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (enqueueTid : SeLe4n.ThreadId) (st st' : SystemState)
    (anyTid : SeLe4n.ThreadId) (tcb' : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st')
    (hTcb' : st'.objects[anyTid.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[anyTid.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState := by
  unfold endpointQueueEnqueue SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hLookup : lookupTcb st enqueueTid with
      | none => simp [hLookup] at hStep
      | some tcbE =>
        simp only [hLookup] at hStep
        split at hStep
        · simp at hStep
        · split at hStep
          · simp at hStep
          · revert hStep
            cases hTail : (if isReceiveQ then ep.receiveQ else ep.sendQ).tail with
            | none =>
              cases hStore : storeObject endpointId _ st with
              | error e => simp
              | ok pair =>
                simp only []; intro hStep
                have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                obtain ⟨tcb1, hTcb1, hIpc1⟩ := storeTcbQueueLinks_tcb_ipcState_backward _ _ enqueueTid _ _ _ hInv1 hStep anyTid tcb' hTcb'
                by_cases hEqEp : anyTid.toObjId = endpointId
                · rw [hEqEp] at hTcb1; rw [storeObject_objects_eq' st endpointId _ pair hObjInv hStore] at hTcb1; cases hTcb1
                · rw [storeObject_objects_ne st pair.2 endpointId anyTid.toObjId _ hEqEp hObjInv hStore] at hTcb1
                  exact ⟨tcb1, hTcb1, hIpc1⟩
            | some tailTid =>
              cases hLookupTail : lookupTcb st tailTid with
              | none => simp [hLookupTail]
              | some tailTcb =>
                simp only [hLookupTail]
                cases hStore : storeObject endpointId _ st with
                | error e => simp
                | ok pair =>
                  simp only []
                  cases hLink1 : storeTcbQueueLinks pair.2 tailTid tailTcb.queuePrev tailTcb.queuePPrev (some enqueueTid) with
                  | error e => simp
                  | ok st2 =>
                    simp only []; intro hStep
                    have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                    have hInv2 := storeTcbQueueLinks_preserves_objects_invExt _ _ tailTid _ _ _ hInv1 hLink1
                    obtain ⟨tcb3, hTcb3, hIpc3⟩ := storeTcbQueueLinks_tcb_ipcState_backward _ _ enqueueTid _ _ _ hInv2 hStep anyTid tcb' hTcb'
                    obtain ⟨tcb2, hTcb2, hIpc2⟩ := storeTcbQueueLinks_tcb_ipcState_backward _ _ tailTid _ _ _ hInv1 hLink1 anyTid tcb3 hTcb3
                    by_cases hEqEp : anyTid.toObjId = endpointId
                    · rw [hEqEp] at hTcb2; rw [storeObject_objects_eq' st endpointId _ pair hObjInv hStore] at hTcb2; cases hTcb2
                    · rw [storeObject_objects_ne st pair.2 endpointId anyTid.toObjId _ hEqEp hObjInv hStore] at hTcb2
                      exact ⟨tcb2, hTcb2, hIpc2.trans hIpc3⟩

/-- `endpointQueueEnqueue` preserves `pendingMessage` for all TCBs. For any TCB in
the post-state, a TCB with the same `pendingMessage` exists in the pre-state. -/
theorem endpointQueueEnqueue_tcb_pendingMessage_backward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (enqueueTid : SeLe4n.ThreadId) (st st' : SystemState)
    (anyTid : SeLe4n.ThreadId) (tcb' : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st')
    (hTcb' : st'.objects[anyTid.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[anyTid.toObjId]? = some (.tcb tcb) ∧ tcb.pendingMessage = tcb'.pendingMessage := by
  unfold endpointQueueEnqueue SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hLookup : lookupTcb st enqueueTid with
      | none => simp [hLookup] at hStep
      | some tcbE =>
        simp only [hLookup] at hStep
        split at hStep
        · simp at hStep
        · split at hStep
          · simp at hStep
          · revert hStep
            cases hTail : (if isReceiveQ then ep.receiveQ else ep.sendQ).tail with
            | none =>
              cases hStore : storeObject endpointId _ st with
              | error e => simp
              | ok pair =>
                simp only []; intro hStep
                have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                obtain ⟨tcb1, hTcb1, hMsg1⟩ := storeTcbQueueLinks_tcb_pendingMessage_backward _ _ enqueueTid _ _ _ hInv1 hStep anyTid tcb' hTcb'
                by_cases hEqEp : anyTid.toObjId = endpointId
                · rw [hEqEp] at hTcb1; rw [storeObject_objects_eq' st endpointId _ pair hObjInv hStore] at hTcb1; cases hTcb1
                · rw [storeObject_objects_ne st pair.2 endpointId anyTid.toObjId _ hEqEp hObjInv hStore] at hTcb1
                  exact ⟨tcb1, hTcb1, hMsg1⟩
            | some tailTid =>
              cases hLookupTail : lookupTcb st tailTid with
              | none => simp [hLookupTail]
              | some tailTcb =>
                simp only [hLookupTail]
                cases hStore : storeObject endpointId _ st with
                | error e => simp
                | ok pair =>
                  simp only []
                  cases hLink1 : storeTcbQueueLinks pair.2 tailTid tailTcb.queuePrev tailTcb.queuePPrev (some enqueueTid) with
                  | error e => simp
                  | ok st2 =>
                    simp only []; intro hStep
                    have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                    have hInv2 := storeTcbQueueLinks_preserves_objects_invExt _ _ tailTid _ _ _ hInv1 hLink1
                    obtain ⟨tcb3, hTcb3, hMsg3⟩ := storeTcbQueueLinks_tcb_pendingMessage_backward _ _ enqueueTid _ _ _ hInv2 hStep anyTid tcb' hTcb'
                    obtain ⟨tcb2, hTcb2, hMsg2⟩ := storeTcbQueueLinks_tcb_pendingMessage_backward _ _ tailTid _ _ _ hInv1 hLink1 anyTid tcb3 hTcb3
                    by_cases hEqEp : anyTid.toObjId = endpointId
                    · rw [hEqEp] at hTcb2; rw [storeObject_objects_eq' st endpointId _ pair hObjInv hStore] at hTcb2; cases hTcb2
                    · rw [storeObject_objects_ne st pair.2 endpointId anyTid.toObjId _ hEqEp hObjInv hStore] at hTcb2
                      exact ⟨tcb2, hTcb2, hMsg2.trans hMsg3⟩

/-- IPC de-threading D3: `endpointQueueEnqueue` preserves `pendingReceiveReply`
for all TCBs.  For any TCB in the post-state, a TCB with the same
`pendingReceiveReply` exists in the pre-state.  Mirror of
`endpointQueueEnqueue_tcb_pendingMessage_backward`; the enqueue only writes the
endpoint object and queue-link fields, never the stash.  Transports the
`pendingReceiveReplyWellFormed` freshness fact past the no-sender-branch enqueue. -/
theorem endpointQueueEnqueue_tcb_pendingReceiveReply_backward
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (enqueueTid : SeLe4n.ThreadId) (st st' : SystemState)
    (anyTid : SeLe4n.ThreadId) (tcb' : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st')
    (hTcb' : st'.objects[anyTid.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[anyTid.toObjId]? = some (.tcb tcb) ∧
      tcb.pendingReceiveReply = tcb'.pendingReceiveReply := by
  unfold endpointQueueEnqueue SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hLookup : lookupTcb st enqueueTid with
      | none => simp [hLookup] at hStep
      | some tcbE =>
        simp only [hLookup] at hStep
        split at hStep
        · simp at hStep
        · split at hStep
          · simp at hStep
          · revert hStep
            cases hTail : (if isReceiveQ then ep.receiveQ else ep.sendQ).tail with
            | none =>
              cases hStore : storeObject endpointId _ st with
              | error e => simp
              | ok pair =>
                simp only []; intro hStep
                have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                obtain ⟨tcb1, hTcb1, hMsg1⟩ := storeTcbQueueLinks_tcb_pendingReceiveReply_backward _ _ enqueueTid _ _ _ hInv1 hStep anyTid tcb' hTcb'
                by_cases hEqEp : anyTid.toObjId = endpointId
                · rw [hEqEp] at hTcb1; rw [storeObject_objects_eq' st endpointId _ pair hObjInv hStore] at hTcb1; cases hTcb1
                · rw [storeObject_objects_ne st pair.2 endpointId anyTid.toObjId _ hEqEp hObjInv hStore] at hTcb1
                  exact ⟨tcb1, hTcb1, hMsg1⟩
            | some tailTid =>
              cases hLookupTail : lookupTcb st tailTid with
              | none => simp [hLookupTail]
              | some tailTcb =>
                simp only [hLookupTail]
                cases hStore : storeObject endpointId _ st with
                | error e => simp
                | ok pair =>
                  simp only []
                  cases hLink1 : storeTcbQueueLinks pair.2 tailTid tailTcb.queuePrev tailTcb.queuePPrev (some enqueueTid) with
                  | error e => simp
                  | ok st2 =>
                    simp only []; intro hStep
                    have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                    have hInv2 := storeTcbQueueLinks_preserves_objects_invExt _ _ tailTid _ _ _ hInv1 hLink1
                    obtain ⟨tcb3, hTcb3, hMsg3⟩ := storeTcbQueueLinks_tcb_pendingReceiveReply_backward _ _ enqueueTid _ _ _ hInv2 hStep anyTid tcb' hTcb'
                    obtain ⟨tcb2, hTcb2, hMsg2⟩ := storeTcbQueueLinks_tcb_pendingReceiveReply_backward _ _ tailTid _ _ _ hInv1 hLink1 anyTid tcb3 hTcb3
                    by_cases hEqEp : anyTid.toObjId = endpointId
                    · rw [hEqEp] at hTcb2; rw [storeObject_objects_eq' st endpointId _ pair hObjInv hStore] at hTcb2; cases hTcb2
                    · rw [storeObject_objects_ne st pair.2 endpointId anyTid.toObjId _ hEqEp hObjInv hStore] at hTcb2
                      exact ⟨tcb2, hTcb2, hMsg2.trans hMsg3⟩

/-- IPC de-threading D3: `endpointQueueEnqueue` exact-preserves a present `.reply`
object (it writes only the endpoint object + queue-link TCBs).  Forward direction;
the no-sender-branch reply-freshness transport reads this. -/
theorem endpointQueueEnqueue_preserves_reply
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (enqueueTid : SeLe4n.ThreadId) (st st' : SystemState)
    (oid : SeLe4n.ObjId) (r : SeLe4n.Kernel.Reply)
    (hReply : st.objects[oid]? = some (.reply r))
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st') :
    st'.objects[oid]? = some (.reply r) := by
  unfold endpointQueueEnqueue SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint epOrig =>
      simp only [hObj] at hStep; revert hStep
      have hNe : oid ≠ endpointId := by intro h; subst h; rw [hReply] at hObj; cases hObj
      cases hLookup : lookupTcb st enqueueTid with
      | none => simp
      | some tcb =>
        simp only []
        split
        · simp
        · split
          · simp
          ·
            cases (if isReceiveQ then epOrig.receiveQ else epOrig.sendQ).tail with
            | none =>
              simp only []
              cases hStore : storeObject endpointId _ st with
              | error e => simp
              | ok pair =>
                simp only []; intro hLink
                have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                have hReply1 : pair.2.objects[oid]? = some (.reply r) := by
                  rw [storeObject_objects_ne st pair.2 endpointId oid _ hNe hObjInv hStore]; exact hReply
                exact storeTcbQueueLinks_reply_forward _ _ enqueueTid none _ none oid r hInv1 hLink hReply1
            | some tailTid =>
              simp only []
              cases hLookupT : lookupTcb st tailTid with
              | none => simp
              | some tailTcb =>
                simp only []
                cases hStore : storeObject endpointId _ st with
                | error e => simp
                | ok pair =>
                  simp only []
                  cases hLink1 : storeTcbQueueLinks pair.2 tailTid _ _ (some enqueueTid) with
                  | error e => simp
                  | ok st2 =>
                    simp only []; intro hLink2
                    have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                    have hReply1 : pair.2.objects[oid]? = some (.reply r) := by
                      rw [storeObject_objects_ne st pair.2 endpointId oid _ hNe hObjInv hStore]; exact hReply
                    have hInv2 := storeTcbQueueLinks_preserves_objects_invExt _ _ tailTid _ _ _ hInv1 hLink1
                    have hReply2 := storeTcbQueueLinks_reply_forward _ _ tailTid _ _ _ oid r hInv1 hLink1 hReply1
                    exact storeTcbQueueLinks_reply_forward _ _ enqueueTid _ _ none oid r hInv2 hLink2 hReply2

/-- Remove an arbitrary waiter from an intrusive endpoint queue in O(1) (`v0.12.1`).

Uses per-node `queuePPrev` metadata (pointer-to-previous-link) so unlinking
requires no queue traversal. -/
def endpointQueueRemoveDual
    (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) : Kernel Unit :=
  fun st =>
    match st.getObject? endpointId with
    | some (.endpoint ep) =>
        let q := if isReceiveQ then ep.receiveQ else ep.sendQ
        match lookupTcb st tid with
        | none => .error .objectNotFound
        | some tcb =>
            match tcb.queuePPrev with
            | none => .error .endpointQueueEmpty
            | some pprev =>
                -- WS-RR RR8.3: the check is `dualQueueRemovalGuard`, a named
                -- definition, so `dualQueueRemovalGuardHolds` discharges *this*
                -- condition rather than a second spelling of it.  It was an
                -- anonymous `let` here, which is why no caller could state that
                -- it had established the precondition.
                --
                -- `v0.35.59`: and the *whole* store-free precondition is one
                -- definition, `dualQueueRemovalEnabled`, because naming only the
                -- half an invariant discharges is what let the frozen mirror
                -- carry a **subset** of the refusal set while reading a shared
                -- name.  The populated-boundaries check was a second, unnamed
                -- `if` here; a state with an empty queue and `pprev = .tcbNext p`
                -- passes the guard and is refused only by it.
                if !dualQueueRemovalEnabled q tid tcb pprev then
                  .error .illegalState
                else
                    let applyPrev : Except KernelError SystemState :=
                      match pprev with
                      | .endpointHead =>
                          let q' : IntrusiveQueue := { head := tcb.queueNext, tail := q.tail }
                          let ep' : Endpoint := if isReceiveQ then (ep.withReceiveQ q') else (ep.withSendQ q')
                          match storeObject endpointId (.endpoint ep') st with
                          | .error e => .error e
                          | .ok ((), st1) => .ok st1
                      | .tcbNext prevTid =>
                          match lookupTcb st prevTid with
                          | none => .error .objectNotFound
                          | some prevTcb =>
                              -- `v0.35.59`: the check is
                              -- `queuePredecessorNamesSuccessor`, which the frozen
                              -- mirror reads too.  It needs a store lookup, so it
                              -- cannot fold into `dualQueueRemovalEnabled` -- each
                              -- side resolves its own `prevTcb` and both ask the
                              -- same question of it.
                              if !queuePredecessorNamesSuccessor prevTcb tid then
                                .error .illegalState
                              else
                                match storeTcbQueueLinks st prevTid prevTcb.queuePrev prevTcb.queuePPrev tcb.queueNext with
                                | .error e => .error e
                                | .ok st1 => .ok st1
                    match applyPrev with
                  | .error e => .error e
                  | .ok st1 =>
                      let st2Result : Except KernelError SystemState :=
                        match tcb.queueNext with
                        | none => .ok st1
                        | some nextTid =>
                            match lookupTcb st1 nextTid with
                            | none => .error .objectNotFound
                            | some nextTcb => storeTcbQueueLinks st1 nextTid (tcb.queuePrev) (some pprev) nextTcb.queueNext
                      match st2Result with
                      | .error e => .error e
                      | .ok st2 =>
                          -- WS-RR RR8.4: `queueRemoveBoundary`, the one definition
                          -- of what a removal writes to the queue's boundaries,
                          -- shared with `endpointQueueRemove`.  This arm used to
                          -- *infer* the new tail from `pprev` — `none` at the head,
                          -- the predecessor otherwise, and `q.tail` untouched
                          -- whenever the thread had a successor — which asks
                          -- `queueNext = none`, a **proxy** for tail-ness, where
                          -- `q.tail = some tid` is the fact.  On a state the bundle
                          -- admits and connectivity refutes (a queued thread with
                          -- no successor that is not the tail) the two part, and
                          -- the inference cleared the tail and stranded the
                          -- queue's real one.  The guard's `queueTailPairAgrees`
                          -- factor refuses that state outright, which is what
                          -- retires OD1.3's stated connectivity hypothesis.
                          let q' : IntrusiveQueue := queueRemoveBoundary q tid tcb
                          let ep' : Endpoint := if isReceiveQ then (ep.withReceiveQ q') else (ep.withSendQ q')
                          match storeObject endpointId (.endpoint ep') st2 with
                          | .error e => .error e
                          | .ok ((), st3) =>
                              match storeTcbQueueLinks st3 tid none none none with
                              | .error e => .error e
                              | .ok st4 => .ok ((), st4)
    | some _ => .error (.invalidCapability 0)
    | none => .error .objectNotFound

/-- WS-F1: endpointQueueRemoveDual does not modify the scheduler.
The function only calls storeObject and storeTcbQueueLinks, both of which
preserve the scheduler. -/
theorem endpointQueueRemoveDual_scheduler_eq
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st')) :
    st'.scheduler = st.scheduler := by
  unfold endpointQueueRemoveDual dualQueueRemovalEnabled dualQueueRemovalGuard SystemState.getObject? at hStep; revert hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp
    | endpoint ep =>
      simp only []
      cases hLookup : lookupTcb st tid with
      | none => simp
      | some tcb =>
        simp only []
        cases hPPrev : tcb.queuePPrev with
        | none => simp
        | some pprev =>
          simp only []
          generalize (if isReceiveQ then ep.receiveQ else ep.sendQ) = q
          -- `v0.35.59`: `cases pprev` precedes the `split`.  With the two
          -- preconditions collapsed into `dualQueueRemovalEnabled`, unfolding the
          -- guard exposes the guard's own `match pprev` *inside* the `if`
          -- condition, and `split` takes that before the `if` -- so the
          -- constructor split has to come first.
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
                  simp only []; cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                  | error e => simp
                  | ok st4 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, hEq⟩; subst hEq
                    exact (storeTcbQueueLinks_scheduler_eq _ _ tid _ _ _ hFinal).trans
                      ((storeObject_scheduler_eq _ _ endpointId _ hStore2).trans
                        (storeObject_scheduler_eq _ _ endpointId _ hStore1))
                | some nextTid =>
                  simp only []
                  cases hLookupN : lookupTcb pair1.2 nextTid with
                  | none => simp
                  | some nextTcb =>
                  simp only []; cases hLink : storeTcbQueueLinks pair1.2 nextTid _ _ nextTcb.queueNext with
                  | error e => simp
                  | ok st2 =>
                  simp only []; cases hStore2 : storeObject endpointId _ st2 with
                  | error e => simp
                  | ok pair2 =>
                  simp only []; cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                  | error e => simp
                  | ok st4 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, hEq⟩; subst hEq
                    exact (storeTcbQueueLinks_scheduler_eq _ _ tid _ _ _ hFinal).trans
                      ((storeObject_scheduler_eq _ _ endpointId _ hStore2).trans
                        ((storeTcbQueueLinks_scheduler_eq _ _ nextTid _ _ _ hLink).trans
                          (storeObject_scheduler_eq _ _ endpointId _ hStore1)))
            | tcbNext prevTid =>
              dsimp only
              split
              · simp
              · cases hLookupP : lookupTcb st prevTid with
                | none => simp
                | some prevTcb =>
                dsimp only [hLookupP]; split
                · simp
                · -- split introduced heq✝ : (if ... then .error else match storeTcbQueueLinks ... with ...) = .ok st''✝
                  -- and the goal uses st''✝. Resolve heq✝ to extract the actual state.
                  rename_i _ _ stAp heqAp
                  split at heqAp
                  · simp at heqAp
                  · cases hLink0 : storeTcbQueueLinks st prevTid prevTcb.queuePrev prevTcb.queuePPrev tcb.queueNext with
                    | error e => simp [hLink0] at heqAp
                    | ok stPrev =>
                    simp [hLink0] at heqAp; subst heqAp
                    -- Now stAp = stPrev, goal uses stPrev
                    cases hNext : tcb.queueNext with
                    | none =>
                      dsimp only [hNext]
                      cases hStore2 : storeObject endpointId _ stPrev with
                      | error e => simp
                      | ok pair2 =>
                      dsimp only [hStore2]; cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                      | error e => simp
                      | ok st4 =>
                        simp only [Except.ok.injEq, Prod.mk.injEq]
                        intro ⟨_, hEq⟩; subst hEq
                        exact (storeTcbQueueLinks_scheduler_eq _ _ tid _ _ _ hFinal).trans
                          ((storeObject_scheduler_eq _ _ endpointId _ hStore2).trans
                            (storeTcbQueueLinks_scheduler_eq _ _ prevTid _ _ _ hLink0))
                    | some nextTid =>
                      dsimp only [hNext]
                      cases hLookupN : lookupTcb stPrev nextTid with
                      | none => simp
                      | some nextTcb =>
                      dsimp only [hLookupN]; cases hLink1 : storeTcbQueueLinks stPrev nextTid _ _ nextTcb.queueNext with
                      | error e => simp
                      | ok st2 =>
                      dsimp only [hLink1]; cases hStore2 : storeObject endpointId _ st2 with
                      | error e => simp
                      | ok pair2 =>
                      dsimp only [hStore2]; cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                      | error e => simp
                      | ok st4 =>
                        simp only [Except.ok.injEq, Prod.mk.injEq]
                        intro ⟨_, hEq⟩; subst hEq
                        exact (storeTcbQueueLinks_scheduler_eq _ _ tid _ _ _ hFinal).trans
                          ((storeObject_scheduler_eq _ _ endpointId _ hStore2).trans
                            ((storeTcbQueueLinks_scheduler_eq _ _ nextTid _ _ _ hLink1).trans
                              (storeTcbQueueLinks_scheduler_eq _ _ prevTid _ _ _ hLink0)))
/-- WS-SM SM9.C.1: **`endpointQueueRemoveDual` frames every field its two
building blocks frame.**

The generic form of `endpointQueueRemoveDual_machine_eq` below, which is now its
instance: the transition composes only `storeObject` and `storeTcbQueueLinks`,
so any observation both of those preserve survives the whole branch walk.  Added
because SM9.C needs the same walk for the declassification audit trail, and one
copy of a hundred-line case analysis is the right number.  -/
theorem endpointQueueRemoveDual_frame {α : Type} (f : SystemState → α)
    (hStoreF : ∀ (s s' : SystemState) (oid : SeLe4n.ObjId) (obj : KernelObject),
      storeObject oid obj s = .ok ((), s') → f s' = f s)
    (hLinksF : ∀ (s s' : SystemState) (t : SeLe4n.ThreadId)
      (qp : Option SeLe4n.ThreadId) (qpp : Option QueuePPrev) (qn : Option SeLe4n.ThreadId),
      storeTcbQueueLinks s t qp qpp qn = .ok s' → f s' = f s)
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st')) :
    f st' = f st := by
  unfold endpointQueueRemoveDual dualQueueRemovalEnabled dualQueueRemovalGuard SystemState.getObject? at hStep; revert hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp
    | endpoint ep =>
      simp only []
      cases hLookup : lookupTcb st tid with
      | none => simp
      | some tcb =>
        simp only []
        cases hPPrev : tcb.queuePPrev with
        | none => simp
        | some pprev =>
          simp only []
          generalize (if isReceiveQ then ep.receiveQ else ep.sendQ) = q
          -- `v0.35.59`: `cases pprev` precedes the `split`.  With the two
          -- preconditions collapsed into `dualQueueRemovalEnabled`, unfolding the
          -- guard exposes the guard's own `match pprev` *inside* the `if`
          -- condition, and `split` takes that before the `if` -- so the
          -- constructor split has to come first.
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
                  simp only []; cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                  | error e => simp
                  | ok st4 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, hEq⟩; subst hEq
                    exact (hLinksF _ _ _ _ _ _ hFinal).trans
                      ((hStoreF _ _ _ _ hStore2).trans
                        (hStoreF _ _ _ _ hStore1))
                | some nextTid =>
                  simp only []
                  cases hLookupN : lookupTcb pair1.2 nextTid with
                  | none => simp
                  | some nextTcb =>
                  simp only []; cases hLink : storeTcbQueueLinks pair1.2 nextTid _ _ nextTcb.queueNext with
                  | error e => simp
                  | ok st2 =>
                  simp only []; cases hStore2 : storeObject endpointId _ st2 with
                  | error e => simp
                  | ok pair2 =>
                  simp only []; cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                  | error e => simp
                  | ok st4 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, hEq⟩; subst hEq
                    exact (hLinksF _ _ _ _ _ _ hFinal).trans
                      ((hStoreF _ _ _ _ hStore2).trans
                        ((hLinksF _ _ _ _ _ _ hLink).trans
                          (hStoreF _ _ _ _ hStore1)))
            | tcbNext prevTid =>
              dsimp only
              split
              · simp
              · cases hLookupP : lookupTcb st prevTid with
                | none => simp
                | some prevTcb =>
                dsimp only [hLookupP]; split
                · simp
                · -- split introduced heq✝ : (if ... then .error else match storeTcbQueueLinks ... with ...) = .ok st''✝
                  -- and the goal uses st''✝. Resolve heq✝ to extract the actual state.
                  rename_i _ _ stAp heqAp
                  split at heqAp
                  · simp at heqAp
                  · cases hLink0 : storeTcbQueueLinks st prevTid prevTcb.queuePrev prevTcb.queuePPrev tcb.queueNext with
                    | error e => simp [hLink0] at heqAp
                    | ok stPrev =>
                    simp [hLink0] at heqAp; subst heqAp
                    -- Now stAp = stPrev, goal uses stPrev
                    cases hNext : tcb.queueNext with
                    | none =>
                      dsimp only [hNext]
                      cases hStore2 : storeObject endpointId _ stPrev with
                      | error e => simp
                      | ok pair2 =>
                      dsimp only [hStore2]; cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                      | error e => simp
                      | ok st4 =>
                        simp only [Except.ok.injEq, Prod.mk.injEq]
                        intro ⟨_, hEq⟩; subst hEq
                        exact (hLinksF _ _ _ _ _ _ hFinal).trans
                          ((hStoreF _ _ _ _ hStore2).trans
                            (hLinksF _ _ _ _ _ _ hLink0))
                    | some nextTid =>
                      dsimp only [hNext]
                      cases hLookupN : lookupTcb stPrev nextTid with
                      | none => simp
                      | some nextTcb =>
                      dsimp only [hLookupN]; cases hLink1 : storeTcbQueueLinks stPrev nextTid _ _ nextTcb.queueNext with
                      | error e => simp
                      | ok st2 =>
                      dsimp only [hLink1]; cases hStore2 : storeObject endpointId _ st2 with
                      | error e => simp
                      | ok pair2 =>
                      dsimp only [hStore2]; cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                      | error e => simp
                      | ok st4 =>
                        simp only [Except.ok.injEq, Prod.mk.injEq]
                        intro ⟨_, hEq⟩; subst hEq
                        exact (hLinksF _ _ _ _ _ _ hFinal).trans
                          ((hStoreF _ _ _ _ hStore2).trans
                            ((hLinksF _ _ _ _ _ _ hLink1).trans
                              (hLinksF _ _ _ _ _ _ hLink0)))


/-- WS-SM SM8.B.2: `endpointQueueRemoveDual` does not modify the machine either,
so no core's banked `RegisterFile` moves.  The `endpointQueueRemoveDual_frame`
instance at `SystemState.machine` — the branch walk it used to spell out lives
in that generic lemma since WS-SM SM9.C.1. -/
theorem endpointQueueRemoveDual_machine_eq
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st')) :
    st'.machine = st.machine :=
  endpointQueueRemoveDual_frame (fun s => s.machine)
    (fun s s' oid obj h => storeObject_machine_eq s s' oid obj h)
    (fun s s' t qp qpp qn h => storeTcbQueueLinks_machine_eq s s' t qp qpp qn h)
    st st' endpointId isReceiveQ tid hStep


/-- WS-F1: Forward TCB transport for endpointQueueRemoveDual.
If a TCB exists at `oid` before the operation, a TCB still exists at `oid` after.
Queue link fields may change but the object remains a TCB. -/
theorem endpointQueueRemoveDual_tcb_forward
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isSendQ : Bool) (tid : SeLe4n.ThreadId) (oid : SeLe4n.ObjId) (tcb : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueRemoveDual endpointId isSendQ tid st = .ok ((), st'))
    (hTcb : st.objects[oid]? = some (.tcb tcb)) :
    ∃ tcb', st'.objects[oid]? = some (.tcb tcb') := by
  unfold endpointQueueRemoveDual dualQueueRemovalEnabled dualQueueRemovalGuard SystemState.getObject? at hStep; revert hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp
    | endpoint ep =>
      simp only []
      have hNe : oid ≠ endpointId := by intro h; subst h; rw [hTcb] at hObj; cases hObj
      cases hLookup : lookupTcb st tid with
      | none => simp
      | some tcbTid =>
        simp only []
        cases hPPrev : tcbTid.queuePPrev with
        | none => simp
        | some pprev =>
          simp only []
          generalize (if isSendQ then ep.receiveQ else ep.sendQ) = q
          -- `v0.35.59`: `cases pprev` precedes the `split`.  With the two
          -- preconditions collapsed into `dualQueueRemovalEnabled`, unfolding the
          -- guard exposes the guard's own `match pprev` *inside* the `if`
          -- condition, and `split` takes that before the `if` -- so the
          -- constructor split has to come first.
          cases pprev with
            | endpointHead =>
              simp only []
              split
              · simp
              · cases hStore1 : storeObject endpointId _ st with
                | error e => simp
                | ok pair1 =>
                simp only []
                have hInvS1 := storeObject_preserves_objects_invExt' st endpointId _ pair1 hObjInv hStore1
                have hTcb1 : pair1.2.objects[oid]? = some (.tcb tcb) := by
                  rw [storeObject_objects_ne st pair1.2 endpointId oid _ hNe hObjInv hStore1]; exact hTcb
                cases hNext : tcbTid.queueNext with
                | none =>
                  simp only []
                  cases hStore2 : storeObject endpointId _ pair1.2 with
                  | error e => simp
                  | ok pair2 =>
                  simp only []
                  have hInvS2 := storeObject_preserves_objects_invExt' pair1.2 endpointId _ pair2 hInvS1 hStore2
                  have hTcb2 : pair2.2.objects[oid]? = some (.tcb tcb) := by
                    rw [storeObject_objects_ne pair1.2 pair2.2 endpointId oid _ hNe hInvS1 hStore2]; exact hTcb1
                  cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                  | error e => simp
                  | ok st4 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, hEq⟩; subst hEq
                    exact storeTcbQueueLinks_tcb_forward pair2.2 st4 tid none none none oid tcb hInvS2 hFinal hTcb2
                | some nextTid =>
                  simp only []
                  cases hLookupN : lookupTcb pair1.2 nextTid with
                  | none => simp
                  | some nextTcb =>
                  simp only []; cases hLink : storeTcbQueueLinks pair1.2 nextTid _ _ nextTcb.queueNext with
                  | error e => simp
                  | ok st2 =>
                  simp only []
                  have hInvL := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid _ _ _ hInvS1 hLink
                  obtain ⟨tcb2, hTcb2⟩ := storeTcbQueueLinks_tcb_forward pair1.2 st2 nextTid _ _ _ oid tcb hInvS1 hLink hTcb1
                  cases hStore2 : storeObject endpointId _ st2 with
                  | error e => simp
                  | ok pair2 =>
                  simp only []
                  have hInvS2 := storeObject_preserves_objects_invExt' st2 endpointId _ pair2 hInvL hStore2
                  have hTcb3 : pair2.2.objects[oid]? = some (.tcb tcb2) := by
                    rw [storeObject_objects_ne st2 pair2.2 endpointId oid _ hNe hInvL hStore2]; exact hTcb2
                  cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                  | error e => simp
                  | ok st4 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, hEq⟩; subst hEq
                    exact storeTcbQueueLinks_tcb_forward pair2.2 st4 tid none none none oid tcb2 hInvS2 hFinal hTcb3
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
                  · cases hLink0 : storeTcbQueueLinks st prevTid prevTcb.queuePrev prevTcb.queuePPrev tcbTid.queueNext with
                    | error e => simp [hLink0] at heqAp
                    | ok stPrev =>
                    simp [hLink0] at heqAp; subst heqAp
                    have hInvP := storeTcbQueueLinks_preserves_objects_invExt _ _ prevTid _ _ _ hObjInv hLink0
                    obtain ⟨tcb0, hTcb0⟩ := storeTcbQueueLinks_tcb_forward st stPrev prevTid _ _ _ oid tcb hObjInv hLink0 hTcb
                    cases hNext : tcbTid.queueNext with
                    | none =>
                      dsimp only [hNext]
                      cases hStore2 : storeObject endpointId _ stPrev with
                      | error e => simp
                      | ok pair2 =>
                      dsimp only [hStore2]
                      have hInvS2 := storeObject_preserves_objects_invExt' stPrev endpointId _ pair2 hInvP hStore2
                      have hTcb1 : pair2.2.objects[oid]? = some (.tcb tcb0) := by
                        rw [storeObject_objects_ne stPrev pair2.2 endpointId oid _ hNe hInvP hStore2]; exact hTcb0
                      cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                      | error e => simp
                      | ok st4 =>
                        simp only [Except.ok.injEq, Prod.mk.injEq]
                        intro ⟨_, hEq⟩; subst hEq
                        exact storeTcbQueueLinks_tcb_forward pair2.2 st4 tid none none none oid tcb0 hInvS2 hFinal hTcb1
                    | some nextTid =>
                      dsimp only [hNext]
                      cases hLookupN : lookupTcb stPrev nextTid with
                      | none => simp
                      | some nextTcb =>
                      dsimp only [hLookupN]; cases hLink1 : storeTcbQueueLinks stPrev nextTid _ _ nextTcb.queueNext with
                      | error e => simp
                      | ok st2 =>
                      dsimp only [hLink1]
                      have hInvL1 := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid _ _ _ hInvP hLink1
                      obtain ⟨tcb1, hTcb1⟩ := storeTcbQueueLinks_tcb_forward stPrev st2 nextTid _ _ _ oid tcb0 hInvP hLink1 hTcb0
                      cases hStore2 : storeObject endpointId _ st2 with
                      | error e => simp
                      | ok pair2 =>
                      dsimp only [hStore2]
                      have hInvS2 := storeObject_preserves_objects_invExt' st2 endpointId _ pair2 hInvL1 hStore2
                      have hTcb2 : pair2.2.objects[oid]? = some (.tcb tcb1) := by
                        rw [storeObject_objects_ne st2 pair2.2 endpointId oid _ hNe hInvL1 hStore2]; exact hTcb1
                      cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                      | error e => simp
                      | ok st4 =>
                        simp only [Except.ok.injEq, Prod.mk.injEq]
                        intro ⟨_, hEq⟩; subst hEq
                        exact storeTcbQueueLinks_tcb_forward pair2.2 st4 tid none none none oid tcb1 hInvS2 hFinal hTcb2

/-- WS-F1: Backward endpoint transport for endpointQueueRemoveDual (non-target endpoint).
If an endpoint exists at `oid ≠ endpointId` in the post-state, it existed unchanged in the pre-state. -/
theorem endpointQueueRemoveDual_endpoint_backward_ne
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (oid : SeLe4n.ObjId) (ep : Endpoint)
    (hNe : oid ≠ endpointId)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st'))
    (hEp : st'.objects[oid]? = some (.endpoint ep)) :
    st.objects[oid]? = some (.endpoint ep) := by
  unfold endpointQueueRemoveDual dualQueueRemovalEnabled dualQueueRemovalGuard SystemState.getObject? at hStep; revert hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp
    | endpoint epOrig =>
      simp only []
      cases hLookup : lookupTcb st tid with
      | none => simp
      | some tcbTid =>
        simp only []
        cases hPPrev : tcbTid.queuePPrev with
        | none => simp
        | some pprev =>
          simp only []
          generalize (if isReceiveQ then epOrig.receiveQ else epOrig.sendQ) = q
          -- `v0.35.59`: `cases pprev` precedes the `split`.  With the two
          -- preconditions collapsed into `dualQueueRemovalEnabled`, unfolding the
          -- guard exposes the guard's own `match pprev` *inside* the `if`
          -- condition, and `split` takes that before the `if` -- so the
          -- constructor split has to come first.
          cases pprev with
            | endpointHead =>
              simp only []
              split
              · simp
              · cases hStore1 : storeObject endpointId _ st with
                | error e => simp
                | ok pair1 =>
                simp only []
                have hInvS1 := storeObject_preserves_objects_invExt' st endpointId _ pair1 hObjInv hStore1
                cases hNext : tcbTid.queueNext with
                | none =>
                  simp only []
                  cases hStore2 : storeObject endpointId _ pair1.2 with
                  | error e => simp
                  | ok pair2 =>
                  simp only []
                  have hInvS2 := storeObject_preserves_objects_invExt' pair1.2 endpointId _ pair2 hInvS1 hStore2
                  cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                  | error e => simp
                  | ok st4 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, hEq⟩; subst hEq
                    have h1 := storeTcbQueueLinks_endpoint_backward _ _ tid none none none oid ep hInvS2 hFinal hEp
                    rw [storeObject_objects_ne pair1.2 pair2.2 endpointId oid _ hNe hInvS1 hStore2] at h1
                    rwa [storeObject_objects_ne st pair1.2 endpointId oid _ hNe hObjInv hStore1] at h1
                | some nextTid =>
                  simp only []
                  cases hLookupN : lookupTcb pair1.2 nextTid with
                  | none => simp
                  | some nextTcb =>
                  simp only []; cases hLink : storeTcbQueueLinks pair1.2 nextTid _ _ nextTcb.queueNext with
                  | error e => simp
                  | ok st2 =>
                  simp only []
                  have hInvL := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid _ _ _ hInvS1 hLink
                  cases hStore2 : storeObject endpointId _ st2 with
                  | error e => simp
                  | ok pair2 =>
                  simp only []
                  have hInvS2 := storeObject_preserves_objects_invExt' st2 endpointId _ pair2 hInvL hStore2
                  cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                  | error e => simp
                  | ok st4 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, hEq⟩; subst hEq
                    have h1 := storeTcbQueueLinks_endpoint_backward _ _ tid none none none oid ep hInvS2 hFinal hEp
                    rw [storeObject_objects_ne st2 pair2.2 endpointId oid _ hNe hInvL hStore2] at h1
                    have h2 := storeTcbQueueLinks_endpoint_backward _ _ nextTid _ _ _ oid ep hInvS1 hLink h1
                    rwa [storeObject_objects_ne st pair1.2 endpointId oid _ hNe hObjInv hStore1] at h2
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
                  · cases hLink0 : storeTcbQueueLinks st prevTid prevTcb.queuePrev prevTcb.queuePPrev tcbTid.queueNext with
                    | error e => simp [hLink0] at heqAp
                    | ok stPrev =>
                    simp [hLink0] at heqAp; subst heqAp
                    have hInvP := storeTcbQueueLinks_preserves_objects_invExt _ _ prevTid _ _ _ hObjInv hLink0
                    cases hNext : tcbTid.queueNext with
                    | none =>
                      dsimp only [hNext]
                      cases hStore2 : storeObject endpointId _ stPrev with
                      | error e => simp
                      | ok pair2 =>
                      dsimp only [hStore2]
                      have hInvS2 := storeObject_preserves_objects_invExt' stPrev endpointId _ pair2 hInvP hStore2
                      cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                      | error e => simp
                      | ok st4 =>
                        simp only [Except.ok.injEq, Prod.mk.injEq]
                        intro ⟨_, hEq⟩; subst hEq
                        have h1 := storeTcbQueueLinks_endpoint_backward _ _ tid none none none oid ep hInvS2 hFinal hEp
                        rw [storeObject_objects_ne stPrev pair2.2 endpointId oid _ hNe hInvP hStore2] at h1
                        exact storeTcbQueueLinks_endpoint_backward _ _ prevTid _ _ _ oid ep hObjInv hLink0 h1
                    | some nextTid =>
                      dsimp only [hNext]
                      cases hLookupN : lookupTcb stPrev nextTid with
                      | none => simp
                      | some nextTcb =>
                      dsimp only [hLookupN]; cases hLink1 : storeTcbQueueLinks stPrev nextTid _ _ nextTcb.queueNext with
                      | error e => simp
                      | ok st2 =>
                      dsimp only [hLink1]
                      have hInvL1 := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid _ _ _ hInvP hLink1
                      cases hStore2 : storeObject endpointId _ st2 with
                      | error e => simp
                      | ok pair2 =>
                      dsimp only [hStore2]
                      have hInvS2 := storeObject_preserves_objects_invExt' st2 endpointId _ pair2 hInvL1 hStore2
                      cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                      | error e => simp
                      | ok st4 =>
                        simp only [Except.ok.injEq, Prod.mk.injEq]
                        intro ⟨_, hEq⟩; subst hEq
                        have h1 := storeTcbQueueLinks_endpoint_backward _ _ tid none none none oid ep hInvS2 hFinal hEp
                        rw [storeObject_objects_ne st2 pair2.2 endpointId oid _ hNe hInvL1 hStore2] at h1
                        have h2 := storeTcbQueueLinks_endpoint_backward _ _ nextTid _ _ _ oid ep hInvP hLink1 h1
                        exact storeTcbQueueLinks_endpoint_backward _ _ prevTid _ _ _ oid ep hObjInv hLink0 h2

/-- WS-F1: Backward notification transport for endpointQueueRemoveDual.
If a notification exists at `oid` in the post-state, it existed unchanged in the pre-state. -/
theorem endpointQueueRemoveDual_notification_backward
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (oid : SeLe4n.ObjId) (ntfn : Notification)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st'))
    (hNtfn : st'.objects[oid]? = some (.notification ntfn)) :
    st.objects[oid]? = some (.notification ntfn) := by
  unfold endpointQueueRemoveDual dualQueueRemovalEnabled dualQueueRemovalGuard SystemState.getObject? at hStep; revert hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp
    | endpoint epOrig =>
      simp only []
      cases hLookup : lookupTcb st tid with
      | none => simp
      | some tcbTid =>
        simp only []
        cases hPPrev : tcbTid.queuePPrev with
        | none => simp
        | some pprev =>
          simp only []
          generalize (if isReceiveQ then epOrig.receiveQ else epOrig.sendQ) = q
          -- `v0.35.59`: `cases pprev` precedes the `split`.  With the two
          -- preconditions collapsed into `dualQueueRemovalEnabled`, unfolding the
          -- guard exposes the guard's own `match pprev` *inside* the `if`
          -- condition, and `split` takes that before the `if` -- so the
          -- constructor split has to come first.
          cases pprev with
            | endpointHead =>
              simp only []
              split
              · simp
              · cases hStore1 : storeObject endpointId _ st with
                | error e => simp
                | ok pair1 =>
                simp only []
                have hInvS1 := storeObject_preserves_objects_invExt' st endpointId _ pair1 hObjInv hStore1
                cases hNext : tcbTid.queueNext with
                | none =>
                  simp only []
                  cases hStore2 : storeObject endpointId _ pair1.2 with
                  | error e => simp
                  | ok pair2 =>
                  simp only []
                  have hInvS2 := storeObject_preserves_objects_invExt' pair1.2 endpointId _ pair2 hInvS1 hStore2
                  cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                  | error e => simp
                  | ok st4 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, hEq⟩; subst hEq
                    have h1 := storeTcbQueueLinks_notification_backward _ _ tid none none none oid ntfn hInvS2 hFinal hNtfn
                    by_cases hEqId : oid = endpointId
                    · subst hEqId; rw [storeObject_objects_eq' pair1.2 oid _ pair2 hInvS1 hStore2] at h1; cases h1
                    · rw [storeObject_objects_ne pair1.2 pair2.2 endpointId oid _ hEqId hInvS1 hStore2] at h1
                      rwa [storeObject_objects_ne st pair1.2 endpointId oid _ hEqId hObjInv hStore1] at h1
                | some nextTid =>
                  simp only []
                  cases hLookupN : lookupTcb pair1.2 nextTid with
                  | none => simp
                  | some nextTcb =>
                  simp only []; cases hLink : storeTcbQueueLinks pair1.2 nextTid _ _ nextTcb.queueNext with
                  | error e => simp
                  | ok st2 =>
                  simp only []
                  have hInvL := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid _ _ _ hInvS1 hLink
                  cases hStore2 : storeObject endpointId _ st2 with
                  | error e => simp
                  | ok pair2 =>
                  simp only []
                  have hInvS2 := storeObject_preserves_objects_invExt' st2 endpointId _ pair2 hInvL hStore2
                  cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                  | error e => simp
                  | ok st4 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, hEq⟩; subst hEq
                    have h1 := storeTcbQueueLinks_notification_backward _ _ tid none none none oid ntfn hInvS2 hFinal hNtfn
                    by_cases hEqId : oid = endpointId
                    · subst hEqId; rw [storeObject_objects_eq' st2 oid _ pair2 hInvL hStore2] at h1; cases h1
                    · rw [storeObject_objects_ne st2 pair2.2 endpointId oid _ hEqId hInvL hStore2] at h1
                      have h2 := storeTcbQueueLinks_notification_backward _ _ nextTid _ _ _ oid ntfn hInvS1 hLink h1
                      rwa [storeObject_objects_ne st pair1.2 endpointId oid _ hEqId hObjInv hStore1] at h2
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
                  · cases hLink0 : storeTcbQueueLinks st prevTid prevTcb.queuePrev prevTcb.queuePPrev tcbTid.queueNext with
                    | error e => simp [hLink0] at heqAp
                    | ok stPrev =>
                    simp [hLink0] at heqAp; subst heqAp
                    have hInvP := storeTcbQueueLinks_preserves_objects_invExt _ _ prevTid _ _ _ hObjInv hLink0
                    cases hNext : tcbTid.queueNext with
                    | none =>
                      dsimp only [hNext]
                      cases hStore2 : storeObject endpointId _ stPrev with
                      | error e => simp
                      | ok pair2 =>
                      dsimp only [hStore2]
                      have hInvS2 := storeObject_preserves_objects_invExt' stPrev endpointId _ pair2 hInvP hStore2
                      cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                      | error e => simp
                      | ok st4 =>
                        simp only [Except.ok.injEq, Prod.mk.injEq]
                        intro ⟨_, hEq⟩; subst hEq
                        have h1 := storeTcbQueueLinks_notification_backward _ _ tid none none none oid ntfn hInvS2 hFinal hNtfn
                        by_cases hEqId : oid = endpointId
                        · subst hEqId; rw [storeObject_objects_eq' stPrev oid _ pair2 hInvP hStore2] at h1; cases h1
                        · rw [storeObject_objects_ne stPrev pair2.2 endpointId oid _ hEqId hInvP hStore2] at h1
                          exact storeTcbQueueLinks_notification_backward _ _ prevTid _ _ _ oid ntfn hObjInv hLink0 h1
                    | some nextTid =>
                      dsimp only [hNext]
                      cases hLookupN : lookupTcb stPrev nextTid with
                      | none => simp
                      | some nextTcb =>
                      dsimp only [hLookupN]; cases hLink1 : storeTcbQueueLinks stPrev nextTid _ _ nextTcb.queueNext with
                      | error e => simp
                      | ok st2 =>
                      dsimp only [hLink1]
                      have hInvL1 := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid _ _ _ hInvP hLink1
                      cases hStore2 : storeObject endpointId _ st2 with
                      | error e => simp
                      | ok pair2 =>
                      dsimp only [hStore2]
                      have hInvS2 := storeObject_preserves_objects_invExt' st2 endpointId _ pair2 hInvL1 hStore2
                      cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                      | error e => simp
                      | ok st4 =>
                        simp only [Except.ok.injEq, Prod.mk.injEq]
                        intro ⟨_, hEq⟩; subst hEq
                        have h1 := storeTcbQueueLinks_notification_backward _ _ tid none none none oid ntfn hInvS2 hFinal hNtfn
                        by_cases hEqId : oid = endpointId
                        · subst hEqId; rw [storeObject_objects_eq' st2 oid _ pair2 hInvL1 hStore2] at h1; cases h1
                        · rw [storeObject_objects_ne st2 pair2.2 endpointId oid _ hEqId hInvL1 hStore2] at h1
                          have h2 := storeTcbQueueLinks_notification_backward _ _ nextTid _ _ _ oid ntfn hInvP hLink1 h1
                          exact storeTcbQueueLinks_notification_backward _ _ prevTid _ _ _ oid ntfn hObjInv hLink0 h2

/-- WS-F1/TPI-D08: Backward TCB ipcState transport for endpointQueueRemoveDual.
endpointQueueRemoveDual only calls storeObject (for endpoints) and
storeTcbQueueLinks (which preserves ipcState). Therefore any TCB
present in the post-state has the same ipcState as in the pre-state. -/
theorem endpointQueueRemoveDual_tcb_ipcState_backward
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (anyTid : SeLe4n.ThreadId) (tcb' : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st'))
    (hTcb' : st'.objects[anyTid.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[anyTid.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState := by
  unfold endpointQueueRemoveDual dualQueueRemovalEnabled dualQueueRemovalGuard SystemState.getObject? at hStep; revert hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp
    | endpoint ep =>
      simp only []
      cases hLookup : lookupTcb st tid with
      | none => simp
      | some tcbTid =>
        simp only []
        cases hPPrev : tcbTid.queuePPrev with
        | none => simp
        | some pprev =>
          simp only []
          generalize (if isReceiveQ then ep.receiveQ else ep.sendQ) = q
          -- `v0.35.59`: `cases pprev` precedes the `split`.  With the two
          -- preconditions collapsed into `dualQueueRemovalEnabled`, unfolding the
          -- guard exposes the guard's own `match pprev` *inside* the `if`
          -- condition, and `split` takes that before the `if` -- so the
          -- constructor split has to come first.
          cases pprev with
            | endpointHead =>
              simp only []
              split
              · simp
              · cases hStore1 : storeObject endpointId _ st with
                | error e => simp
                | ok pair1 =>
                simp only []
                have hInvS1 := storeObject_preserves_objects_invExt' st endpointId _ pair1 hObjInv hStore1
                cases hNext : tcbTid.queueNext with
                | none =>
                  simp only []
                  cases hStore2 : storeObject endpointId _ pair1.2 with
                  | error e => simp
                  | ok pair2 =>
                  simp only []
                  have hInvS2 := storeObject_preserves_objects_invExt' pair1.2 endpointId _ pair2 hInvS1 hStore2
                  cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                  | error e => simp
                  | ok st4 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, hEq⟩; subst hEq
                    obtain ⟨tcb3, hTcb3, hIpc3⟩ := storeTcbQueueLinks_tcb_ipcState_backward _ _ tid _ _ _ hInvS2 hFinal anyTid tcb' hTcb'
                    by_cases hEqEp : anyTid.toObjId = endpointId
                    · rw [hEqEp, storeObject_objects_eq' pair1.2 endpointId _ pair2 hInvS1 hStore2] at hTcb3; cases hTcb3
                    · rw [storeObject_objects_ne _ _ endpointId anyTid.toObjId _ hEqEp hInvS1 hStore2] at hTcb3
                      rw [storeObject_objects_ne _ _ endpointId anyTid.toObjId _ hEqEp hObjInv hStore1] at hTcb3
                      exact ⟨tcb3, hTcb3, hIpc3⟩
                | some nextTid =>
                  simp only []
                  cases hLookupN : lookupTcb pair1.2 nextTid with
                  | none => simp
                  | some nextTcb =>
                  simp only []; cases hLink : storeTcbQueueLinks pair1.2 nextTid _ _ nextTcb.queueNext with
                  | error e => simp
                  | ok st2 =>
                  simp only []
                  have hInvL := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid _ _ _ hInvS1 hLink
                  cases hStore2 : storeObject endpointId _ st2 with
                  | error e => simp
                  | ok pair2 =>
                  simp only []
                  have hInvS2 := storeObject_preserves_objects_invExt' st2 endpointId _ pair2 hInvL hStore2
                  cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                  | error e => simp
                  | ok st4 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, hEq⟩; subst hEq
                    obtain ⟨tcb4, hTcb4, hIpc4⟩ := storeTcbQueueLinks_tcb_ipcState_backward _ _ tid _ _ _ hInvS2 hFinal anyTid tcb' hTcb'
                    by_cases hEqEp : anyTid.toObjId = endpointId
                    · rw [hEqEp, storeObject_objects_eq' st2 endpointId _ pair2 hInvL hStore2] at hTcb4; cases hTcb4
                    · rw [storeObject_objects_ne _ _ endpointId anyTid.toObjId _ hEqEp hInvL hStore2] at hTcb4
                      obtain ⟨tcb2, hTcb2, hIpc2⟩ := storeTcbQueueLinks_tcb_ipcState_backward _ _ nextTid _ _ _ hInvS1 hLink anyTid tcb4 hTcb4
                      rw [storeObject_objects_ne _ _ endpointId anyTid.toObjId _ hEqEp hObjInv hStore1] at hTcb2
                      exact ⟨tcb2, hTcb2, hIpc2.trans hIpc4⟩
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
                  · cases hLink0 : storeTcbQueueLinks st prevTid prevTcb.queuePrev prevTcb.queuePPrev tcbTid.queueNext with
                    | error e => simp [hLink0] at heqAp
                    | ok stPrev =>
                    simp [hLink0] at heqAp; subst heqAp
                    have hInvP := storeTcbQueueLinks_preserves_objects_invExt _ _ prevTid _ _ _ hObjInv hLink0
                    cases hNext : tcbTid.queueNext with
                    | none =>
                      dsimp only [hNext]
                      cases hStore2 : storeObject endpointId _ stPrev with
                      | error e => simp
                      | ok pair2 =>
                      dsimp only [hStore2]
                      have hInvS2 := storeObject_preserves_objects_invExt' stPrev endpointId _ pair2 hInvP hStore2
                      cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                      | error e => simp
                      | ok st4 =>
                        simp only [Except.ok.injEq, Prod.mk.injEq]
                        intro ⟨_, hEq⟩; subst hEq
                        obtain ⟨tcb3, hTcb3, hIpc3⟩ := storeTcbQueueLinks_tcb_ipcState_backward _ _ tid _ _ _ hInvS2 hFinal anyTid tcb' hTcb'
                        by_cases hEqEp : anyTid.toObjId = endpointId
                        · rw [hEqEp, storeObject_objects_eq' stPrev endpointId _ pair2 hInvP hStore2] at hTcb3; cases hTcb3
                        · rw [storeObject_objects_ne _ _ endpointId anyTid.toObjId _ hEqEp hInvP hStore2] at hTcb3
                          obtain ⟨tcb1, hTcb1, hIpc1⟩ := storeTcbQueueLinks_tcb_ipcState_backward _ _ prevTid _ _ _ hObjInv hLink0 anyTid tcb3 hTcb3
                          exact ⟨tcb1, hTcb1, hIpc1.trans hIpc3⟩
                    | some nextTid =>
                      dsimp only [hNext]
                      cases hLookupN : lookupTcb stPrev nextTid with
                      | none => simp
                      | some nextTcb =>
                      dsimp only [hLookupN]; cases hLink1 : storeTcbQueueLinks stPrev nextTid _ _ nextTcb.queueNext with
                      | error e => simp
                      | ok st2 =>
                      dsimp only [hLink1]
                      have hInvL1 := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid _ _ _ hInvP hLink1
                      cases hStore2 : storeObject endpointId _ st2 with
                      | error e => simp
                      | ok pair2 =>
                      dsimp only [hStore2]
                      have hInvS2 := storeObject_preserves_objects_invExt' st2 endpointId _ pair2 hInvL1 hStore2
                      cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                      | error e => simp
                      | ok st4 =>
                        simp only [Except.ok.injEq, Prod.mk.injEq]
                        intro ⟨_, hEq⟩; subst hEq
                        obtain ⟨tcb4, hTcb4, hIpc4⟩ := storeTcbQueueLinks_tcb_ipcState_backward _ _ tid _ _ _ hInvS2 hFinal anyTid tcb' hTcb'
                        by_cases hEqEp : anyTid.toObjId = endpointId
                        · rw [hEqEp, storeObject_objects_eq' st2 endpointId _ pair2 hInvL1 hStore2] at hTcb4; cases hTcb4
                        · rw [storeObject_objects_ne _ _ endpointId anyTid.toObjId _ hEqEp hInvL1 hStore2] at hTcb4
                          obtain ⟨tcb2, hTcb2, hIpc2⟩ := storeTcbQueueLinks_tcb_ipcState_backward _ _ nextTid _ _ _ hInvP hLink1 anyTid tcb4 hTcb4
                          obtain ⟨tcb1, hTcb1, hIpc1⟩ := storeTcbQueueLinks_tcb_ipcState_backward _ _ prevTid _ _ _ hObjInv hLink0 anyTid tcb2 hTcb2
                          exact ⟨tcb1, hTcb1, hIpc1.trans (hIpc2.trans hIpc4)⟩


/-- WS-SM SM8.B.2: `endpointQueueRemoveDual` never *migrates* a thread — every
TCB it writes is a queue-link rewrite, which leaves `cpuAffinity` alone.  The
`ipcState` companion above has the same shape; this one is what lets a cross-core
write set name a woken thread's home core at the **pre-state** even though the
wake happens after the dequeue. -/
theorem endpointQueueRemoveDual_tcb_cpuAffinity_backward
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (anyTid : SeLe4n.ThreadId) (tcb' : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st'))
    (hTcb' : st'.objects[anyTid.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[anyTid.toObjId]? = some (.tcb tcb) ∧ tcb.cpuAffinity = tcb'.cpuAffinity := by
  unfold endpointQueueRemoveDual dualQueueRemovalEnabled dualQueueRemovalGuard SystemState.getObject? at hStep; revert hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp
    | endpoint ep =>
      simp only []
      cases hLookup : lookupTcb st tid with
      | none => simp
      | some tcbTid =>
        simp only []
        cases hPPrev : tcbTid.queuePPrev with
        | none => simp
        | some pprev =>
          simp only []
          generalize (if isReceiveQ then ep.receiveQ else ep.sendQ) = q
          -- `v0.35.59`: `cases pprev` precedes the `split`.  With the two
          -- preconditions collapsed into `dualQueueRemovalEnabled`, unfolding the
          -- guard exposes the guard's own `match pprev` *inside* the `if`
          -- condition, and `split` takes that before the `if` -- so the
          -- constructor split has to come first.
          cases pprev with
            | endpointHead =>
              simp only []
              split
              · simp
              · cases hStore1 : storeObject endpointId _ st with
                | error e => simp
                | ok pair1 =>
                simp only []
                have hInvS1 := storeObject_preserves_objects_invExt' st endpointId _ pair1 hObjInv hStore1
                cases hNext : tcbTid.queueNext with
                | none =>
                  simp only []
                  cases hStore2 : storeObject endpointId _ pair1.2 with
                  | error e => simp
                  | ok pair2 =>
                  simp only []
                  have hInvS2 := storeObject_preserves_objects_invExt' pair1.2 endpointId _ pair2 hInvS1 hStore2
                  cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                  | error e => simp
                  | ok st4 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, hEq⟩; subst hEq
                    obtain ⟨tcb3, hTcb3, hIpc3⟩ := storeTcbQueueLinks_tcb_cpuAffinity_backward _ _ tid _ _ _ hInvS2 hFinal anyTid tcb' hTcb'
                    by_cases hEqEp : anyTid.toObjId = endpointId
                    · rw [hEqEp, storeObject_objects_eq' pair1.2 endpointId _ pair2 hInvS1 hStore2] at hTcb3; cases hTcb3
                    · rw [storeObject_objects_ne _ _ endpointId anyTid.toObjId _ hEqEp hInvS1 hStore2] at hTcb3
                      rw [storeObject_objects_ne _ _ endpointId anyTid.toObjId _ hEqEp hObjInv hStore1] at hTcb3
                      exact ⟨tcb3, hTcb3, hIpc3⟩
                | some nextTid =>
                  simp only []
                  cases hLookupN : lookupTcb pair1.2 nextTid with
                  | none => simp
                  | some nextTcb =>
                  simp only []; cases hLink : storeTcbQueueLinks pair1.2 nextTid _ _ nextTcb.queueNext with
                  | error e => simp
                  | ok st2 =>
                  simp only []
                  have hInvL := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid _ _ _ hInvS1 hLink
                  cases hStore2 : storeObject endpointId _ st2 with
                  | error e => simp
                  | ok pair2 =>
                  simp only []
                  have hInvS2 := storeObject_preserves_objects_invExt' st2 endpointId _ pair2 hInvL hStore2
                  cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                  | error e => simp
                  | ok st4 =>
                    simp only [Except.ok.injEq, Prod.mk.injEq]
                    intro ⟨_, hEq⟩; subst hEq
                    obtain ⟨tcb4, hTcb4, hIpc4⟩ := storeTcbQueueLinks_tcb_cpuAffinity_backward _ _ tid _ _ _ hInvS2 hFinal anyTid tcb' hTcb'
                    by_cases hEqEp : anyTid.toObjId = endpointId
                    · rw [hEqEp, storeObject_objects_eq' st2 endpointId _ pair2 hInvL hStore2] at hTcb4; cases hTcb4
                    · rw [storeObject_objects_ne _ _ endpointId anyTid.toObjId _ hEqEp hInvL hStore2] at hTcb4
                      obtain ⟨tcb2, hTcb2, hIpc2⟩ := storeTcbQueueLinks_tcb_cpuAffinity_backward _ _ nextTid _ _ _ hInvS1 hLink anyTid tcb4 hTcb4
                      rw [storeObject_objects_ne _ _ endpointId anyTid.toObjId _ hEqEp hObjInv hStore1] at hTcb2
                      exact ⟨tcb2, hTcb2, hIpc2.trans hIpc4⟩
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
                  · cases hLink0 : storeTcbQueueLinks st prevTid prevTcb.queuePrev prevTcb.queuePPrev tcbTid.queueNext with
                    | error e => simp [hLink0] at heqAp
                    | ok stPrev =>
                    simp [hLink0] at heqAp; subst heqAp
                    have hInvP := storeTcbQueueLinks_preserves_objects_invExt _ _ prevTid _ _ _ hObjInv hLink0
                    cases hNext : tcbTid.queueNext with
                    | none =>
                      dsimp only [hNext]
                      cases hStore2 : storeObject endpointId _ stPrev with
                      | error e => simp
                      | ok pair2 =>
                      dsimp only [hStore2]
                      have hInvS2 := storeObject_preserves_objects_invExt' stPrev endpointId _ pair2 hInvP hStore2
                      cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                      | error e => simp
                      | ok st4 =>
                        simp only [Except.ok.injEq, Prod.mk.injEq]
                        intro ⟨_, hEq⟩; subst hEq
                        obtain ⟨tcb3, hTcb3, hIpc3⟩ := storeTcbQueueLinks_tcb_cpuAffinity_backward _ _ tid _ _ _ hInvS2 hFinal anyTid tcb' hTcb'
                        by_cases hEqEp : anyTid.toObjId = endpointId
                        · rw [hEqEp, storeObject_objects_eq' stPrev endpointId _ pair2 hInvP hStore2] at hTcb3; cases hTcb3
                        · rw [storeObject_objects_ne _ _ endpointId anyTid.toObjId _ hEqEp hInvP hStore2] at hTcb3
                          obtain ⟨tcb1, hTcb1, hIpc1⟩ := storeTcbQueueLinks_tcb_cpuAffinity_backward _ _ prevTid _ _ _ hObjInv hLink0 anyTid tcb3 hTcb3
                          exact ⟨tcb1, hTcb1, hIpc1.trans hIpc3⟩
                    | some nextTid =>
                      dsimp only [hNext]
                      cases hLookupN : lookupTcb stPrev nextTid with
                      | none => simp
                      | some nextTcb =>
                      dsimp only [hLookupN]; cases hLink1 : storeTcbQueueLinks stPrev nextTid _ _ nextTcb.queueNext with
                      | error e => simp
                      | ok st2 =>
                      dsimp only [hLink1]
                      have hInvL1 := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid _ _ _ hInvP hLink1
                      cases hStore2 : storeObject endpointId _ st2 with
                      | error e => simp
                      | ok pair2 =>
                      dsimp only [hStore2]
                      have hInvS2 := storeObject_preserves_objects_invExt' st2 endpointId _ pair2 hInvL1 hStore2
                      cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                      | error e => simp
                      | ok st4 =>
                        simp only [Except.ok.injEq, Prod.mk.injEq]
                        intro ⟨_, hEq⟩; subst hEq
                        obtain ⟨tcb4, hTcb4, hIpc4⟩ := storeTcbQueueLinks_tcb_cpuAffinity_backward _ _ tid _ _ _ hInvS2 hFinal anyTid tcb' hTcb'
                        by_cases hEqEp : anyTid.toObjId = endpointId
                        · rw [hEqEp, storeObject_objects_eq' st2 endpointId _ pair2 hInvL1 hStore2] at hTcb4; cases hTcb4
                        · rw [storeObject_objects_ne _ _ endpointId anyTid.toObjId _ hEqEp hInvL1 hStore2] at hTcb4
                          obtain ⟨tcb2, hTcb2, hIpc2⟩ := storeTcbQueueLinks_tcb_cpuAffinity_backward _ _ nextTid _ _ _ hInvP hLink1 anyTid tcb4 hTcb4
                          obtain ⟨tcb1, hTcb1, hIpc1⟩ := storeTcbQueueLinks_tcb_cpuAffinity_backward _ _ prevTid _ _ _ hObjInv hLink0 anyTid tcb2 hTcb2
                          exact ⟨tcb1, hTcb1, hIpc1.trans (hIpc2.trans hIpc4)⟩

/-- WS-F1/WS-E4/M-01: Send to endpoint using intrusive dual-queue semantics
with IPC message transfer.

Sender checks the intrusive receive queue first. If a receiver is waiting,
rendezvous: deliver the sender's message to the receiver's TCB and unblock the
receiver. Otherwise, enqueue the sender in the intrusive sendQ, record what its
capability contributed, and block.

**WS-ZA ZA4.7: the send is handed only what its capability contributes**
(`SendPayload`: the badge and the grant right, or a fault), as seL4's `sendIPC`
is.  The words stay in the sender's saved registers and IPC buffer, and both
arms read them there: the arm that meets a waiting receiver delivers
`sendPayloadMessage` of the sender's frame now, and the arm that blocks leaves
them for the receive that takes it (`blockedSenderMessage`), which reads the
same frame under the recorded badge and grant
(`sendPayloadMessage_frame_eq_blockedSenderMessage`).  So the two arrival
orders deliver one message, and no caller can hand the send words its frame
does not hold.  The payload bound holds by construction
(`sendPayloadMessage_bounded`): a body is cut to its declared length, at most
`maxMessageRegisters` (seL4's `seL4_MsgMaxLength`). -/
def endpointSendDual (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId)
    (payload : SendPayload) : Kernel Unit :=
  fun st =>
    match st.getObject? endpointId with
    | some (.endpoint ep) =>
        match ep.receiveQ.head with
        | some _ =>
            -- **The sender has to exist even when nothing looks it up**
            -- (PR #873 round 17).  On this arm the message once went straight
            -- from the argument into the receiver's TCB, so `sender` was never
            -- resolved: a caller naming a nonexistent thread, or a non-TCB
            -- object, delivered anyway and the receiver held a message
            -- attributed to it.  Only the parking arm below failed, and only
            -- because it happens to store into the sender's own TCB.
            --
            -- The frozen mirror resolved the sender on both arms, so the two
            -- disagreed on a concrete rendezvous input.  The frozen behaviour is
            -- the correct one -- a delivery attributed to a thread that does not
            -- exist is not one anybody can reason about -- so the live path is
            -- what changes.
            match st.getTcb? sender with
            | none => .error .objectNotFound
            | some _ =>
            -- WS-L1/L1-A: PopHead now returns (ThreadId × TCB × SystemState)
            -- Note: _tcb has stale queue links (WS-L1/L1-A); use st' for current state
            match endpointQueuePopHead endpointId true st with
            | .error e => .error e
            | .ok (receiver, _tcb, st') =>
                -- WS-F1: Transfer message to receiver and unblock.
                -- IPC de-threading D3 (Finding F-1): a plain `Send` completing a
                -- server-first `Recv` clears the receiver's `pendingReceiveReply` stash
                -- (no `Call` arrived, so the stashed reply object is moot).
                -- WS-ZA ZA4.7: the words are read from the sender's frame, where
                -- the receive that takes a blocked sender reads them.
                match storeTcbReceiveComplete st' receiver
                    (some (sendPayloadMessage st sender payload)) with
                | .error e => .error e
                | .ok st'' => .ok ((), ensureRunnable st'' receiver)
        | none =>
            match endpointQueueEnqueue endpointId false sender st with
            | .error e => .error e
            | .ok st' =>
                -- WS-ZA ZA4.7: the sender blocks holding its message where seL4
                -- keeps it -- its words in its registers and IPC buffer, its
                -- capability's badge and grant right in its TCB -- for the
                -- receive that takes it (`blockedSenderMessage`).
                match storeTcbIpcStateAndMessage st' sender (.blockedOnSend endpointId) none with
                | .error e => .error e
                | .ok st'' =>
                    .ok ((), recordSendCap (removeRunnable st'' sender) sender payload.badge
                      payload.grant payload.grantReply)
    | some _ => .error (.invalidCapability 0)
    | none => .error .objectNotFound

/-- WS-SM SM6 (PR #873 round 8): **the sender a receive will dequeue, or `none`
if it will block.**

Read from the endpoint's send queue at the *pre*-state, which is exactly what
`endpointReceiveDual` and `endpointReceiveDualOnCore` branch on — so this is the
receive's rendezvous classification, not an approximation of it.

**Why it has to be a function.**  `endpointSendDualWithCaps` has always had this
gate on its own side (`hasReceiver`, read from `receiveQ.head` before the send)
and the receive side never did, because the receive-side unwrap had no live
caller to expose it.  Once PR #873 wired `.receive` and `.replyRecv` through the
WithCaps receive, the missing gate became a capability-duplication defect: the
blocking branch returns the *receiver's own* id and leaves `pendingMessage`
untouched, so a receiver still holding a previously delivered caps-bearing
message had those capabilities unwrapped **again** — an extra copy of authority
installed by a receive that dequeued nothing.

The live arms already re-derived this same read three times inline (each one's
`wokenSender?`), which is the shape that lets four copies drift apart; naming it
once is the `signalDelivery` remedy applied to the receive. -/
def receiveRendezvousSender? (st : SystemState) (endpointId : SeLe4n.ObjId) :
    Option SeLe4n.ThreadId :=
  (st.getEndpoint? endpointId).bind (·.sendQ.head)

/-- **WS-OD OD3.11**: the one TCB an endpoint rendezvous-or-block writes besides
its two principals -- the queue *structure* the operation changes.

Every `.send` / `.call` / `.receive` / `.replyRecv` either **pops** the head of
one queue or **enqueues** the caller on the other, decided by whether that first
queue has a head; and each of those writes exactly one neighbour TCB:

* the pop (`endpointQueuePopHead`) relinks the popped thread's successor, which
  becomes the new head (`queuePrev := none`, `queuePPrev := .endpointHead`);
* the enqueue (`endpointQueueEnqueue`) relinks the **old tail**, whose
  `queueNext` comes to name the freshly-enqueued thread.

Neither was declared by any footprint, so a rendezvous on one core and a
`.tcbSuspend` of the affected neighbour on another had provably disjoint
footprints while both writing that TCB.

One definition rather than four, and the arm question -- pop or block -- is
answered by the *same* resolver the arm's receiver/sender member already comes
from (`popped?`), so the footprint and the transition cannot disagree about
which branch this call takes.  A `Option`-returning resolver rather than a pair,
because the two cases are mutually exclusive: an endpoint queue that has a head
is not one the caller blocks on. -/
def endpointQueueStructureNeighbor?
    (st : SystemState) (popped? : Option SeLe4n.ThreadId)
    (blockQueueTail? : Option SeLe4n.ThreadId) : Option SeLe4n.ThreadId :=
  match popped? with
  | some h => (st.getTcb? h).bind (fun t => t.queueNext)
  | none => blockQueueTail?

/-- **WS-OD OD3.11**: on the rendezvous branch the neighbour is the popped
thread's successor -- the thread `endpointQueuePopHead` promotes to head. -/
@[simp] theorem endpointQueueStructureNeighbor?_rendezvous (st : SystemState)
    (h : SeLe4n.ThreadId) (tcb : TCB) (blockQueueTail? : Option SeLe4n.ThreadId)
    (hTcb : st.getTcb? h = some tcb) :
    endpointQueueStructureNeighbor? st (some h) blockQueueTail? = tcb.queueNext := by
  unfold endpointQueueStructureNeighbor?
  simp only [hTcb, Option.bind_some]

/-- **WS-OD OD3.11**: on the blocking branch it is the old tail of the queue the
caller is appended to -- the thread `endpointQueueEnqueue` relinks. -/
@[simp] theorem endpointQueueStructureNeighbor?_block (st : SystemState)
    (blockQueueTail? : Option SeLe4n.ThreadId) :
    endpointQueueStructureNeighbor? st none blockQueueTail? = blockQueueTail? := rfl

/-- **WS-OD OD3.11**: the `.receive` / `.replyRecv` instance -- those arms pop
the **send** queue and block on the **receive** queue.  Derived from
`receiveRendezvousSender?`, the resolver the arm's sender member and its
donation member already come from, so all three agree about the branch. -/
def receiveSideQueueStructureNeighbor? (st : SystemState) (endpointId : SeLe4n.ObjId) :
    Option SeLe4n.ThreadId :=
  endpointQueueStructureNeighbor? st (receiveRendezvousSender? st endpointId)
    ((st.getEndpoint? endpointId).bind (·.receiveQ.tail))

/-- WS-ZA ZA4.7: **the capabilities a receive will try to transfer** -- the
request of the sender it dequeues (`blockedSenderCapRequest`), read from the
pre-state, or `none` when it dequeues nothing or the sender asks for nothing.
The WithCaps receives resolve and install exactly this (`receiveTransferCaps`),
and `receiveInstallsCaps` is its `isSome`. -/
def receiveCapRequest (st : SystemState) (endpointId : SeLe4n.ObjId) :
    Option (Capability × Array SeLe4n.CPtr) :=
  match receiveRendezvousSender? st endpointId with
  | none => none
  | some sender =>
    match st.getTcb? sender with
    | none => none
    | some tcb => blockedSenderCapRequest st sender tcb

/-- WS-ZA ZA4.7: **the capabilities a send or call will transfer** -- the
request its frame makes under its capability's grant right
(`sendPayloadCapRequest`), read from the pre-state, or `none` when no receiver
waits (the send blocks, and the receive that takes it resolves the request
then) or the sender asks for nothing.  The WithCaps sends resolve and install
exactly this (`receiveTransferCaps`), only on the arm that delivers. -/
def sendCapRequest (st : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload) :
    Option (Capability × Array SeLe4n.CPtr) :=
  match (st.getEndpoint? endpointId).bind (·.receiveQ.head) with
  | none => none
  | some _ =>
    match st.getTcb? sender with
    | none => none
    | some tcb => sendPayloadCapRequest st sender tcb payload

/-- WS-ZA ZA4.7: a send that blocks transfers nothing. -/
theorem sendCapRequest_of_no_receiver (st : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (h : (st.getEndpoint? endpointId).bind (·.receiveQ.head) = none) :
    sendCapRequest st endpointId sender payload = none := by
  simp [sendCapRequest, h]

/-- WS-ZA ZA4.7: a fault transfers nothing. -/
@[simp] theorem sendCapRequest_fault (st : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (f : Fault) (ctx : FaultContext) (b : Option SeLe4n.Badge) (l : Bool) :
    sendCapRequest st endpointId sender (.fault f ctx b l) = none := by
  unfold sendCapRequest
  split
  · rfl
  · split <;> rfl

/-- WS-ZA ZA4.7: with no sender queued there is no capability request -- the
fact the resolved footprints use to drop the sender's CSpace-root member on a
blocking receive. -/
theorem receiveCapRequest_of_no_queued_sender (st : SystemState)
    (endpointId : SeLe4n.ObjId) (hS : receiveRendezvousSender? st endpointId = none) :
    receiveCapRequest st endpointId = none := by
  unfold receiveCapRequest
  rw [hS]

/-- WS-SM SM6 (PR #873 round 8): **may this receive install capabilities?**

The condition the WithCaps receive branches on, read from the same pre-state: a
sender is there to dequeue and asks to transfer capabilities
(`receiveCapRequest`).  Exists so the *declared lock footprint* can be resolved
from the same fact the transition uses -- `lockSet_endpointReceive` /
`lockSet_replyRecv` hold the receiver's own CSpace root in **write** mode, and
the state-level lock, whenever this is `true`, because only then can
`ipcTransferSingleCap` write them. -/
def receiveInstallsCaps (st : SystemState) (endpointId : SeLe4n.ObjId) : Bool :=
  (receiveCapRequest st endpointId).isSome

/-- WS-F1/WS-E4/M-01: Receive from endpoint using intrusive dual-queue semantics
with IPC message transfer.

Checks intrusive sendQ first. If a sender is waiting, dequeue it, extract
the pending message from the sender's TCB, deliver it into the receiver's
TCB (pendingMessage), clear the sender's pending message, and unblock sender.
Otherwise, enqueue receiver in intrusive receiveQ and block.

WS-H1/C-01: When the dequeued sender is in `blockedOnCall` state, the sender
transitions to `blockedOnReply` (not `.ready`), preserving the Call contract.
The receiver's ThreadId is recorded as the `replyTarget` so only the authorized
server can reply. Plain `blockedOnSend` senders transition to `.ready` as before.

Returns the sender's ThreadId. The transferred message is available in the
receiver's TCB.pendingMessage after the operation (matching seL4's model
where the message lands in the receiver's IPC buffer).

WS-SM SM6.D (#7.1 fold): reply-linking is now **atomic** with the blocking
transition (faithful seL4-MCS), so `blockedOnReply ⇒ replyObject` holds at the
*transition* boundary rather than only after a separate dispatch step.  The
required `replyId : Option ReplyId` is the server-supplied reply object for the
receive:
* **Call rendezvous** (a `blockedOnCall` sender is dequeued → `.blockedOnReply`):
  the dequeued caller is linked to `replyId` (`linkCallerReply`) in the same
  transition; a Call rendezvous carrying **no** reply object fails closed
  (`.replyCapInvalid`, post-state discarded) — seL4-MCS cannot answer a Call
  without a reply object.
* **Send rendezvous** (a one-way `Send` sender): links nothing (unchanged).
* **No-sender block** (receiver → `.blockedOnReceive`): `replyId` is stashed on
  the now-blocked receiver (`pendingReceiveReply`) as the server-first reply
  object a later `Call` rendezvous links to; `none` clears any stale stash. -/
def endpointReceiveDual (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    : Kernel SeLe4n.ThreadId :=
  fun st =>
    match st.getObject? endpointId with
    | some (.endpoint ep) =>
        match ep.sendQ.head with
        | some _ =>
            -- WS-L1/L1-A: PopHead returns pre-dequeue TCB; read fields directly
            -- Note: senderTcb has stale queue links (WS-L1/L1-A); use st' for current state
            match endpointQueuePopHead endpointId false st with
            | .error e => .error e
            | .ok (sender, senderTcb, st') =>
                -- WS-ZA ZA4.7: the sender's message is read where it blocked holding
                -- it -- its saved registers and IPC buffer, its badge and grant right
                -- in its TCB (`blockedSenderMessage`).  The returned TCB is the
                -- pre-pop one; the pop changes only queue links, none of which the
                -- read uses.
                let (senderMsg, senderWasCall) :=
                  (some (blockedSenderMessage st' sender senderTcb), match senderTcb.ipcState with
                    | .blockedOnCall _ => true
                    | _ => false)
                -- AK1-D (I-M02 / MEDIUM): Atomic receiver (ipcState,
                -- pendingMessage) update. The `blockedThreadsPendingMessageConsistent`
                -- invariant requires any `.blockedOnReceive` /
                -- `.blockedOnNotification` thread to have `pendingMessage =
                -- none`. If the receiver entered this rendezvous path in a
                -- stale `.blockedOnReceive` state (a defensively-handled case
                -- that the kernel's `currentThreadIpcReady` invariant
                -- structurally excludes, but which we no longer need to
                -- rely on), writing `senderMsg` into `pendingMessage` while
                -- leaving the stale ipcState would violate the invariant.
                -- `storeTcbIpcStateAndMessage _ .ready senderMsg` atomically
                -- sets both fields, yielding a post-state where the receiver
                -- is `.ready` (ipcState is unconstrained by
                -- `blockedThreadsPendingMessageConsistent`). Fail-closed by
                -- construction.
                -- seL4 `receiveIPC`: a dequeued caller is linked to the reply only
                -- when its cap grants (`canGrant || canGrantReply`) and the receive
                -- supplied a reply object; otherwise it is left Inactive, unwoken.
                if senderWasCall then
                  if (senderTcb.ipcCanGrant || senderTcb.ipcCanGrantReply) && replyId.isSome then
                    -- Call path: sender transitions to blockedOnReply, NOT ready
                    match storeTcbIpcStateAndMessage st' sender
                        (.blockedOnReply endpointId (some receiver)) none with
                    | .error e => .error e
                    | .ok st'' =>
                        -- WS-SM SM6.D (#7.1 fold): link the dequeued caller (now
                        -- `.blockedOnReply`) to the server-supplied reply object in the
                        -- same transition.  The guard above makes `replyId` present.
                        match replyId with
                        | none => .error .replyCapInvalid
                        | some rid =>
                            match SystemState.linkCallerReply sender rid st'' with
                            | .error e => .error e
                            | .ok ((), stLinked) =>
                                -- AK1-D: Atomic (ipcState := .ready, pendingMessage := senderMsg).
                                -- WS-ZA ZA6.37: the caller now waits on the receiver, so it
                                -- joins the receiver's reply-waiter queue, as the per-core
                                -- receive links it (`linkReplyWaiter`).
                                match storeTcbIpcStateAndMessage stLinked receiver .ready senderMsg with
                                | .ok st''' => .ok (sender, st'''.linkReplyWaiter sender receiver)
                                | .error e => .error e
                  else
                    match storeTcbIpcStateAndMessage st' sender .ready none with
                    | .error e => .error e
                    | .ok st'' =>
                        match storeTcbIpcStateAndMessage
                            (st''.updateTcb sender (TCB.inactiveAfterCall true))
                            receiver .ready senderMsg with
                        | .ok st4 => .ok (sender, st4)
                        | .error e => .error e
                else
                  -- Send path: sender transitions to ready as before
                  match storeTcbIpcStateAndMessage st' sender .ready none with
                  | .error e => .error e
                  | .ok st'' =>
                      let st''' := ensureRunnable st'' sender
                      -- AK1-D: Atomic (ipcState := .ready, pendingMessage := senderMsg).
                      match storeTcbIpcStateAndMessage st''' receiver .ready senderMsg with
                      | .ok st4 => .ok (sender, st4)
                      | .error e => .error e
        | none =>
            -- AI4-A (M-01): Clean up stale donated SchedContext from a
            -- prior unanswered call before blocking on receive.
            -- AK1-A (I-H01): Use `cleanupPreReceiveDonationChecked` so that
            -- a `returnDonatedSchedContext` failure propagates as a kernel
            -- error rather than being silently absorbed. Under
            -- `ipcInvariantFull` the `.error` branch is unreachable — see
            -- `cleanupPreReceiveDonationChecked_never_errors_under_ipcInvariantFull`.
            -- AK1-D (I-M02): After cleanup, also update receiver's ipcState
            -- is handled below via `storeTcbIpcState` (no-sender branch).
            match cleanupPreReceiveDonationChecked st receiver with
            | .error e => .error e
            | .ok stClean =>
              match endpointQueueEnqueue endpointId true receiver stClean with
              | .error e => .error e
              | .ok st' =>
                  -- PR #873 round 11: clear `pendingMessage` **atomically** with the
                  -- block.  A receiver that already collected a message stays
                  -- `.ready` holding it, and blocking without the clear carried that
                  -- stale message into `.blockedOnReceive` -- violating
                  -- `blockedThreadsPendingMessageConsistent`, whose whole point is that
                  -- a wake path may overwrite `pendingMessage` without losing data, and
                  -- leaving the body of a consumed message readable on a parked thread.
                  -- It also made the receive's preservation theorem depend on an
                  -- `hReceiverMsg` hypothesis nothing established.  Same AK1-D atomic
                  -- store the rendezvous branch uses.
                  match storeTcbIpcStateAndMessage st' receiver (.blockedOnReceive endpointId) none with
                  | .error e => .error e
                  | .ok st'' =>
                      -- WS-SM SM6.D (#7.1 fold): server-first stash — record the
                      -- server-supplied reply object on the now-`.blockedOnReceive`
                      -- receiver so a later `Call` rendezvous links to it.  `none`
                      -- (a plain receive) clears any stale stash from a prior
                      -- server-first receive that woke via `Send`/was cancelled.
                      match st''.getTcb? receiver with
                      | none => .ok (receiver, removeRunnable st'' receiver)
                      | some rTcb =>
                          -- WS-SM SM6.D (PR #827 review #6): reject an invalid stashed reply
                          -- id *before* the store — `some rid` must name a present, free,
                          -- not-already-stashed Reply (mirrors the API-side `resolveRecvReplyId`
                          -- check; `none` clears the stash and is always valid).  Without this
                          -- a below-API caller could strand the now-`.blockedOnReceive` receiver
                          -- on a stash that violates `pendingReceiveReplyWellFormed`, which a
                          -- later `Call` rendezvous then fails closed on.
                          -- PR #827 review #7: validate against the *input* state `st`, not the
                          -- post-block `st''`.  After the `storeTcbIpcState` above marks the
                          -- receiver `.blockedOnReceive`, the receiver's own (possibly stale)
                          -- `pendingReceiveReply` would read as an active reservation in
                          -- `replyIsStashed`, falsely rejecting a receiver that legitimately
                          -- re-stashes its *own* reply object (same `rid`).  `cleanup`/`enqueue`
                          -- touch neither the Reply at `rid` nor any other thread's block-state,
                          -- so `replyStashValid st` equals the post-block check except for that
                          -- self-reservation artefact (the receiver is not `.blockedOnReceive`
                          -- in the input).
                          if st.replyStashValid replyId then
                            -- The reply records its stasher first (`receiveIPC`'s
                            -- `reply->replyTCB = thread`), then the receiver stashes it.
                            match storeObject receiver.toObjId
                                (.tcb { rTcb with pendingReceiveReplyCode := SeLe4n.ReplyId.optCode replyId })
                                (st''.recordReplyStasher (SeLe4n.ReplyId.optCode replyId) receiver) with
                            | .error e => .error e
                            | .ok ((), stStashed) =>
                                .ok (receiver, removeRunnable stStashed receiver)
                          else .error .replyCapInvalid
    | some _ => .error (.invalidCapability 0)
    | none => .error .objectNotFound

-- ============================================================================
-- WS-E4/M-12: Reply operations for bidirectional IPC
-- ============================================================================

/-- WS-F1/WS-E4/M-12: Call operation — send then block for reply, with message transfer.

If a receiver is queued: handshake with receiver (deliver the caller's message, read from
its frame as `endpointSendDual` reads it), then block caller for reply.
WS-H1/M-02: The caller's `blockedOnReply` records the receiver's ThreadId as `replyTarget`.
The block for reply happens only when the call links the receiver's stashed reply
object (seL4 `sendIPC`, `do_call`, `reply != NULL && (canGrant || canGrantReply)`,
`callRendezvousLinks`); a call that links none delivers its message as a send's,
drops the receiver's stash and leaves the caller `Inactive` with no reply.
If no receiver queued: enqueue caller as sender; its words stay in its frame.
WS-H1/C-01: The caller is enqueued with `blockedOnCall` (not `blockedOnSend`) so that
when a receiver later dequeues, the caller transitions to `blockedOnReply` instead of `.ready`.

**S4-M: Timeout semantics.** seL4's `Call` operation provides no caller-side
timeout mechanism. Once a caller enters `blockedOnCall` (or subsequently
`blockedOnReply`), it remains blocked indefinitely until a server thread
executes `Reply` or `ReplyRecv` targeting this caller. This matches seL4's
design: timeout monitoring and recovery are the responsibility of the
scheduler and fault handler, not the IPC subsystem.

A misbehaving or crashed server can cause the caller to block forever. In
production seL4 deployments, this is mitigated by:
1. A watchdog/monitor thread that tracks call durations and faults
   unresponsive servers.
2. The fault handler endpoint (the capability in `TCB.faultHandlerSlot`) which receives fault
   messages when threads are destroyed while blocked.
3. Domain scheduling, which bounds the time any domain (and its threads)
   can run before preemption.

The abstract model faithfully captures this: there is no timeout parameter
to `endpointCall` and no automatic unblocking mechanism. -/
def endpointCall (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload) : Kernel Unit :=
  fun st =>
    -- WS-H12d/A-09: Enforce message payload bounds at send boundary
    match st.getObject? endpointId with
    | some (.endpoint ep) =>
        match ep.receiveQ.head with
        | some r =>
          -- seL4 `sendIPC` (`do_call`): the call is linked to the receiver's reply
          -- object only when the receiver stashed one and the capability grants
          -- (`canGrant || canGrantReply`); otherwise the message is delivered as a
          -- send's and the caller is left `Inactive`, off the run queue, with no
          -- reply (`callRendezvousLinks`, as the per-core call decides it).
          if callRendezvousLinks st r payload then
            -- WS-L1/L1-A: PopHead now returns (ThreadId × TCB × SystemState)
            -- Note: _tcb has stale queue links (WS-L1/L1-A); use st' for current state
            match endpointQueuePopHead endpointId true st with
            | .error e => .error e
            | .ok (receiver, _tcb, st') =>
                -- WS-F1: Transfer message to receiver and unblock
                -- WS-ZA ZA4.7: the words are read from the caller's frame, where
                -- the receive that takes a blocked caller reads them.
                match storeTcbIpcStateAndMessage st' receiver .ready
                    (some (sendPayloadMessage st caller payload)) with
                | .error e => .error e
                | .ok st'' =>
                    let st''' := ensureRunnable st'' receiver
                    -- WS-H1/M-02: Caller blocks waiting for reply; record receiver as replyTarget
                    -- AK1-C (I-M01 / MEDIUM): Atomically clear caller's
                    -- `pendingMessage` when transitioning to `.blockedOnReply`.
                    -- Without this, a caller entering `endpointCall` with a
                    -- stale `pendingMessage := some _` (e.g., from a prior
                    -- unanswered operation) would retain it through the
                    -- blocking transition, violating fail-closed semantics.
                    -- Uses `storeTcbIpcStateAndMessage _ _ none` to set both
                    -- `ipcState` and `pendingMessage` in a single store.
                    match storeTcbIpcStateAndMessage st''' caller
                        (.blockedOnReply endpointId (some receiver)) none with
                    | .error e => .error e
                    | .ok st4 =>
                        -- WS-SM SM6.D (#7.3 fold): link the caller to the Reply object
                        -- the woken server stashed on its server-first `Recv` and clear
                        -- the stash, atomically (formerly the separate
                        -- `linkServerFirstCaller` dispatch step).  Fails closed when the
                        -- server provided no reply object.
                        -- WS-ZA ZA6.37: and joins the receiver's reply-waiter queue,
                        -- as the per-core call links it (`linkReplyWaiter`).
                        match SystemState.linkServerStashedReply caller receiver st4 with
                        | .error e => .error e
                        | .ok ((), st5) =>
                            .ok ((), (removeRunnable st5 caller).linkReplyWaiter caller receiver)
          else
            match endpointQueuePopHead endpointId true st with
            | .error e => .error e
            | .ok (receiver, _tcb, st') =>
                -- `storeTcbReceiveComplete` drops whatever the receiver stashed
                -- (seL4 `reply_unlink`), as the per-core call's no-link arm does;
                -- the caller keeps `.ready` in IPC, queued nowhere: `Inactive`.
                match storeTcbReceiveComplete st' receiver
                    (some (sendPayloadMessage st caller payload)) with
                | .error e => .error e
                | .ok st'' =>
                    -- The caller's TCB is asked for where the linking arm stores
                    -- it: a missing caller refuses here as it does there.
                    match lookupTcb st caller with
                    | none => .error .objectNotFound
                    | some _ =>
                    .ok ((), (removeRunnable (ensureRunnable st'' receiver) caller).updateTcb caller
                      (TCB.inactiveAfterCall payload.rewindsCaller))
        | none =>
            match endpointQueueEnqueue endpointId false caller st with
            | .error e => .error e
            | .ok st' =>
                -- WS-H1/C-01: mark as blockedOnCall (not blockedOnSend), holding its
                -- message as a blocked sender does (WS-ZA ZA4.7)
                match storeTcbIpcStateAndMessage st' caller (.blockedOnCall endpointId) none with
                | .error e => .error e
                | .ok st'' =>
                    .ok ((), recordSendCap (removeRunnable st'' caller) caller payload.badge
                      payload.grant payload.grantReply)
    | some _ => .error (.invalidCapability 0)
    | none => .error .objectNotFound

/-- WS-F1/WS-E4/M-12: Reply to a thread blocked on reply, with message transfer.

Unblocks the target thread by setting its IPC state to ready, delivers the reply
`msg` into the target's TCB, and adds it to the runnable queue.
Fails if the target is not in blockedOnReply state.
WS-H1/M-02: Validates the `replier` matches the `replyTarget` recorded in the
target's `blockedOnReply` state. If `replyTarget` is `some serverId` and
`replier ≠ serverId`, the operation fails with `replyCapInvalid`, preventing
confused-deputy attacks where unauthorized threads reply to blocked callers.

WS-SM SM6.D (PR #827 review #3 fold): a delivered reply now **consumes** the
answered caller↔Reply link atomically — after the `.ready` store the transition
takes the answered frame off its reply stack and then clears `reply.caller` and
the target's `replyObject` (`removeCallerReplyFrame`, WS-RM `v0.35.6`),
keyed on the caller's own forward link (`tcb.replyObject`; a no-op when
unlinked).  A *direct* below-API reply therefore establishes
`replyCallerLinkageReciprocal` internally and the Reply object is single-use
end-to-end; the former separate dispatch-layer consume is gone.
`removeCallerReplyFrame` is total (`removeCallerReplyFrame_isOk`) — both its
legs are — so the folded transition's error surface is exactly the delivery
leg's. -/
def endpointReply (replier : SeLe4n.ThreadId) (target : SeLe4n.ThreadId)
    (msg : IpcMessage) : Kernel Unit :=
  fun st =>
    -- WS-H12d/A-09: Enforce message payload bounds at send boundary
    if msg.registers.size > maxMessageRegisters then .error .ipcMessageTooLarge
    else
    match lookupTcb st target with
    | none => .error .objectNotFound
    | some tcb =>
        match tcb.ipcState with
        | .blockedOnReply _ replyTarget =>
            -- WS-H1/M-02: Validate replier is the authorized server.  The
            -- gate is a deliberate hardening over seL4-MCS, whose
            -- `doReplyTransfer` reads only the reply's `replyTCB`.
            -- WS-ZA ZA6.34: a caller recording no server (`replyTarget =
            -- none`) is one whose server's finalisation forgot it, and the
            -- reply's holder answers it as seL4 does.  AK1-B (I-H02) had
            -- failed this arm closed while `none` was assumed unreachable;
            -- the server-finalise redesign makes it a reachable, defined
            -- state, so it is delivered rather than refused.
              if replyTarget.all (replier == ·) then
                -- WS-L1/L1-B: Use _fromTcb to avoid redundant lookupTcb on same state
                match storeTcbIpcStateAndMessage_fromTcb st target tcb .ready (some msg) with
                | .error e => .error e
                | .ok st' =>
                    -- WS-SM SM6.D (PR #827 #3 fold): tear down the answered
                    -- caller↔Reply link atomically with the delivery
                    -- (single-use, seL4-MCS).  The caller was woken `.ready`
                    -- above, so clearing its `replyObject` preserves the
                    -- `blockedOnReply ⇒ replyObject` clause.
                    -- **WS-RM (`v0.35.6`)**: and the answered frame comes off its
                    -- reply stack first (`removeCallerReplyFrame`, seL4's
                    -- `reply_remove`) — the same step the cross-core spine runs,
                    -- and the identity wherever the answered frame is a head.
                    -- WS-ZA ZA6.37: and the answered caller leaves its server's
                    -- reply-waiter queue, as the per-core reply unlinks it
                    -- (`unlinkReplyWaiterOpt`).
                    match tcb.replyObject with
                    | some rid =>
                        match removeCallerReplyFrame target rid (ensureRunnable st' target) with
                        | .error e => .error e
                        | .ok ((), st'') => .ok ((), st''.unlinkReplyWaiterOpt target replyTarget)
                    | none => .ok ((), (ensureRunnable st' target).unlinkReplyWaiterOpt target replyTarget)
              else .error .replyCapInvalid
        | _ => .error .replyCapInvalid

/-- The reply's frame-removal leg followed by the reply-waiter unlink: a
successful step factors through a successful `removeCallerReplyFrame`. -/
theorem removeCallerReplyFrame_unlink_ok {target : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId}
    {s? : Option SeLe4n.ThreadId} {st st' : SystemState}
    (h : (match removeCallerReplyFrame target rid st with
      | .error e => .error e
      | .ok ((), st'') => .ok ((), st''.unlinkReplyWaiterOpt target s?)) =
        (.ok ((), st') : Except KernelError (Unit × SystemState))) :
    ∃ st'', removeCallerReplyFrame target rid st = .ok ((), st'') ∧
      st' = st''.unlinkReplyWaiterOpt target s? := by
  cases hR : removeCallerReplyFrame target rid st with
  | error e => simp [hR] at h
  | ok p =>
    obtain ⟨⟨⟩, st''⟩ := p
    simp only [hR, Except.ok.injEq, Prod.mk.injEq, true_and] at h
    exact ⟨st'', rfl, h.symm⟩

/-- The reply's delivery leg followed by the reply-waiter unlink: a successful
step factors through a successful delivery (the frame removal when the caller
holds a Reply, the identity otherwise). -/
theorem replyDelivery_unlink_ok {target : SeLe4n.ThreadId} {ro : Option SeLe4n.ReplyId}
    {s? : Option SeLe4n.ThreadId} {st st' : SystemState}
    (h : (match ro with
      | some rid =>
          match removeCallerReplyFrame target rid st with
          | .error e => .error e
          | .ok ((), st'') => .ok ((), st''.unlinkReplyWaiterOpt target s?)
      | none => .ok ((), st.unlinkReplyWaiterOpt target s?)) =
        (.ok ((), st') : Except KernelError (Unit × SystemState))) :
    ∃ st'', (match ro with
        | some rid => removeCallerReplyFrame target rid st
        | none => .ok ((), st)) = .ok ((), st'') ∧
      st' = st''.unlinkReplyWaiterOpt target s? := by
  cases ro with
  | none =>
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
    exact ⟨st, rfl, h.symm⟩
  | some rid => exact removeCallerReplyFrame_unlink_ok h

/-- WS-H12a: endpointReplyRecv now uses endpointReceiveDual instead of legacy
endpointAwaitReceive. After completing the reply, the receiver enters the
dual-queue receive path: if a sender is already waiting, an immediate
rendezvous occurs; otherwise the receiver enqueues on receiveQ.

WS-SM SM6.D (PR #827 review #3 fold): the reply leg consumes the answered
caller↔Reply link atomically (see `endpointReply`), so the prior Reply object is
freed *before* the receive leg runs — a server-supplied `replyId` naming the
same object re-links it to the next caller (one-object reuse). -/
def endpointReplyRecv
    (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId)
    (replyTarget : SeLe4n.ThreadId)
    (msg : IpcMessage)
    -- WS-SM SM6.D (#7.1 fold): the reply object the server supplies for the
    -- *next* caller on the receive leg (seL4-MCS `ReplyRecv` provides a fresh
    -- reply object); threaded into the folded `endpointReceiveDual` so a Call
    -- rendezvous on the receive leg links atomically.  `none` = no reply object.
    (replyId : Option SeLe4n.ReplyId) : Kernel Unit :=
  fun st =>
    -- WS-H12d/A-09: Enforce message payload bounds at send boundary
    if msg.registers.size > maxMessageRegisters then .error .ipcMessageTooLarge
    else
    match lookupTcb st replyTarget with
    | none => .error .objectNotFound
    | some tcb =>
        match tcb.ipcState with
        | .blockedOnReply _ expectedReplier =>
            -- WS-H1/M-02: Validate receiver is the authorized replier,
            -- symmetric to `endpointReply`: a caller recording no server
            -- (WS-ZA ZA6.34, its server finalised) is answered as seL4-MCS's
            -- `doReplyTransfer` answers it.
              if expectedReplier.all (receiver == ·) then
                -- WS-L1/L1-B: Use _fromTcb to avoid redundant lookupTcb on same state
                match storeTcbIpcStateAndMessage_fromTcb st replyTarget tcb .ready (some msg) with
                | .error e => .error e
                | .ok st' =>
                    let st'' := ensureRunnable st' replyTarget
                    -- WS-SM SM6.D (PR #827 #3 fold): the reply leg tears down the
                    -- answered caller↔Reply link atomically (single-use), keyed on
                    -- the caller's own `replyObject` (no-op when unlinked) —
                    -- freeing the prior Reply *before* the receive leg so a
                    -- server-supplied `replyId` naming the same object passes the
                    -- stash/link admission (faithful seL4-MCS one-object reuse).
                    -- **WS-RM (`v0.35.6`)**: and the frame comes off its stack
                    -- first, which is also what makes the freed Reply linkable
                    -- again — `Reply.isFree` reads both links, so a frame still
                    -- named from above could not be reused even once consumed.
                    match (match tcb.replyObject with
                        | some rid => removeCallerReplyFrame replyTarget rid st''
                        | none => .ok ((), st'')) with
                    | .error e => .error e
                    | .ok ((), st3) =>
                        -- WS-H12a: Full dual-queue receive path after reply
                        -- WS-SM SM6.D (#7.1 fold): the receive leg threads the
                        -- server-supplied reply object for the next caller.
                        -- WS-ZA ZA6.37: the answered caller leaves its server's
                        -- reply-waiter queue first, as `endpointReply` unlinks it.
                        match endpointReceiveDual endpointId receiver replyId
                            (st3.unlinkReplyWaiterOpt replyTarget expectedReplier) with
                        | .error e => .error e
                        | .ok (_, st4) => .ok ((), st4)
              else .error .replyCapInvalid
        | _ => .error .replyCapInvalid


-- ============================================================================
-- AJ1-B (M-04): blockedOnReply replyTarget unreachability documentation
-- ============================================================================

-- AJ1-B (M-04): `blockedOnReplyHasTarget` predicate is now defined in
-- `IPC/Invariant/Defs.lean` and integrated as the 16th conjunct of
-- `ipcInvariantFull`. See Defs.lean for the formal definition.
--
-- The invariant holds because ALL production paths that create `blockedOnReply`
-- set an explicit `replyTarget`:
-- - `endpointCall` (line 1737): `.blockedOnReply endpointId (some receiver)`
-- - `endpointReceiveDual` call path (line 1655): `.blockedOnReply endpointId (some receiver)`

-- AJ1-C (M-02): Pre-send receiver linking. The theorem
-- `endpointQueuePopHead_returns_head` (IPC/Invariant/Defs.lean) proves that
-- `endpointQueuePopHead` dequeues the queue head, linking the pre-inspected
-- receiver in `endpointCallCrossCoreDispatch` (the live `.call` arm; the note
-- named the single-core `endpointCallWithDonation` until `v0.35.192` deleted it)
-- and `endpointSendDualWithCaps` to the thread actually dequeued by the
-- underlying call.

-- ============================================================================
-- WS-L3/L3-D: Tail consistency theorems for endpointQueueRemoveDual
-- ============================================================================

/-- **WS-RR RR8.4**: the dual removal writes `queueRemoveBoundary` at the
endpoint — the relation that pins it to the one definition of what a removal
writes to a queue's boundaries, shared with `endpointQueueRemove`.

This replaces WS-L3's `endpointQueueRemoveDual_preserves_tail_of_nonTail` and
`endpointQueueRemoveDual_tail_update`, which split on the removed thread's
`queueNext` and described the *inferred* tail this cut retires — the second of
them stating it as "the new tail is what `pprev` says", which is true only where
the removed thread is the tail and so needed OD1.3's connectivity fact.  Neither
had a consumer anywhere in the tree: they were the specification of an inference,
and the inference is gone.  One
hypothesis-free statement about the whole queue subsumes both, and it is what
makes a fourth removal impossible to spell differently. -/
theorem endpointQueueRemoveDual_writes_queueRemoveBoundary
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) (ep : Endpoint) (tcbR : TCB)
    (hObj : st.objects[endpointId]? = some (.endpoint ep))
    (hTcb : lookupTcb st tid = some tcbR)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st')) :
    ∃ ep', st'.objects[endpointId]? = some (.endpoint ep') ∧
      (if isReceiveQ then ep'.receiveQ else ep'.sendQ) =
        queueRemoveBoundary (if isReceiveQ then ep.receiveQ else ep.sendQ) tid tcbR := by
  have hNeTidEp : endpointId ≠ tid.toObjId :=
    fun h => by rw [h] at hObj; rw [lookupTcb_some_objects st tid tcbR hTcb] at hObj; cases hObj
  unfold endpointQueueRemoveDual dualQueueRemovalEnabled dualQueueRemovalGuard SystemState.getObject? at hStep; revert hStep
  rw [hObj]; simp only []
  rw [hTcb]; simp only []
  cases hPPrev : tcbR.queuePPrev with
  | none => simp
  | some pprev =>
    simp only []
    generalize hQ : (if isReceiveQ then ep.receiveQ else ep.sendQ) = q
    -- `v0.35.59`: `cases pprev` precedes the `split` -- see the sibling proofs
    -- above.  The collapsed `dualQueueRemovalEnabled` puts the guard's own
    -- `match pprev` inside the `if` condition, so `split` would take it first.
    cases pprev with
      | endpointHead =>
        simp only []
        split
        · simp
        · cases hStore1 : storeObject endpointId _ st with
          | error e => simp
          | ok pair1 =>
          simp only []
          have hInvS1 := storeObject_preserves_objects_invExt' st endpointId _ pair1 hObjInv hStore1
          cases hNext : tcbR.queueNext with
          | none =>
            simp only []
            cases hStore2 : storeObject endpointId _ pair1.2 with
            | error e => simp
            | ok pair2 =>
            simp only []; cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
            | error e => simp
            | ok st4 =>
              simp only [Except.ok.injEq, Prod.mk.injEq]
              intro ⟨_, hEq⟩; subst hEq
              have hInvS2 := storeObject_preserves_objects_invExt' pair1.2 endpointId _ pair2 hInvS1 hStore2
              rw [storeTcbQueueLinks_preserves_objects_ne _ _ tid _ _ _ endpointId hNeTidEp hInvS2 hFinal,
                  storeObject_objects_eq' pair1.2 endpointId _ pair2 hInvS1 hStore2]
              refine ⟨_, rfl, ?_⟩
              cases isReceiveQ <;> simp_all
          | some nextTid =>
            simp only []
            cases hLookupN : lookupTcb pair1.2 nextTid with
            | none => simp
            | some nextTcb =>
            simp only []; cases hLink : storeTcbQueueLinks pair1.2 nextTid _ _ nextTcb.queueNext with
            | error e => simp
            | ok st2 =>
            simp only []; cases hStore2 : storeObject endpointId _ st2 with
            | error e => simp
            | ok pair2 =>
            simp only []; cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
            | error e => simp
            | ok st4 =>
              simp only [Except.ok.injEq, Prod.mk.injEq]
              intro ⟨_, hEq⟩; subst hEq
              have hInvL := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid _ _ _ hInvS1 hLink
              have hInvS2 := storeObject_preserves_objects_invExt' st2 endpointId _ pair2 hInvL hStore2
              rw [storeTcbQueueLinks_preserves_objects_ne _ _ tid _ _ _ endpointId hNeTidEp hInvS2 hFinal,
                  storeObject_objects_eq' st2 endpointId _ pair2 hInvL hStore2]
              refine ⟨_, rfl, ?_⟩
              cases isReceiveQ <;> simp_all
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
            · cases hLink0 : storeTcbQueueLinks st prevTid prevTcb.queuePrev prevTcb.queuePPrev tcbR.queueNext with
              | error e => simp [hLink0] at heqAp
              | ok stPrev =>
              simp [hLink0] at heqAp; subst heqAp
              have hInvP := storeTcbQueueLinks_preserves_objects_invExt _ _ prevTid _ _ _ hObjInv hLink0
              cases hNext : tcbR.queueNext with
              | none =>
                simp only []
                cases hStore2 : storeObject endpointId _ stPrev with
                | error e => simp
                | ok pair2 =>
                dsimp only [hStore2]; cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                | error e => simp
                | ok st4 =>
                  simp only [Except.ok.injEq, Prod.mk.injEq]
                  intro ⟨_, hEq⟩; subst hEq
                  have hInvS2 := storeObject_preserves_objects_invExt' stPrev endpointId _ pair2 hInvP hStore2
                  rw [storeTcbQueueLinks_preserves_objects_ne _ _ tid _ _ _ endpointId hNeTidEp hInvS2 hFinal,
                      storeObject_objects_eq' stPrev endpointId _ pair2 hInvP hStore2]
                  refine ⟨_, rfl, ?_⟩
                  cases isReceiveQ <;> simp_all
              | some nextTid =>
                simp only []
                cases hLookupN : lookupTcb stPrev nextTid with
                | none => simp
                | some nextTcb =>
                simp only []; cases hLink1 : storeTcbQueueLinks stPrev nextTid _ _ nextTcb.queueNext with
                | error e => simp
                | ok st2 =>
                simp only []; cases hStore2 : storeObject endpointId _ st2 with
                | error e => simp
                | ok pair2 =>
                simp only []; cases hFinal : storeTcbQueueLinks pair2.2 tid none none none with
                | error e => simp
                | ok st4 =>
                  simp only [Except.ok.injEq, Prod.mk.injEq]
                  intro ⟨_, hEq⟩; subst hEq
                  have hInvL1 := storeTcbQueueLinks_preserves_objects_invExt _ _ nextTid _ _ _ hInvP hLink1
                  have hInvS2 := storeObject_preserves_objects_invExt' st2 endpointId _ pair2 hInvL1 hStore2
                  rw [storeTcbQueueLinks_preserves_objects_ne _ _ tid _ _ _ endpointId hNeTidEp hInvS2 hFinal,
                      storeObject_objects_eq' st2 endpointId _ pair2 hInvL1 hStore2]
                  refine ⟨_, rfl, ?_⟩
                  cases isReceiveQ <;> simp_all

-- ============================================================================
-- WS-L3/L3-A: Enqueue-dequeue round-trip theorems
-- ============================================================================

/-- WS-L3/L3-A1: After enqueue into an empty queue, the endpoint queue has
head = some tid and tail = some tid. -/
theorem endpointQueueEnqueue_empty_sets_head
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : SystemState)
    (ep : Endpoint)
    (hObj : st.objects[endpointId]? = some (.endpoint ep))
    (hEmptyTail : (if isReceiveQ then ep.receiveQ else ep.sendQ).tail = none)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    ∃ ep', st'.objects[endpointId]? = some (.endpoint ep') ∧
      (if isReceiveQ then ep'.receiveQ else ep'.sendQ).head = some tid ∧
      (if isReceiveQ then ep'.receiveQ else ep'.sendQ).tail = some tid := by
  unfold endpointQueueEnqueue SystemState.getObject? at hStep; revert hStep
  rw [hObj]; simp only []
  cases hLookup : lookupTcb st tid with
  | none => simp
  | some tcb =>
    simp only []
    split
    · simp
    · split
      · simp
      · generalize hQ : (if isReceiveQ then ep.receiveQ else ep.sendQ) = q
        rw [show q.tail = none from by rw [← hQ]; exact hEmptyTail]
        simp only []
        cases hStore : storeObject endpointId _ st with
        | error e => simp
        | ok pair =>
          simp only []
          cases hLink : storeTcbQueueLinks pair.2 tid none (some QueuePPrev.endpointHead) none with
          | error e => simp
          | ok st2 =>
            simp only [Except.ok.injEq]
            intro hEq; subst hEq
            have hNe : endpointId ≠ tid.toObjId := fun h => by
              rw [h] at hObj; rw [lookupTcb_some_objects st tid tcb hLookup] at hObj; cases hObj
            have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
            have hEpPost := storeTcbQueueLinks_preserves_objects_ne _ _ tid _ _ _ endpointId hNe hInv1 hLink
            rw [hEpPost, storeObject_objects_eq' st endpointId _ pair hObjInv hStore]
            refine ⟨_, rfl, ?_, ?_⟩ <;> cases isReceiveQ <;> simp_all

/-- IPC de-threading D4 Slice 2c: after `endpointQueueEnqueue`, the enqueued queue's **head** is either
the freshly-enqueued `tid` (queue was empty) or the unchanged old head (non-empty), and the *other*
queue's head is unchanged.  The endpoint is the only object whose queue-boundary fields the enqueue
rewrites (the subsequent `storeTcbQueueLinks` touch only TCB links).  The enqueue dual of
`endpointQueuePopHead_post_endpoint_queues`, supplying the new-head facts the `qHBC` enqueue keystone
needs. -/
theorem endpointQueueEnqueue_post_head_cases
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : SystemState) (ep : Endpoint)
    (hObj : st.objects[endpointId]? = some (.endpoint ep))
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    ∃ ep', st'.objects[endpointId]? = some (.endpoint ep') ∧
      ((if isReceiveQ then ep'.receiveQ else ep'.sendQ).head = some tid ∨
       (if isReceiveQ then ep'.receiveQ else ep'.sendQ).head
         = (if isReceiveQ then ep.receiveQ else ep.sendQ).head) ∧
      (if isReceiveQ then ep'.sendQ else ep'.receiveQ).head
        = (if isReceiveQ then ep.sendQ else ep.receiveQ).head := by
  unfold endpointQueueEnqueue SystemState.getObject? at hStep; revert hStep
  rw [hObj]; simp only []
  cases hLookup : lookupTcb st tid with
  | none => simp
  | some tcb =>
    simp only []
    have hNe : endpointId ≠ tid.toObjId := fun h => by
      rw [h] at hObj; rw [lookupTcb_some_objects st tid tcb hLookup] at hObj; cases hObj
    split
    · simp
    · split
      · simp
      · cases hTl : (if isReceiveQ then ep.receiveQ else ep.sendQ).tail with
        | none =>
          simp only []
          cases hStore : storeObject endpointId _ st with
          | error e => simp
          | ok pair =>
            simp only []
            cases hLink : storeTcbQueueLinks pair.2 tid none (some QueuePPrev.endpointHead) none with
            | error e => simp
            | ok st2 =>
              simp only [Except.ok.injEq]; intro hEq; subst hEq
              have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
              have hEpPost := storeTcbQueueLinks_preserves_objects_ne _ _ tid _ _ _ endpointId hNe hInv1 hLink
              rw [hEpPost, storeObject_objects_eq' st endpointId _ pair hObjInv hStore]
              refine ⟨_, rfl, Or.inl ?_, ?_⟩ <;> cases isReceiveQ <;> simp_all
        | some tailTid =>
          simp only []
          cases hLookupT : lookupTcb st tailTid with
          | none => simp
          | some tailTcb =>
            simp only []
            cases hStore : storeObject endpointId _ st with
            | error e => simp
            | ok pair =>
              simp only []
              cases hLink1 : storeTcbQueueLinks pair.2 tailTid tailTcb.queuePrev tailTcb.queuePPrev (some tid) with
              | error e => simp
              | ok st2 =>
                simp only []
                cases hLink2 : storeTcbQueueLinks st2 tid (some tailTid) (some (QueuePPrev.tcbNext tailTid)) none with
                | error e => simp
                | ok st3 =>
                  simp only [Except.ok.injEq]; intro hEq; subst hEq
                  have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
                  have hNeT : endpointId ≠ tailTid.toObjId := fun h => by
                    rw [h] at hObj; rw [lookupTcb_some_objects st tailTid tailTcb hLookupT] at hObj; cases hObj
                  have hInv2 := storeTcbQueueLinks_preserves_objects_invExt _ _ tailTid _ _ _ hInv1 hLink1
                  have hEp1 := storeTcbQueueLinks_preserves_objects_ne _ _ tailTid _ _ _ endpointId hNeT hInv1 hLink1
                  have hEp2 := storeTcbQueueLinks_preserves_objects_ne _ _ tid _ _ _ endpointId hNe hInv2 hLink2
                  rw [hEp2, hEp1, storeObject_objects_eq' st endpointId _ pair hObjInv hStore]
                  refine ⟨_, rfl, Or.inr ?_, ?_⟩ <;> cases isReceiveQ <;> simp_all

/-- WS-L3/L3-A2: After enqueue into an empty queue, the enqueued TCB has
queueNext = none (single-element queue). -/
theorem endpointQueueEnqueue_empty_queueNext_none
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : SystemState)
    (ep : Endpoint)
    (hObj : st.objects[endpointId]? = some (.endpoint ep))
    (hEmptyTail : (if isReceiveQ then ep.receiveQ else ep.sendQ).tail = none)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    ∃ tcb', st'.objects[tid.toObjId]? = some (.tcb tcb') ∧ tcb'.queueNext = none := by
  unfold endpointQueueEnqueue SystemState.getObject? at hStep; revert hStep
  rw [hObj]; simp only []
  cases hLookup : lookupTcb st tid with
  | none => simp
  | some tcb =>
    simp only []
    split
    · simp
    · split
      · simp
      · generalize hQ : (if isReceiveQ then ep.receiveQ else ep.sendQ) = q
        rw [show q.tail = none from by rw [← hQ]; exact hEmptyTail]
        simp only []
        cases hStore : storeObject endpointId _ st with
        | error e => simp
        | ok pair =>
          simp only []
          cases hLink : storeTcbQueueLinks pair.2 tid none (some QueuePPrev.endpointHead) none with
          | error e => simp
          | ok st2 =>
            simp only [Except.ok.injEq]
            intro hEq; subst hEq
            -- The store wrote tcbWithQueueLinks tcb none (some .endpointHead) none
            -- so the resulting TCB has queueNext = none by definition
            have hTcbForward := storeTcbQueueLinks_tcb_forward pair.2 st2 tid none
              (some QueuePPrev.endpointHead) none
            -- We need: the TCB at tid.toObjId has queueNext = none
            -- lookupTcb succeeded during enqueue, so tid exists in pair.2
            have hNe : endpointId ≠ tid.toObjId := fun h => by
              rw [h] at hObj; rw [lookupTcb_some_objects st tid tcb hLookup] at hObj; cases hObj
            have hInv1 := storeObject_preserves_objects_invExt' st endpointId _ pair hObjInv hStore
            have hTcbInPair : ∃ tcbP, pair.2.objects[tid.toObjId]? = some (.tcb tcbP) := by
              rw [storeObject_objects_ne _ _ endpointId tid.toObjId _ hNe.symm hObjInv hStore]
              exact ⟨tcb, lookupTcb_some_objects st tid tcb hLookup⟩
            obtain ⟨tcbP, hTcbP⟩ := hTcbInPair
            obtain ⟨tcb'', hTcb''⟩ := hTcbForward tid.toObjId tcbP hInv1 hLink hTcbP
            -- tcb'' is tcbWithQueueLinks tcbP none (some .endpointHead) none
            -- Its queueNext is none by definition of tcbWithQueueLinks
            -- But we need to extract queueNext = none. Let's unfold.
            unfold storeTcbQueueLinks modifyTcb at hLink
            cases hLookup2 : lookupTcb pair.2 tid with
            | none => simp [hLookup2] at hLink
            | some tcb2 =>
              rw [hLookup2] at hLink; simp only at hLink
              cases hStore2 : storeObject tid.toObjId (.tcb (tcbWithQueueLinks tcb2 none (some QueuePPrev.endpointHead) none)) pair.2 with
              | error e => rw [hStore2] at hLink; simp at hLink
              | ok pair2 =>
                rw [hStore2] at hLink
                have hEq2 := Except.ok.inj hLink; subst hEq2
                rw [storeObject_objects_eq _ _ tid.toObjId _ hInv1 hStore2]
                exact ⟨_, rfl, rfl⟩


/-- Helper: If `endpointQueueEnqueue` succeeds with tid, then tid is not reserved. -/
private theorem tid_not_reserved_of_enqueue
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : SystemState)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    ¬tid.isReserved := by
  unfold endpointQueueEnqueue SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hLookup : lookupTcb st tid with
      | none => simp [hLookup] at hStep
      | some tcb =>
        unfold lookupTcb SystemState.getTcb? at hLookup
        cases hRes : tid.isReserved with
        | false => simp
        | true => simp [hRes] at hLookup


/-- WS-L3/L3-A3: Composed round-trip theorem: if a thread is enqueued into an
empty queue and then popHead is called on the same queue, popHead succeeds
returning the same thread. -/
theorem endpointQueueEnqueue_then_popHead_succeeds
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : SystemState) (ep : Endpoint)
    (hObj : st.objects[endpointId]? = some (.endpoint ep))
    (hEmptyTail : (if isReceiveQ then ep.receiveQ else ep.sendQ).tail = none)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    ∃ tcb'' st'', endpointQueuePopHead endpointId isReceiveQ st' = .ok (tid, tcb'', st'') := by
  obtain ⟨ep', hEp', hHead', _⟩ := endpointQueueEnqueue_empty_sets_head
    endpointId isReceiveQ tid st st' ep hObj hEmptyTail hObjInv hStep
  obtain ⟨tcb', hTcb', hNextNone⟩ := endpointQueueEnqueue_empty_queueNext_none
    endpointId isReceiveQ tid st st' ep hObj hEmptyTail hObjInv hStep
  have hNotReserved := tid_not_reserved_of_enqueue endpointId isReceiveQ tid st st' hStep
  have hLookup' := lookupTcb_of_objects_of_not_reserved st' tid tcb' hTcb' hNotReserved
  have hNe : tid.toObjId ≠ endpointId := fun h => by
    rw [h] at hTcb'; rw [hEp'] at hTcb'; cases hTcb'
  -- Unfold endpointQueuePopHead and step through computationally
  unfold endpointQueuePopHead SystemState.getObject?
  -- Step 1: endpoint lookup → ep'
  rw [hEp']
  -- Step 2: queue head → some tid
  -- After match reduces, q = if isReceiveQ then ep'.receiveQ else ep'.sendQ
  -- and hHead' tells us q.head = some tid
  simp only [hHead']
  -- Step 3: lookupTcb → some tcb'
  rw [hLookup']
  -- Step 4: queueNext = none, so q' = {}, single element path
  simp only [hNextNone]
  -- Step 5: storeObject always succeeds
  -- The ep constructed in popHead: if isReceiveQ then (ep'.withReceiveQ {})
  --                                 else (ep'.withSendQ {})
  -- storeObject endpointId (.endpoint ...) st' produces some ((), st1)
  have hObjInv' := endpointQueueEnqueue_preserves_objects_invExt endpointId isReceiveQ tid st st' hObjInv hStep
  cases hStoreEp : storeObject endpointId _ st' with
  | error e => exfalso; unfold storeObject at hStoreEp; cases hStoreEp
  | ok pair =>
    obtain ⟨u, st1⟩ := pair
    -- Step 6: since next = none, st2Result = .ok st1 (no next TCB update)
    -- storeTcbQueueLinks needs lookupTcb st1 tid to succeed
    -- TCB survives because tid.toObjId ≠ endpointId
    have hStoreEp' : storeObject endpointId _ st' = .ok (u, st1) := hStoreEp
    have hTcbSt1 : st1.objects[tid.toObjId]? = some (.tcb tcb') := by
      rw [storeObject_objects_ne' st' endpointId tid.toObjId _ (u, st1) hNe hObjInv' hStoreEp']
      exact hTcb'
    have hLookupSt1 := lookupTcb_of_objects_of_not_reserved st1 tid tcb' hTcbSt1 hNotReserved
    -- Step 7: storeTcbQueueLinks succeeds
    -- Reduce the match on Except.ok to expose storeTcbQueueLinks body
    simp only []
    -- Inline storeTcbQueueLinks: lookupTcb succeeds, storeObject always ok
    unfold storeTcbQueueLinks modifyTcb
    rw [hLookupSt1]; simp only []
    -- Now match on storeObject result
    cases hStore2 : storeObject tid.toObjId _ st1 with
    | error e => exfalso; unfold storeObject at hStore2; cases hStore2
    | ok pair2 =>
      obtain ⟨_, st2⟩ := pair2
      simp only []
      exact ⟨tcb', st2, rfl⟩

-- ============================================================================
-- Z6-K/M: Transport lemmas for endpointQueueRemove
-- ============================================================================

-- WS-OD OD1.2: `endpointQueueRemove_scheduler_eq` moved to
-- `SeLe4n/Kernel/IPC/DualQueue/Core.lean`, beside the definition it is
-- about, so `Timeout.lean` can reach it without importing this module.
-- One proof, one home; do not restate it here.

/-- Z6-K: endpointQueueRemove does not modify the CDT. -/
theorem endpointQueueRemove_cdt_eq
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : SystemState)
    (hStep : endpointQueueRemove endpointId isReceiveQ tid st = .ok st') :
    st'.cdt = st.cdt := by
  unfold endpointQueueRemove SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
      simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hTcb : lookupTcb st tid with
      | none => simp [hTcb] at hStep
      | some tcb =>
        simp only [hTcb] at hStep
        simp only [Except.ok.injEq] at hStep
        rw [← hStep]

/-- Z6-K: endpointQueueRemove does not modify the lifecycle state. -/
theorem endpointQueueRemove_lifecycle_eq
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (tid : SeLe4n.ThreadId) (st st' : SystemState)
    (hStep : endpointQueueRemove endpointId isReceiveQ tid st = .ok st') :
    st'.lifecycle = st.lifecycle := by
  unfold endpointQueueRemove SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
      simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hTcb : lookupTcb st tid with
      | none => simp [hTcb] at hStep
      | some tcb =>
        simp only [hTcb] at hStep
        simp only [Except.ok.injEq] at hStep
        rw [← hStep]

end SeLe4n.Kernel
