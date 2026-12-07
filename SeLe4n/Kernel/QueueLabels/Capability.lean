-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.QueueLabels.Timer
import SeLe4n.Kernel.KernelRecords.Dispatch

/-! # The capability-only arms keep the endpoint waiters

WS-SX SX11.2 (D38).  The arms the capability table routes write capabilities,
address spaces, contexts and thread records, and none of them blocks a thread
on an endpoint.  Most are records' frames (`QueueLabelsFrame.of_frame`);
the rest write objects that are no thread (a VSpace root, a page table, an
untyped, a CNode), store a fresh thread `.ready` in IPC (the carve), or retire
objects (the delete chain), and every thread after each of them was the same
thread before it (`EndpointWaitersShrink.of_tcb_back`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

namespace EndpointWaitersShrink

/-- **A step after which every thread is one it was before.** -/
theorem of_tcb_back {st st' : SystemState}
    (h : ∀ (k : SeLe4n.ObjId) (t : TCB), st'.objects[k]? = some (.tcb t) →
      st.objects[k]? = some (.tcb t)) : EndpointWaitersShrink st st' := fun _ t' _ hT hW =>
  ⟨t', (SystemState.getTcb?_eq_some_iff _ _ _).mpr
    (h _ _ ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT)), hW⟩

/-- A write of VSpace roots and page-table entries alone. -/
theorem of_vspaceObjectOnlyWrite {st st' : SystemState} (h : vspaceObjectOnlyWrite st st') :
    EndpointWaitersShrink st st' :=
  of_tcb_back fun k t hT => by
    rcases h k with e | ⟨-, r', hr'⟩ | ⟨_, _, -, hr', -⟩
    · rw [← e]; exact hT
    · rw [hr'] at hT; cases hT
    · rw [hr'] at hT; cases hT

/-- WS-SX SX53.2 part 8: a write of VSpace roots and ASID pools alone. -/
theorem of_addressSpaceOnlyWrite {st st' : SystemState} (h : addressSpaceOnlyWrite st st') :
    EndpointWaitersShrink st st' :=
  of_tcb_back fun k t hT => by
    rcases h k with e | ⟨-, r', hr'⟩ | ⟨-, p', hp'⟩
    · rw [← e]; exact hT
    · rw [hr'] at hT; cases hT
    · rw [hp'] at hT; cases hT

end EndpointWaitersShrink

namespace NtfnLabelsKept

/-- **A step after which every thread and every notification is one it was
before.** -/
theorem of_back {st st' : SystemState}
    (h : ∀ (k : SeLe4n.ObjId) (o : KernelObject), st'.objects[k]? = some o →
      (∃ t, o = .tcb t) ∨ (∃ n, o = .notification n) → st.objects[k]? = some o) :
    NtfnLabelsKept st st' := fun _ H k o hO => by
  cases o with
  | tcb t => exact H k _ (h k _ hO (.inl ⟨t, rfl⟩))
  | notification n => exact H k _ (h k _ hO (.inr ⟨n, rfl⟩))
  | _ => trivial

/-- A write of VSpace roots and page-table entries alone. -/
theorem of_vspaceObjectOnlyWrite {st st' : SystemState} (h : vspaceObjectOnlyWrite st st') :
    NtfnLabelsKept st st' :=
  of_back fun k o hO hK => by
    rcases h k with e | ⟨-, r', hr'⟩ | ⟨_, _, -, hr', -⟩
    · rw [← e]; exact hO
    · rw [hr'] at hO; cases hO; rcases hK with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    · rw [hr'] at hO; cases hO; rcases hK with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e

/-- WS-SX SX53.2 part 8: a write of VSpace roots and ASID pools alone. -/
theorem of_addressSpaceOnlyWrite {st st' : SystemState} (h : addressSpaceOnlyWrite st st') :
    NtfnLabelsKept st st' :=
  of_back fun k o hO hK => by
    rcases h k with e | ⟨-, r', hr'⟩ | ⟨-, p', hp'⟩
    · rw [← e]; exact hO
    · rw [hr'] at hO; cases hO; rcases hK with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    · rw [hp'] at hO; cases hO; rcases hK with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e

/-- **A store of an object whose share holds under every labelling.** -/
theorem storeObject {st st' : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hInv : st.objects.invExt) (h : SeLe4n.Model.storeObject k o st = .ok ((), st'))
    (hNo : ∀ ctx, notificationEntryLabelsAgree ctx k o) : NtfnLabelsKept st st' :=
  fun ctx H => notificationLabelsAgree.storeObject hInv h H (hNo ctx)

/-- **The unbind** clears the thread's binding and the notification's bound
thread: no share asks anything of either field once it is empty. -/
theorem unbindNotification {st st' : SystemState} {tcbId : SeLe4n.ThreadId}
    (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.unbindNotification tcbId st = .ok ((), st')) :
    NtfnLabelsKept st st' := by
  unfold _root_.SeLe4n.Kernel.unbindNotification at h
  split at h
  · cases h
  · rename_i tcb hT
    split at h
    · cases h
    · rename_i nid hBound
      split at h
      · cases h
      · rename_i st1 hStore1
        have K1 := storeObject_tcb hInv (lookupTcb_some_objects st tcbId tcb hT) hStore1
          (TcbNtfnKept.of_fields rfl rfl rfl)
        have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hInv hStore1
        split at h
        · rename_i ntfn hN1
          split at h
          · cases h
          · rename_i st2 hStore2
            cases h
            have hO := (SystemState.getNotification?_eq_some_iff _ nid ntfn).mp hN1
            exact K1.trans fun ctx H => notificationLabelsAgree.storeObject hInv1 hStore2 H
              ⟨fun _ hb => by simp [Notification.boundTCB] at hb, (H nid _ hO).2.1, (H nid _ hO).2.2⟩
        · cases h; exact K1

end NtfnLabelsKept

/-- **The bind**, admitted by the two-way gate between the notification and the
thread, writes a bound thread of the notification's label. -/
theorem notificationLabelsAgree.bindNotification {ctx : LabelingContext} {st st' : SystemState}
    {nid : SeLe4n.ObjId} {tcbId : SeLe4n.ThreadId} (hInv : st.objects.invExt)
    (hG : notificationFlowGate ctx nid tcbId = true)
    (h : _root_.SeLe4n.Kernel.bindNotification nid tcbId st = .ok ((), st'))
    (H : notificationLabelsAgree ctx st) : notificationLabelsAgree ctx st' := by
  unfold _root_.SeLe4n.Kernel.bindNotification at h
  split at h
  · rename_i ntfn hN
    split at h
    · cases h
    · rename_i tcb hT
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i st1 hStore1
          split at h
          · cases h
          · rename_i st2 hStore2
            cases h
            have hNraw := (SystemState.getNotification?_eq_some_iff st nid ntfn).mp hN
            have hTraw := lookupTcb_some_objects st tcbId tcb hT
            have hNeIds : tcbId.toObjId ≠ nid := by
              intro hEq
              rw [hEq, hNraw] at hTraw
              exact absurd (Option.some.inj hTraw) (fun hx => KernelObject.noConfusion hx)
            have H1 := notificationLabelsAgree.storeObject hInv hStore1 H
              ⟨fun t hb => by
                  simp only [Notification.boundTCB, SeLe4n.ThreadId.ofOptCode_optCode,
                    Option.some.injEq] at hb
                  subst hb; exact hG,
                (H nid _ hNraw).2.1, (H nid _ hNraw).2.2⟩
            have hPre1 : st1.objects[tcbId.toObjId]? = some (.tcb tcb) := by
              rw [storeObject_objects_ne st _ nid tcbId.toObjId _ hNeIds hInv hStore1]
              exact hTraw
            exact NtfnLabelsKept.storeObject_tcb
              (storeObject_preserves_objects_invExt _ _ _ _ hInv hStore1) hPre1 hStore2
              (TcbNtfnKept.of_fields rfl rfl rfl) ctx H1
  · split at h <;> cases h

namespace EndpointQueueLabelsKept

/-- **A step after which every thread and every endpoint is one it was
before.** -/
theorem of_back {st st' : SystemState}
    (h : ∀ (k : SeLe4n.ObjId) (o : KernelObject), st'.objects[k]? = some o →
      (∃ t, o = .tcb t) ∨ (∃ e, o = .endpoint e) → st.objects[k]? = some o) :
    EndpointQueueLabelsKept st st' := fun _ H k o hO => by
  cases o with
  | tcb t => exact H k _ (h k _ hO (.inl ⟨t, rfl⟩))
  | endpoint e => exact H k _ (h k _ hO (.inr ⟨e, rfl⟩))
  | _ => trivial

/-- A write of VSpace roots and page-table entries alone. -/
theorem of_vspaceObjectOnlyWrite {st st' : SystemState} (h : vspaceObjectOnlyWrite st st') :
    EndpointQueueLabelsKept st st' :=
  of_back fun k o hO hK => by
    rcases h k with e | ⟨-, r', hr'⟩ | ⟨_, _, -, hr', -⟩
    · rw [← e]; exact hO
    · rw [hr'] at hO; cases hO; rcases hK with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    · rw [hr'] at hO; cases hO; rcases hK with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e

/-- WS-SX SX53.2 part 8: a write of VSpace roots and ASID pools alone. -/
theorem of_addressSpaceOnlyWrite {st st' : SystemState} (h : addressSpaceOnlyWrite st st') :
    EndpointQueueLabelsKept st st' :=
  of_back fun k o hO hK => by
    rcases h k with e | ⟨-, r', hr'⟩ | ⟨-, p', hp'⟩
    · rw [← e]; exact hO
    · rw [hr'] at hO; cases hO; rcases hK with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    · rw [hp'] at hO; cases hO; rcases hK with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e

/-- **The unbind** writes a binding code and a notification. -/
theorem unbindNotification {st st' : SystemState} {tcbId : SeLe4n.ThreadId}
    (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.unbindNotification tcbId st = .ok ((), st')) :
    EndpointQueueLabelsKept st st' := by
  unfold _root_.SeLe4n.Kernel.unbindNotification at h
  split at h
  · cases h
  · rename_i tcb hT
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i st1 hStore1
        have K1 := storeObject_tcb hInv (lookupTcb_some_objects st tcbId tcb hT) hStore1
          (by tcb_endpoint_links_kept)
        have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hInv hStore1
        split at h
        · split at h
          · cases h
          · rename_i st2 hStore2
            cases h
            exact K1.trans (storeObject hInv1 hStore2 fun _ _ => trivial)
        · cases h; exact K1

/-- **The bind** writes a notification and a binding code. -/
theorem bindNotification {st st' : SystemState} {nid : SeLe4n.ObjId} {tcbId : SeLe4n.ThreadId}
    (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.bindNotification nid tcbId st = .ok ((), st')) :
    EndpointQueueLabelsKept st st' := by
  unfold _root_.SeLe4n.Kernel.bindNotification at h
  split at h
  · rename_i ntfn hN
    split at h
    · cases h
    · rename_i tcb hT
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i st1 hStore1
          split at h
          · cases h
          · rename_i st2 hStore2
            cases h
            have hNraw := (SystemState.getNotification?_eq_some_iff st nid ntfn).mp hN
            have hTraw := lookupTcb_some_objects st tcbId tcb hT
            have hNeIds : tcbId.toObjId ≠ nid := by
              intro hEq
              rw [hEq, hNraw] at hTraw
              exact absurd (Option.some.inj hTraw) (fun hx => KernelObject.noConfusion hx)
            have hPre1 : st1.objects[tcbId.toObjId]? = some (.tcb tcb) := by
              rw [storeObject_objects_ne st _ nid tcbId.toObjId _ hNeIds hInv hStore1]
              exact hTraw
            exact (storeObject hInv hStore1 fun _ _ => trivial).trans
              (storeObject_tcb (storeObject_preserves_objects_invExt _ _ _ _ hInv hStore1) hPre1
                hStore2 (by tcb_endpoint_links_kept))
  · split at h <;> cases h

end EndpointQueueLabelsKept

/-- **The bind adds at most its thread to its notification**: the bound thread
it writes is the one thread a two-way gate at the notification must admit. -/
theorem QueueLabelsNtfnGrowFrame.bindNotification {st st' : SystemState} {nid : SeLe4n.ObjId}
    {tcbId : SeLe4n.ThreadId} (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.bindNotification nid tcbId st = .ok ((), st')) :
    QueueLabelsNtfnGrowFrame tcbId nid st st' :=
  ⟨.of_coreFrame (RecordsCoreFrame.bindNotification hInv h),
    fun _ hG H => notificationLabelsAgree.bindNotification hInv hG h H,
    EndpointQueueLabelsKept.bindNotification hInv h,
    (RecordsCoreFrame.bindNotification hInv h).invExt, (RecordsCoreFrame.bindNotification hInv h).bindingsSub⟩

/-- A bind arm that succeeds runs its bind on the state it was handed. -/
theorem tcbBindNotificationArm_ok_bind {bind : SeLe4n.ObjId → SeLe4n.ThreadId → Kernel Unit}
    {tid : SeLe4n.ThreadId} {xc : Nat} {tcbObjId : SeLe4n.ObjId} {st : SystemState}
    {r : Unit × SystemState} (h : tcbBindNotificationArm bind tid xc tcbObjId st = .ok r) :
    ∃ n t, bind n t st = .ok r := by
  unfold tcbBindNotificationArm at h
  cases hA : tcbBindNotificationArgsOf st tid xc with
  | error e => simp [hA] at h
  | ok args =>
    simp only [hA] at h
    cases hT : st.getTcb? tid with
    | none => simp [hT] at h
    | some callerTcb =>
      simp only [hT] at h
      split at h
      · cases h
      · exact ⟨_, _, h⟩

/-- **The checked bind arm keeps the labels under the labelling it checks**:
`bindNotificationChecked` binds only a thread its gate admits. -/
theorem QueueLabelsGatedFrame.tcbBindNotificationArmChecked {ctx : LabelingContext}
    {tid : SeLe4n.ThreadId} {xc : Nat} {tcbObjId : SeLe4n.ObjId} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (h : tcbBindNotificationArm (bindNotificationChecked ctx) tid xc tcbObjId st = .ok ((), st')) :
    QueueLabelsGatedFrame ctx st st' := by
  obtain ⟨n, t, hb⟩ := tcbBindNotificationArm_ok_bind h
  unfold bindNotificationChecked at hb
  split at hb
  · rename_i hG
    exact (QueueLabelsNtfnGrowFrame.bindNotification hInv hb).gated hG
  · cases hb

/-- WS-SX SX53.2 part 5: **the checked assign keeps the labels under the
labelling its gate checks**: it stores one VSpace root over a root, and binds
that root's new ASID in the pool its gate read labelled as the root
(`asidPoolAssignLabelGate_preserves_asidBindingsLabelled`). -/
theorem QueueLabelsGatedFrame.asidPoolAssignChecked {ctx : LabelingContext} {xc : Nat}
    {tid : SeLe4n.ThreadId} {pool : SeLe4n.ObjId} {k : Kernel Unit} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (hK : k st = asidPoolAssignFromCap tid pool (callerExtraCapAddr? st tid xc 0) st)
    (h : asidPoolAssignLabelGate ctx xc tid pool k st = .ok ((), st')) :
    QueueLabelsGatedFrame ctx st st' := by
  have hk := asidPoolAssignLabelGate_ok h
  rw [hK] at hk
  obtain ⟨_, _, _, _, _, hA⟩ := asidPoolAssignFromCap_ok hk
  obtain ⟨hW, hI⟩ := Architecture.asidPoolAssign_addressSpaceOnlyWrite hInv hA
  exact ⟨.of_addressSpaceOnlyWrite hW, NtfnLabelsKept.of_addressSpaceOnlyWrite hW ctx,
    .of_addressSpaceOnlyWrite hW, hI,
    fun hL => asidPoolAssignLabelGate_preserves_asidBindingsLabelled hK hInv hL h⟩

/-- **A store of an object that binds no ASID keeps the bindings or drops
them**: the table is kept, every other object with it, and the object stored is
no pool or a pool with every entry empty (seL4: a pool carved by MakePool binds
no ASID until an assign), so a pool it replaces binds nothing after it. -/
theorem storeObject_asidBindingsSub {st st' : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hInv : st.objects.invExt) (hS : storeObject k o st = .ok ((), st'))
    (hEmpty : ∀ p, o = .asidPool p → ∀ a, p.entries.root? a = none := by intro _ e; cases e) :
    SystemState.asidBindingsSub st st' := by
  have hT := storeObject_asidPools hS
  intro a r hL
  refine ⟨?_, by rw [hT]⟩
  unfold SystemState.asidLookup at hL ⊢
  split at hL
  · cases hL
  rename_i hV
  rw [if_neg hV]
  unfold SystemState.asidPoolView at hL ⊢
  rw [hT] at hL
  cases hW : st.asidPools.poolAt? a.poolSlot with
  | none => rw [hW] at hL; cases hL
  | some oid =>
    rw [hW] at hL
    dsimp only at hL ⊢
    by_cases hk : oid = k
    · subst hk
      have hE : st'.objects[oid]? = some o := storeObject_objects_eq st st' _ _ hInv hS
      unfold SystemState.asidPoolAt? at hL
      rw [hE] at hL
      cases o with
      | asidPool p =>
        dsimp only at hL
        by_cases hs : p.slot = a.poolSlot
        · rw [if_pos hs] at hL; dsimp only at hL; rw [hEmpty p rfl a] at hL; cases hL
        · rw [if_neg hs] at hL; cases hL
      | _ => cases hL
    · have hP : st'.asidPoolAt? oid = st.asidPoolAt? oid := by
        unfold SystemState.asidPoolAt?; rw [storeObject_objects_ne st st' k oid _ hk hInv hS]
      rw [hP] at hL; exact hL

namespace QueueLabelsFrame

theorem of_tcb_back {st st' : SystemState}
    (h : ∀ (k : SeLe4n.ObjId) (t : TCB), st'.objects[k]? = some (.tcb t) →
      st.objects[k]? = some (.tcb t)) (hN : NtfnLabelsKept st st')
    (hQ : EndpointQueueLabelsKept st st') (hI : st'.objects.invExt)
    (hA : SystemState.asidBindingsSub st st' := by asid_bindings_kept) : QueueLabelsFrame st st' :=
  ⟨.of_tcb_back h, hN, hQ, hI, hA⟩

theorem of_vspaceObjectOnlyWrite {st st' : SystemState} (h : vspaceObjectOnlyWrite st st')
    (hI : st'.objects.invExt) (hA : st'.asidPools = st.asidPools := by asid_pools_kept) :
    QueueLabelsFrame st st' :=
  ⟨.of_vspaceObjectOnlyWrite h, .of_vspaceObjectOnlyWrite h, .of_vspaceObjectOnlyWrite h, hI,
    .of_pools_eq hA (h.asidPoolView hA)⟩

theorem of_objects_eq {st st' : SystemState} (hInv : st.objects.invExt)
    (h : st'.objects = st.objects) (hA : st'.asidPools = st.asidPools := by asid_pools_kept) :
    QueueLabelsFrame st st' :=
  ⟨.of_objects_eq h, .of_objects_eq h, .of_objects_eq h, h ▸ hInv,
    .of_pools_eq hA (SystemState.asidPoolView_of_objects_eq hA h)⟩

/-- **A store of an object that waits on no endpoint**: no thread, or a thread
blocked on none. -/
theorem storeObject_noWait {st st' : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hInv : st.objects.invExt) (h : storeObject k o st = .ok ((), st'))
    (hO : ∀ t, o = .tcb t → ∀ e, ¬ ipcWaitsOnEndpoint t.ipcState e)
    (hNo : ∀ ctx, notificationEntryLabelsAgree ctx k o := by intro; trivial)
    (hQo : ∀ ctx, endpointQueueEntryLabelsAgree ctx k o := by intro; trivial)
    (hEmpty : ∀ p, o = .asidPool p → ∀ a, p.entries.root? a = none := by intro _ e; cases e) :
    QueueLabelsFrame st st' := by
  refine ⟨fun u t' e hT hW => ?_, NtfnLabelsKept.storeObject hInv h hNo,
    EndpointQueueLabelsKept.storeObject hInv h fun ctx _ => hQo ctx,
    storeObject_preserves_objects_invExt _ _ _ _ hInv h, storeObject_asidBindingsSub hInv h hEmpty⟩
  have hO' := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
  by_cases hk : u.toObjId = k
  · rw [hk, storeObject_objects_eq st st' _ _ hInv h] at hO'
    exact absurd hW (hO t' (Option.some.inj hO') e)
  · rw [storeObject_objects_ne st st' _ _ _ hk hInv h] at hO'
    exact ⟨t', (SystemState.getTcb?_eq_some_iff _ _ _).mpr hO', hW⟩

/-- A store of an object that is no thread. -/
theorem storeObject_other {st st' : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hInv : st.objects.invExt) (h : storeObject k o st = .ok ((), st'))
    (hO : ∀ t, o ≠ .tcb t) (hNo : ∀ ctx, notificationEntryLabelsAgree ctx k o := by intro; trivial)
    (hQo : ∀ ctx, endpointQueueEntryLabelsAgree ctx k o := by intro; trivial)
    (hEmpty : ∀ p, o = .asidPool p → ∀ a, p.entries.root? a = none := by intro _ e; cases e) :
    QueueLabelsFrame st st' :=
  storeObject_noWait hInv h (fun t e => absurd e (hO t)) hNo hQo hEmpty

/-- The final retire keeps or erases each object, so every thread after it was
there before it. -/
theorem retireFinalObject (ec : CoreId) (target recorder : Nat) (st : SystemState)
    (hInv : st.objects.invExt) :
    QueueLabelsFrame st (_root_.SeLe4n.Kernel.retireFinalObject ec target recorder st) :=
  of_tcb_back (fun _ _ hT => retireFinalObject_tcb_back ec target recorder st hInv hT)
    (NtfnLabelsKept.of_back fun _ _ hO hK => retireFinalObject_back ec target recorder st hInv hO
      (by rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro U e <;> cases e)
      (by rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro U e <;> cases e))
    (EndpointQueueLabelsKept.of_back fun _ _ hO hK => retireFinalObject_back ec target recorder st hInv
      hO (by rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro U e <;> cases e)
      (by rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro U e <;> cases e))
    (retireFinalObject_frame ec target recorder st hInv).1
    (fun a r hL => ⟨retireFinalObject_asidLookup_sub ec target recorder st hInv a r hL,
      by rw [retireFinalObject_asidPools]⟩)

end QueueLabelsFrame

/-! ### The address-space arms -/

namespace QueueLabelsFrame

theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast {ec : CoreId}
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {st st' : SystemState} (hInv : st.objects.invExt)
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) : QueueLabelsFrame st st' :=
  have hF := vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_frame ec asid vaddr st st' hInv h
  of_vspaceObjectOnlyWrite (.of_vspaceRootOnlyWrite hF.2.1) hF.1
    (vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_asidPools ec asid vaddr h)

theorem vspaceMapFromFrameCap {tid : SeLe4n.ThreadId} {ec : CoreId}
    {args : Architecture.SyscallArgDecode.VSpaceMapArgs} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.vspaceMapFromFrameCap tid ec args st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  obtain ⟨_, _, _, st1, _, _, _, _, _, hMap, epoch, st2, hT, hRec⟩ :=
    vspaceMapFromFrameCap_ok tid ec args st st' h
  obtain ⟨cn, _, -, -, hS⟩ := cspaceRecordFrameMapping_ok_decompose _ _ st2 st' hRec
  have hF := vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_frame ec _ _ _ _ st st1 hInv hMap
  have F1 := of_vspaceObjectOnlyWrite (.of_vspaceRootOnlyWrite hF.2.1) hF.1
    (vspaceMapPageCheckedWithShootdownFromStatePerCore_asidPools ec _ _ _ _ hMap)
  obtain ⟨f, rootId, root, stR, -, -, -, h1, h2⟩ := tagFrameMapping_ok _ _ _ st1 st2 epoch hT
  have F2 := F1.andThen fun hI => storeObject_other hI h1 (fun _ e => by cases e)
  have F3 := F2.andThen fun hI => storeObject_other hI h2 (fun _ e => by cases e)
  exact F3.andThen fun hI => storeObject_other hI hS (fun _ e => by cases e)

theorem vspaceMapOrRemapFromFrameCap {tid : SeLe4n.ThreadId} {ec : CoreId}
    {args : Architecture.SyscallArgDecode.VSpaceMapArgs} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.vspaceMapOrRemapFromFrameCap tid ec args st = .ok ((), st')) :
    QueueLabelsFrame st st' :=
  vspaceMapOrRemapFromFrameCap_closed (fun a b => a.objects.invExt → QueueLabelsFrame a b)
    (fun _ _ h hI => vspaceMapFromFrameCap hI h)
    (fun _ _ h hI => vspaceUnmapPageWithShootdownAndIcacheBroadcast hI h)
    (fun _ _ _ h₁ h₂ hI => (h₁ hI).andThen h₂) h hInv

theorem vspaceUnmapFrameCap {ec : CoreId} {addr : CSpaceAddr} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.vspaceUnmapFrameCap ec addr st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  obtain ⟨st1, hU, hC⟩ := vspaceUnmapFrameCap_cases h
  obtain ⟨cn, _, -, -, hS⟩ := cspaceClearFrameMapping_ok_decompose _ st1 st' hC
  obtain ⟨hI1, hV, -⟩ := unmapLivePages_ok_frame ec _ st st1 hInv hU
  exact (of_vspaceObjectOnlyWrite (.of_vspaceRootOnlyWrite hV) hI1
    (unmapLivePages_ok_asidPools ec _ hU)).andThen fun hI =>
    storeObject_other hI hS (fun _ e => by cases e)

/-- WS-SX SX53.3 part 3.3: the parent-entry write stores a root or a table. -/
theorem writeSlotEntry {rootId : SeLe4n.ObjId} {level index : Nat} {d e : UInt64}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : Architecture.writeSlotEntry rootId level index d e st = .ok ((), st')) :
    QueueLabelsFrame st st' :=
  Architecture.writeSlotEntry_stage (refl hInv)
    (fun _ _ _ _ hs => storeObject_other hInv hs (fun _ e => by cases e))
    (fun _ _ _ _ hs => storeObject_other hInv hs (fun _ e => by cases e)) h

theorem pageTableMap {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (h : Architecture.pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  obtain ⟨table, root, level, st1, st2, -, -, -, -, -, -, hS1, hS2, hW⟩ :=
    Architecture.pageTableMap_ok tableId rootId vaddr st st' h
  have F1 := storeObject_other hInv hS1 (fun _ e => by cases e)
  have F2 : ∀ ws, QueueLabelsFrame st1 (Architecture.recordPhysicalWrites st1 ws) := fun _ =>
    of_objects_eq F1.invExt rfl (Architecture.recordPhysicalWrites_asidPools _ _)
  exact ((F1.andThen fun _ => F2 _).andThen fun hI =>
    storeObject_other hI hS2 (fun _ e => by cases e)).andThen fun hI => writeSlotEntry hI hW

theorem pageTableUnmap {tableId : SeLe4n.ObjId} {st st' : SystemState} (hInv : st.objects.invExt)
    (h : Architecture.pageTableUnmap tableId st = .ok ((), st')) : QueueLabelsFrame st st' := by
  unfold Architecture.pageTableUnmap at h
  cases hT : st.getPageTable? tableId with
  | none => rw [hT] at h; cases h
  | some table =>
    have Ft : ∀ {s : SystemState}, storeObject tableId (.pageTable table.uninstalled) st =
        .ok ((), s) → QueueLabelsFrame st s :=
      fun hS => storeObject_other hInv hS (fun _ e => by cases e)
    -- WS-SX SX53.3 part 1: a stale record's unmap records the table's zeroing
    -- first, which writes the ledger only.
    have Fz : ∀ {s : SystemState}, storeObject tableId (.pageTable table.uninstalled)
        (Architecture.recordPhysicalWrites st [.zeroPage table.base]) = .ok ((), s) →
        QueueLabelsFrame st s := fun hS =>
      (of_objects_eq (st' := Architecture.recordPhysicalWrites st [.zeroPage table.base]) hInv rfl
        (Architecture.recordPhysicalWrites_asidPools _ _)).andThen fun hI =>
        storeObject_other hI hS (fun _ e => by cases e)
    rw [hT] at h
    simp only at h
    split at h
    · cases h; exact refl hInv
    · split at h
      · exact Fz h
      · split at h
        · cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
          | error e => rw [hS1] at h; cases h
          | ok p =>
            obtain ⟨⟨⟩, st1⟩ := p
            rw [hS1] at h
            simp only at h
            have F1 := Ft hS1
            have F2 : ∀ (r : VSpaceRoot) (i : PageTableInstall),
                QueueLabelsFrame st1 (Architecture.performDetachWrites st1 r i tableId) :=
              fun _ _ => of_objects_eq F1.invExt (by
                rw [Architecture.performDetachWrites_objects]) (by
                rw [Architecture.performDetachWrites_asidPools])
            split at h
            · cases h
            next st2 hS2 =>
            exact ((F1.andThen fun _ => F2 _ _).andThen fun hI =>
              storeObject_other hI hS2 (fun _ e => by cases e)).andThen fun hI => writeSlotEntry hI h
        · exact Fz h

end QueueLabelsFrame

/-! ### The carve, the delete chain, the space set and the handler arms -/

/-- A carved thread is born `.ready` in IPC. -/
theorem carvedTcb_ipcState (childId : SeLe4n.ObjId) (d : SeLe4n.DomainId) (c : CoreId) :
    (carvedTcb childId d c).ipcState = .ready := rfl

namespace QueueLabelsFrame

/-- **The carve**: the watermark, the fresh child (a thread is born `.ready` in
IPC, seL4's zeroed TCB), the free index, the scrub, the capability insert and
the derivation edge. -/
theorem untypedRetypeObject {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st st' : SystemState} (hInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st src childId)
    (h : _root_.SeLe4n.Kernel.untypedRetypeObject src childId dst req st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  obtain ⟨utCap, untypedId, ut, st1, st2, _, _, _, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hInv hIdFresh h
  obtain ⟨ut₀, ut', cap, stUt, _, stCh, cn, hUt, _, _, _, _, _, _, hLk, _, _, hStUt, hStCh, hOCh,
    hStIdx⟩ := untypedStage_ok_stores st st1 src untypedId childId _ _ hInv hRt
  have F1 := storeObject_other hInv hStUt (fun _ e => by cases e)
  have F2 := F1.andThen fun hI => storeObject_noWait hI hStCh (fun t ht e => by
    cases req <;> simp only [CarveRequest.object, KernelObject.tcb.injEq, reduceCtorEq] at ht
    subst ht; simp [carvedTcb_ipcState]) (fun _ => by
    cases req <;> simp only [CarveRequest.object, notificationEntryLabelsAgree] <;> try trivial
    · refine ⟨fun _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩
      · rw [carvedTcb_ipcState] at h; cases h
      · rw [show (carvedTcb _ _ _).ntfnPrev = none from rfl] at h; cases h
      · rw [show (carvedTcb _ _ _).ntfnNext = none from rfl] at h; cases h
    · refine ⟨fun _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;>
        simp [Notification.boundTCB, Notification.waitHead, Notification.waitTail] at h) (fun _ => by
    cases req <;> simp only [CarveRequest.object, endpointQueueEntryLabelsAgree] <;> try trivial
    · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · exact ⟨⟨fun _ h => (by simp [Endpoint.ofQueues] at h),
          fun _ h => (by simp [Endpoint.ofQueues] at h)⟩,
        ⟨fun _ h => (by simp [Endpoint.ofQueues] at h), fun _ h => (by simp [Endpoint.ofQueues] at h)⟩⟩)
    (fun p hp a => by
      cases req <;> simp only [CarveRequest.object, KernelObject.asidPool.injEq,
        reduceCtorEq] at hp
      subst hp; exact AsidPoolEntries.root?_fresh a)
  have F3 := F2.andThen fun hI => storeObject_other hI hStIdx (fun _ e => by cases e)
  have F4 := F3.trans (of_objects_eq F3.invExt (CarveRequest.scrub_objects st1 ut
    (req.carveIndex ut (retypeFreeIndex st src utCap)) req) (CarveRequest.scrub_asidPools _ _ _ _))
  have F5 := F4.trans (of_frame (RecordsFrame.cspaceInsertSlot F4.invExt hIns))
  exact F5.trans (of_frame (RecordsFrame.cdtAddChild st2 _ _ _ F5.invExt))

/-- The live `.untypedRetype` arm: the carve chain. -/
theorem untypedRetypeFromCap {tid : SeLe4n.ThreadId} {ec : CoreId}
    {srcAddr : SeLe4n.CPtr} {root? : Option SeLe4n.CPtr}
    {args? : Except KernelError SeLe4n.Kernel.Architecture.SyscallArgDecode.UntypedRetypeArgs}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (hReady : st.retypeReady)
    (h : _root_.SeLe4n.Kernel.untypedRetypeFromCap tid ec srcAddr root? args? st = .ok ((), st')) :
    QueueLabelsFrame st st' :=
  (untypedRetypeFromCap_chain hReady h).rel (P := fun s => s.objects.invExt)
    (R := fun a b => a.objects.invExt → QueueLabelsFrame a b) (fun _ => refl)
    (fun h1 h2 hI => (h1 hI).andThen h2)
    (fun hP hF hC => untypedRetypeObject_preserves_objects_invExt hP hF hC)
    (fun hP hF hC _ => untypedRetypeObject hP hF hC)
    (fun {s} _ _ hI => { (refl hI : QueueLabelsFrame s s) with }) hInv hInv

/-- WS-SX SX53.2 part 6, part 8: **the MakePool**: its carve of the pool object
is a retype window's, as the `.untypedRetype` arm's, then a fresh pool named in
a free slot of the table, which writes no object and binds no ASID
(`SystemState.asidLookup_of_freshPoolMade`). -/
theorem asidControlMakePool {parent : CSpaceAddr} {rootCap? : Option Capability}
    {index : SeLe4n.CPtr} {depth : Nat} {st st' : SystemState} (hInv : st.objects.invExt)
    (hReady : st.retypeReady)
    (h : Architecture.asidControlMakePool parent rootCap? index depth st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  obtain ⟨-, -, -, dst, k, -, -, -, -, -, -, -, -, -, -, hFree, hW, rfl⟩ :=
    Architecture.asidControlMakePool_ok_decompose h
  obtain ⟨hT, -, hMade, -⟩ := Architecture.asidPoolWindow_poolMade hReady hW
  have F : QueueLabelsFrame st (untypedRetypeWindowResult parent dst (.asidPool k) 1 st) :=
    (untypedRetypeWindowResult_steps hReady hW).rel (P := fun s => s.objects.invExt)
      (R := fun a b => a.objects.invExt → QueueLabelsFrame a b) (fun _ => refl)
      (fun h1 h2 hI => (h1 hI).andThen h2)
      (fun hP hF hC => untypedRetypeObject_preserves_objects_invExt hP hF hC)
      (fun hP hF hC _ => untypedRetypeObject hP hF hC)
      (fun {s} _ _ hI => { (refl hI : QueueLabelsFrame s s) with }) hInv hInv
  have hLk := SystemState.asidLookup_of_freshPoolMade
    (st' := Architecture.withAsidPoolMade (untypedRetypeWindowResult parent dst (.asidPool k) 1 st)
      k (Architecture.asidControlPoolObjId st parent))
    (by rw [hT]; exact hFree) rfl rfl hMade
  refine F.trans ⟨.of_objects_eq rfl, .of_objects_eq rfl, .of_objects_eq rfl, F.invExt,
    fun a o hB => ?_⟩
  rw [hLk] at hB
  refine ⟨hB, AsidPoolTable.poolAt?_makePool_ne _ _ fun e => ?_⟩
  have hV := (SystemState.asidPoolView_of_lookup hB).1
  unfold SystemState.asidPoolView at hV
  rw [← e, hT, hFree] at hV
  cases hV

/-- **The retire of what a final delete destroyed**: a node's line, or the
registration's release, the finalisation and the object's retire. -/
theorem retireFinalisedObject (ec : CoreId) (target recorder : Nat) (st : SystemState)
    (hInv : st.objects.invExt) :
    QueueLabelsFrame st (_root_.SeLe4n.Kernel.retireFinalisedObject ec target recorder st) := by
  rcases retireFinalisedObject_cases ec target recorder st with ⟨-, hE⟩ | ⟨-, hE⟩ <;> rw [hE]
  · exact of_objects_eq hInv (retireIrqNode_objects _ _) (retireIrqNode_asidPools _ _)
  · have F1 : QueueLabelsFrame st (releaseFinalRegistration target st) :=
      releaseFinalRegistration_closed (QueueLabelsFrame st)
        (fun _ _ _ F hR => F.andThen fun hI => of_frame (RecordsFrame.revokeService hI hR))
        target st (refl hInv)
    exact (F1.andThen fun hI => finaliseFinalObject target _ hI).andThen fun hI =>
      retireFinalObject ec target recorder _ hI

/-- **The finalising delete**: the slot's delete, the destroyed capabilities'
finalisation (VSpace roots and page-table entries alone), then the retire. -/
theorem cspaceDeleteSlotFinalising {ec : CoreId} {addr : CSpaceAddr} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  obtain ⟨st1, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st _ h
  have F1 := of_frame (RecordsFrame.cspaceDeleteSlot hInv hD)
  obtain ⟨hI2, hW2, -⟩ := finaliseDestroyedCapabilities_ok_frame ec _ _ st1 st2 F1.invExt hF
  exact (F1.andThen fun _ => of_vspaceObjectOnlyWrite hW2 hI2
    (finaliseDestroyedCapabilities_asidPools ec _ _ hF)).andThen fun hI =>
    retireFinalisedObject ec _ _ st2 hI

theorem cspaceDeleteSlotZombie {ec : CoreId} {addr : CSpaceAddr} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.cspaceDeleteSlotZombie ec addr st = .ok ((), st')) :
    QueueLabelsFrame st st' :=
  cspaceDeleteSlotZombie_closed (QueueLabelsFrame st)
    (fun _ _ _ F hD => F.andThen fun hI => cspaceDeleteSlotFinalising hI hD)
    (fun d _ F => F.andThen fun hI => finaliseFinalObject d _ hI) (refl hInv) h

theorem cspaceRevokeCdtFinalising {ec : CoreId} {addr : CSpaceAddr} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    QueueLabelsFrame st st' :=
  cspaceRevokeCdtFinalising_closed (QueueLabelsFrame st)
    (fun _ _ _ F hD => F.andThen fun hI => cspaceDeleteSlotFinalising hI hD)
    (fun d _ F => F.andThen fun hI => finaliseFinalObject d _ hI) (refl hInv) h

theorem threadSlotSet (ec : CoreId) {st : SystemState} {tid : SeLe4n.ThreadId} {t : TCB}
    (hInv : st.objects.invExt) (hT : st.getTcb? tid = some t) (slot : SeLe4n.Slot)
    (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (rights : AccessRightSet) (data : UInt64) :
    QueueLabelsFrame st
      (_root_.SeLe4n.Kernel.threadSlotSet ec st tid slot srcCNode srcSlot rights data) := by
  have F := RecordsFrame.threadSlotCopied hInv hT slot srcCNode srcSlot rights data
  unfold _root_.SeLe4n.Kernel.threadSlotSet
  exact (of_frame F).andThen fun hI => retireFinalObject ec _ _ _ hI

theorem copyThreadSpaces (ec : CoreId) {st st' : SystemState} {vtid : SeLe4n.ValidThreadId}
    {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr} (hInv : st.objects.invExt)
    (hStep : _root_.SeLe4n.Kernel.copyThreadSpaces ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    QueueLabelsFrame st st' := by
  obtain ⟨tcb, t1, t2, hT, -, -, -, hT1, hI1, hT2, hI2, rfl⟩ := copyThreadSpaces_ok_steps hInv hStep
  exact ((threadSlotSet ec hInv hT _ _ _ _ _).andThen fun _ => threadSlotSet ec hI1 hT1 _ _ _ _ _).andThen
    fun _ => threadSlotSet ec hI2 hT2 _ _ _ _ _

theorem copyThreadSpacesZombie (ec : CoreId) {st st' : SystemState} {vtid : SeLe4n.ValidThreadId}
    {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr} (hInv : st.objects.invExt)
    (hStep : _root_.SeLe4n.Kernel.copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    QueueLabelsFrame st st' := by
  have hChain : ∀ s, FinalisingDeleteChain ec st s → QueueLabelsFrame st s := fun _ hR =>
    hR.closed (QueueLabelsFrame st)
      (fun _ _ _ F hD => F.andThen fun hI => cspaceDeleteSlotFinalising hI hD)
      (fun d _ F => F.andThen fun hI => finaliseFinalObject d _ hI) (refl hInv)
  rcases copyThreadSpacesZombie_cases hStep with h1 | ⟨s, hR, rfl | h2⟩
  · exact copyThreadSpaces ec hInv h1
  · exact hChain _ hR
  · exact (hChain s hR).andThen fun hI => copyThreadSpaces ec hI h2

theorem setIPCBufferOp (ec : CoreId) {st st' : SystemState} {vtid : SeLe4n.ValidThreadId}
    {callerTid : SeLe4n.ThreadId} {bufferCap? : Option SeLe4n.CPtr} {addr : SeLe4n.VAddr}
    (hInv : st.objects.invExt)
    (hStep : Architecture.IpcBufferValidation.setIPCBufferOp ec st vtid callerTid bufferCap? addr
      = .ok st') : QueueLabelsFrame st st' := by
  obtain ⟨c, s, t, hT, -, rfl⟩ := Architecture.IpcBufferValidation.setIPCBufferOp_ok_perform hStep
  unfold Architecture.IpcBufferValidation.setIPCBufferPerform
  exact (threadSlotSet ec hInv hT _ _ _ _ _).andThen fun hI =>
    updateTcb _ vtid.val (f := fun t => { t with ipcBuffer := addr }) hI fun _ => TcbWaitsKept.of_ipc rfl

theorem irqHandlerSetNotification {ec : CoreId} {line : Nat} {src : CSpaceAddr}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (hStep : _root_.SeLe4n.Kernel.irqHandlerSetNotification ec line src st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  obtain ⟨-, st1, -, -, -, hZ, hC⟩ := irqHandlerSetNotification_ok hInv hStep
  exact (cspaceDeleteSlotZombie hInv hZ).andThen fun hI => of_frame (RecordsFrame.cspaceCopy hI hC)

theorem irqHandlerClear {ec : CoreId} {line : Nat} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (hStep : _root_.SeLe4n.Kernel.irqHandlerClear ec line st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  unfold _root_.SeLe4n.Kernel.irqHandlerClear at hStep
  split at hStep
  · cases hStep
  exact cspaceDeleteSlotZombie hInv hStep

/-- **The thread restart** (seL4 `restart`): a resume, or a suspend then a
resume, each after the fault retire; or nothing. -/
theorem restartThreadOnCore {st st' : SystemState} {vtid : SeLe4n.ValidThreadId}
    {executingCore : CoreId} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt)
    (h : Lifecycle.Suspend.restartThreadOnCore st vtid executingCore = .ok (st', sgi?)) :
    QueueLabelsFrame st st' := by
  rcases Lifecycle.Suspend.restartThreadOnCore_cases h with hRes | ⟨st1, _, hSus, hRes⟩ | ⟨rfl, _⟩
  · exact (retirePendingFaultForResume st vtid.val hInv).andThen fun h' => resumeThreadOnCore h' hRes
  · exact ((suspendThreadOnCore hInv hSus).andThen fun h' =>
      retirePendingFaultForResume st1 vtid.val h').andThen fun h' => resumeThreadOnCore h' hRes
  · exact refl hInv

end QueueLabelsFrame

open Architecture.RegisterDecode
open Architecture.SyscallArgDecode

/-- **Every capability-only arm is a waiters' frame**: none blocks a thread on an
endpoint. -/
theorem dispatchCapabilityOnly_queueLabelsFrame
    (decoded : SyscallDecodeResult) (cap : Capability) (tid : SeLe4n.ThreadId)
    (executingCore : CoreId) (k : Kernel Unit) (st st' : SystemState)
    (hArm : dispatchCapabilityOnly decoded cap tid executingCore = some k)
    (hNB : ∀ o, decoded.syscallId = .tcbBindNotification → cap.target ≠ .object o)
    (hNA : ∀ pool, decoded.syscallId = .asidPoolAssign → cap.target ≠ .asidPool pool)
    (hInv : st.objects.invExt) (hReady : st.retypeReady) (hStep : k st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  unfold dispatchCapabilityOnly at hArm
  cases hSy : decoded.syscallId <;> simp only [hSy] at hArm <;> try cases hArm
  case cspaceDelete =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object cnodeId =>
      try dsimp only [] at hStep
      cases hDec : decodeCSpaceDeleteArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          split at hStep
          · cases hStep
          exact QueueLabelsFrame.cspaceDeleteSlotZombie hInv hStep
    all_goals try cases hStep
  case cspaceRevoke =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object cnodeId =>
      try dsimp only [] at hStep
      cases hDec : decodeCSpaceDeleteArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          split at hStep
          · cases hStep
          exact QueueLabelsFrame.cspaceRevokeCdtFinalising hInv hStep
    all_goals try cases hStep
  case mintReplyCap =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object cnodeId =>
      try dsimp only [] at hStep
      cases hDec : decodeMintReplyCapArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          split at hStep
          · cases hStep
          exact QueueLabelsFrame.of_frame (RecordsFrame.mintReplyCapWithCdt hInv hStep)
    all_goals try cases hStep
  case untypedRetype =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object _ =>
      exact QueueLabelsFrame.untypedRetypeFromCap hInv hReady hStep
    all_goals try cases hStep
  case vspaceMap =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object oid =>
      try dsimp only [] at hStep
      cases hDec : decodePageMapArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok words =>
          simp only [hDec] at hStep
          cases hX : callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0 with
          | none => simp only [hX] at hStep; cases hStep
          | some rootCPtr =>
            simp only [hX] at hStep
            cases hOps : resolvePageMapOperands tid decoded.capAddr rootCPtr cap words st with
            | error e => simp only [hOps] at hStep; cases hStep
            | ok p =>
              obtain ⟨_, args⟩ := p
              simp only [hOps] at hStep
              exact QueueLabelsFrame.vspaceMapOrRemapFromFrameCap hInv hStep
    all_goals try cases hStep
  case vspaceUnmap =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object oid =>
      try dsimp only [] at hStep
      cases hR : resolveCallerCapSlot tid decoded.capAddr (syscallRequiredRight .vspaceUnmap) st with
      | error e => simp only [hR] at hStep; cases hStep
      | ok r =>
          obtain ⟨slot, _, _⟩ := r
          simp only [hR] at hStep
          exact QueueLabelsFrame.vspaceUnmapFrameCap hInv hStep
    all_goals try cases hStep
  case vspaceUnifyInstruction =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object oid =>
      try dsimp only [] at hStep
      cases hDec : decodeVSpaceUnifyInstructionArgs decoded st.machine.maxASID with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          split at hStep
          · cases hStep
          · exact QueueLabelsFrame.of_frame (RecordsFrame.vspaceUnifyInstructionPage hInv hStep)
    all_goals try cases hStep
  case serviceRevoke =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case serviceRegistry _ =>
      replace hStep := serviceEndpointArm_ok hStep
      obtain ⟨_, oid, -, hStep⟩ := hStep
      try dsimp only [] at hStep
      obtain ⟨_, hRev⟩ := revokeServiceByRecordedRegistration_revokeService hStep
      exact QueueLabelsFrame.of_frame (RecordsFrame.revokeService hInv hRev)
    all_goals try cases hStep
  case serviceQuery =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case serviceRegistry _ =>
      replace hStep := serviceEndpointArm_ok hStep
      obtain ⟨_, epId, -, hStep⟩ := hStep
      try dsimp only [] at hStep
      cases hLkS : lookupServiceByRecordedRegistration epId st with
      | error e => simp only [hLkS] at hStep; cases hStep
      | ok pair =>
          obtain ⟨reg, st1⟩ := pair
          simp only [hLkS] at hStep
          have hStEq : st1 = st := lookupServiceByRecordedRegistration_preserves_state epId st reg st1 hLkS
          subst hStEq
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
          subst hStep
          exact QueueLabelsFrame.of_frame (RecordsFrame.writeCallReturnWord _ _ _ hInv)
    all_goals try cases hStep
  case schedContextConfigure =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case schedControl core =>
      try dsimp only [] at hStep
      rcases hXc : callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0 with _ | scCPtr
      · simp only [hXc] at hStep; cases hStep
      simp only [hXc] at hStep
      cases hVal : resolveSchedControlConfigureTarget tid core scCPtr decoded.msgInfo.length st with
      | error e => simp only [hVal] at hStep; cases hStep
      | ok vScId =>
          simp only [hVal] at hStep
          cases hDec : decodeSchedContextConfigureArgsChecked decoded with
          | error e => simp only [hDec] at hStep; cases hStep
          | ok args =>
              simp only [hDec] at hStep
              split at hStep
              · exact QueueLabelsFrame.of_frame (RecordsFrame.schedControlConfigure hInv hStep)
              · cases hStep
    all_goals try cases hStep
  case schedContextBind =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object scId =>
      try dsimp only [] at hStep
      cases hN : resolveSchedContextBindNotificationCode tid
          (schedContextBindArgsOf st tid decoded.msgInfo.extraCaps) st with
      | succ k =>
          simp only [hN] at hStep
          cases hVal : validateObjIdArg scId with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vScId =>
              simp only [hVal] at hStep
              exact QueueLabelsFrame.of_frame (RecordsFrame.schedContextBindNotification hInv hStep)
      | zero =>
          simp only [hN] at hStep
          cases hRes : resolveSchedContextBindThread tid (schedContextBindArgsOf st tid decoded.msgInfo.extraCaps) st with
          | error e => simp only [hRes] at hStep; cases hStep
          | ok vThreadId =>
              simp only [hRes] at hStep
              cases hVal : validateObjIdArg scId with
              | error e => simp only [hVal] at hStep; cases hStep
              | ok vScId =>
                  simp only [hVal] at hStep
                  exact QueueLabelsFrame.of_frame (RecordsFrame.schedContextBind hInv hStep)
    all_goals try cases hStep
  case schedContextUnbind =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object scId =>
      try dsimp only [] at hStep
      cases hDec : decodeSchedContextUnbindArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hVal : validateObjIdArg scId with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vScId =>
              simp only [hVal] at hStep
              cases hUn : SchedContextOps.schedContextUnbindAllOnCore vScId
                  executingCore st with
              | error e => simp only [hUn] at hStep; cases hStep
              | ok pair =>
                  obtain ⟨stU, sgiU⟩ := pair
                  simp only [hUn] at hStep
                  cases hStep
                  exact QueueLabelsFrame.of_frame (RecordsFrame.schedContextUnbindAllOnCore hInv hUn)
    all_goals try cases hStep
  case schedContextUnbindObject =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object scId =>
      try dsimp only [] at hStep
      cases hN : resolveSchedContextBindNotificationCode tid
          (schedContextBindArgsOf st tid decoded.msgInfo.extraCaps) st with
      | succ k =>
          simp only [hN] at hStep
          cases hVal : validateObjIdArg scId with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vScId =>
              simp only [hVal] at hStep
              exact QueueLabelsFrame.of_frame (RecordsFrame.schedContextUnbindNotificationObject hInv hStep)
      | zero =>
          simp only [hN] at hStep
          cases hRes : resolveSchedContextBindThread tid (schedContextBindArgsOf st tid decoded.msgInfo.extraCaps) st with
          | error e => simp only [hRes] at hStep; cases hStep
          | ok vThreadId =>
              simp only [hRes] at hStep
              cases hVal : validateObjIdArg scId with
              | error e => simp only [hVal] at hStep; cases hStep
              | ok vScId =>
                  simp only [hVal] at hStep
                  cases hUn : SchedContextOps.schedContextUnbindThreadObjectOnCore vScId
                      vThreadId.val executingCore st with
                  | error e => simp only [hUn] at hStep; cases hStep
                  | ok pair =>
                      obtain ⟨stU, sgiU⟩ := pair
                      simp only [hUn] at hStep
                      cases hStep
                      exact QueueLabelsFrame.of_frame (RecordsFrame.schedContextUnbindThreadObjectOnCore hInv hUn)
    all_goals try cases hStep
  case schedContextConsumed =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object scId =>
      try dsimp only [] at hStep
      cases hVal : validateObjIdArg scId with
      | error e => simp only [hVal] at hStep; cases hStep
      | ok vScId =>
          simp only [hVal] at hStep
          cases hC : schedContextConsumedOnCore (SeLe4n.SchedContextId.ofObjId vScId.val)
              executingCore st with
          | error e => simp only [hC] at hStep; cases hStep
          | ok stC =>
              simp only [hC] at hStep
              cases hStep
              exact QueueLabelsFrame.of_frame (RecordsFrame.schedContextConsumedOnCore hInv hC)
    all_goals try cases hStep
  case schedContextYieldTo =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object scId =>
      try dsimp only [] at hStep
      cases hVal : validateObjIdArg scId with
      | error e => simp only [hVal] at hStep; cases hStep
      | ok vScId =>
          simp only [hVal] at hStep
          cases hC : SchedContextOps.schedContextYieldToOnCore
              (SeLe4n.SchedContextId.ofObjId vScId.val) executingCore st with
          | error e => simp only [hC] at hStep; cases hStep
          | ok stC =>
              simp only [hC] at hStep
              cases hStep
              exact QueueLabelsFrame.of_frame (RecordsFrame.schedContextYieldToOnCore hInv hC)
    all_goals try cases hStep
  case irqHandlerAck =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case irqHandler line =>
      rw [Architecture.irqHandlerAck_ok hStep]
      have hO := Architecture.setInterruptLineMask_objects st line false
      exact QueueLabelsFrame.of_objects_eq hInv hO
    all_goals try cases hStep
  case irqControlGet =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case irqControl => exact QueueLabelsFrame.of_frame (RecordsFrame.irqControlGetFromCap hInv hStep)
    all_goals try cases hStep
  case asidControlMakePool =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case asidControl =>
      obtain ⟨_, _, _, _, _, -, -, -, -, hA⟩ := asidControlMakePoolFromCap_ok hStep
      exact QueueLabelsFrame.asidControlMakePool hInv hReady hA
    all_goals try cases hStep
  case irqHandlerSetNotification =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case irqHandler line =>
      obtain ⟨_, _, _, hS⟩ := irqHandlerSetNotificationFromCap_ok tid executingCore line _ st st' hStep
      exact QueueLabelsFrame.irqHandlerSetNotification hInv hS
    all_goals try cases hStep
  case irqHandlerClear =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case irqHandler line => exact QueueLabelsFrame.irqHandlerClear hInv hStep
    all_goals try cases hStep
  case tcbBindNotification =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object o => exact absurd hTgt (hNB o hSy)
    all_goals try cases hStep
  case tcbUnbindNotification =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object tcbObjId =>
      try dsimp only [] at hStep
      cases hUn : unbindNotification (SeLe4n.ThreadId.ofNat tcbObjId.toNat) st with
      | error e => simp only [hUn] at hStep; cases hStep
      | ok pair =>
          obtain ⟨u, stU⟩ := pair; cases u
          simp only [hUn] at hStep
          cases hStep
          exact QueueLabelsFrame.of_coreFrame (RecordsCoreFrame.unbindNotification hInv hUn)
            (NtfnLabelsKept.unbindNotification hInv hUn)
            (EndpointQueueLabelsKept.unbindNotification hInv hUn)
    all_goals try cases hStep
  case tcbSuspend =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : decodeSuspendArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hVal : validateThreadIdArg (ThreadId.ofNat objId.toNat) with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vtid =>
              simp only [hVal] at hStep
              cases hSus : Lifecycle.Suspend.suspendThreadOnCore st vtid
                  executingCore with
              | error e => simp only [hSus] at hStep; cases hStep
              | ok pair =>
                  obtain ⟨stU, sgiU⟩ := pair
                  simp only [hSus] at hStep
                  cases hStep
                  exact QueueLabelsFrame.suspendThreadOnCore hInv hSus
    all_goals try cases hStep
  case tcbResume =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : decodeResumeArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hVal : validateThreadIdArg (ThreadId.ofNat objId.toNat) with
      | error e => simp only [hVal] at hStep; cases hStep
      | ok vtid =>
          simp only [hVal] at hStep
          cases hRes : Lifecycle.Suspend.restartThreadOnCore st vtid executingCore with
          | error e => simp only [hRes] at hStep; cases hStep
          | ok pair =>
              obtain ⟨stU, sgiU⟩ := pair
              simp only [hRes] at hStep
              cases hStep
              exact QueueLabelsFrame.restartThreadOnCore hInv hRes
    all_goals try cases hStep
  case tcbSetPriority =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : decodeSetPriorityArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hValC : resolvePriorityAuthority st tid
              (callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0) with
          | error e => simp only [hValC] at hStep; cases hStep
          | ok vCallerTid =>
              simp only [hValC] at hStep
              cases hValT : validateThreadIdArg (ThreadId.ofNat objId.toNat) with
              | error e => simp only [hValT] at hStep; cases hStep
              | ok vTargetTid =>
                  simp only [hValT] at hStep
                  cases hSet : SchedContext.PriorityManagement.setPriorityOnCore st
                      vCallerTid vTargetTid (Priority.ofNat args.newPriority)
                      executingCore with
                  | error e => simp only [hSet] at hStep; cases hStep
                  | ok pair =>
                      obtain ⟨stU, sgiU⟩ := pair
                      simp only [hSet] at hStep
                      cases hStep
                      exact QueueLabelsFrame.of_frame (RecordsFrame.setPriorityOnCore hInv hSet)
    all_goals try cases hStep
  case tcbSetMCPriority =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : decodeSetMCPriorityArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hValC : resolvePriorityAuthority st tid
              (callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0) with
          | error e => simp only [hValC] at hStep; cases hStep
          | ok vCallerTid =>
              simp only [hValC] at hStep
              cases hValT : validateThreadIdArg (ThreadId.ofNat objId.toNat) with
              | error e => simp only [hValT] at hStep; cases hStep
              | ok vTargetTid =>
                  simp only [hValT] at hStep
                  cases hSet : SchedContext.PriorityManagement.setMCPriorityOnCore st
                      vCallerTid vTargetTid (Priority.ofNat args.newMCP)
                      executingCore with
                  | error e => simp only [hSet] at hStep; cases hStep
                  | ok pair =>
                      obtain ⟨stU, sgiU⟩ := pair
                      simp only [hSet] at hStep
                      cases hStep
                      exact QueueLabelsFrame.of_frame (RecordsFrame.setMCPriorityOnCore hInv hSet)
    all_goals try cases hStep
  case tcbSetIPCBuffer =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : decodeSetIPCBufferArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hVal : validateThreadIdArg (ThreadId.ofNat objId.toNat) with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vtid =>
              simp only [hVal] at hStep
              cases hSet : Architecture.IpcBufferValidation.setIPCBufferOp executingCore st
                  vtid tid (callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0)
                  args.bufferAddr with
              | error e => simp only [hSet] at hStep; cases hStep
              | ok stU =>
                  simp only [hSet] at hStep
                  cases hStep
                  exact QueueLabelsFrame.setIPCBufferOp executingCore hInv hSet
    all_goals try cases hStep
  case tcbSetAffinity =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : Architecture.SyscallArgDecode.decodeSetAffinityArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hVal : validateThreadIdArg (ThreadId.ofNat objId.toNat) with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vtid =>
              simp only [hVal] at hStep
              cases hAff : decodeAffinity args.affinityRaw with
              | error e => simp only [hAff] at hStep; cases hStep
              | ok affinity =>
                  simp only [hAff] at hStep
                  cases hSet : setThreadCpuAffinityOnCore st vtid affinity
                      executingCore with
                  | error e => simp only [hSet] at hStep; cases hStep
                  | ok pair =>
                      obtain ⟨stU, sgiU⟩ := pair
                      simp only [hSet] at hStep
                      cases hStep
                      exact QueueLabelsFrame.of_frame (RecordsFrame.setThreadCpuAffinityOnCore hInv hSet)
    all_goals try cases hStep
  case tcbSetSpace =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : Architecture.SyscallArgDecode.decodeSetSpaceArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hVal : validateThreadIdArg (ThreadId.ofNat objId.toNat) with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vtid =>
              simp only [hVal] at hStep
              cases hR : resolveSetSpace tid decoded.msgInfo.extraCaps args st with
              | error e => simp only [hR] at hStep; cases hStep
              | ok p =>
                  obtain ⟨cn, vr, fh⟩ := p
                  simp only [hR] at hStep
                  cases hSet : copyThreadSpacesZombie executingCore st vtid cn vr args.cspaceRootData fh with
                  | error e => simp only [hSet] at hStep; cases hStep
                  | ok stU =>
                      simp only [hSet] at hStep
                      cases hStep
                      exact QueueLabelsFrame.copyThreadSpacesZombie executingCore hInv hSet
    all_goals try cases hStep
  case pageTableMap =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : Architecture.SyscallArgDecode.decodePageTableMapArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hX : callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0 with
          | none => simp only [hX] at hStep; cases hStep
          | some rootCPtr =>
            simp only [hX] at hStep
            cases hR : resolveCallerCapObject tid rootCPtr (some .write) st with
            | error e => simp only [hR] at hStep; cases hStep
            | ok p =>
                obtain ⟨_, rootId⟩ := p
                simp only [hR] at hStep
                exact QueueLabelsFrame.pageTableMap hInv hStep
    all_goals try cases hStep
  case pageTableUnmap =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      exact QueueLabelsFrame.pageTableUnmap hInv hStep
    all_goals try cases hStep
  case asidPoolAssign =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case asidPool pool => exact absurd hTgt (hNA pool hSy)
    all_goals try cases hStep

end SeLe4n.Kernel
