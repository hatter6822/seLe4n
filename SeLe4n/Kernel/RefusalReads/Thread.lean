-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.RefusalReads.CNode

/-!
# The thread and scheduling-context invocations' refusals, read in place

A refused thread or scheduling-context invocation is answered with the refusal
its specification would answer, read from the state before anything is written
or built, so the compiled arm never runs the specification to learn it.  Where
an operation's admitted predicate is exact, the reader is total and the arm is
`RefusalCarrying.ofCheckedExact`; where the predicate also asks that the writes
land in place (`bindNotificationInPlace`, `unbindNotificationInPlace`), the
reader answers every refusal the specification makes and the arm runs the
operation's own specification only on a state the reader finds no refusal in
(`RefusalCarrying.ofCheckedRefusing`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- `ThreadId.ofOptCode c` names a thread exactly when the code is nonzero. -/
theorem threadId_ofOptCode_isSome (c : Nat) :
    (SeLe4n.ThreadId.ofOptCode c).isSome = (c != 0) := by
  cases c <;> rfl

/-- `ObjId.ofOptCode c` names an object exactly when the code is nonzero. -/
theorem objId_ofOptCode_isSome (c : Nat) :
    (SeLe4n.ObjId.ofOptCode c).isSome = (c != 0) := by
  cases c <;> rfl

-- ============================================================================
-- Space change
-- ============================================================================

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The refusal a space change answers**, in `copyThreadSpaces`'s order. -/
@[inline] def copyThreadSpacesRefusal (st : SystemState) (vtid : SeLe4n.ValidThreadId)
    (cnSrc vrSrc : CSpaceAddr) (cnData : UInt64) : KernelError :=
  match st.getTcb? vtid.val with
  | none => .objectNotFound
  | some tcb =>
    if tcb.threadState != .Inactive || inferThreadState st vtid.val tcb != .Inactive then
      .illegalState
    else if !cspaceRootSourceAdmitted st cnSrc cnData then .illegalState
    else if !vspaceRootSourceAdmitted st vrSrc then .illegalState
    else .invalidCapability setSpaceFaultHandlerCapNumber

/-- A space change its checks refuse fails with `copyThreadSpacesRefusal`. -/
theorem copyThreadSpaces_of_refused {ec : Concurrency.CoreId} {st : SystemState}
    {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64}
    {fhSrc : CSpaceAddr}
    (h : copyThreadSpacesAdmitted st vtid cnSrc vrSrc cnData fhSrc = false) :
    copyThreadSpaces ec st vtid cnSrc vrSrc cnData fhSrc =
      .error (copyThreadSpacesRefusal st vtid cnSrc vrSrc cnData) := by
  unfold copyThreadSpacesAdmitted at h
  unfold copyThreadSpaces copyThreadSpacesRefusal
  cases hT : st.getTcb? vtid.val with
  | none => rfl
  | some tcb =>
    rw [hT] at h
    simp only at h ⊢
    cases hS : (tcb.threadState != .Inactive || inferThreadState st vtid.val tcb != .Inactive)
    · cases hC : cspaceRootSourceAdmitted st cnSrc cnData
      · simp
      · cases hV : vspaceRootSourceAdmitted st vrSrc
        · simp
        · cases hF : faultHandlerSourceAdmitted st fhSrc
          · simp
          · simp [hS, hC, hV, hF] at h
    · simp

-- ============================================================================
-- Scheduling-context binds
-- ============================================================================

/-- **The refusal a context's notification bind answers**, in
`schedContextBindNotification`'s order. -/
@[inline] def schedContextBindNotificationRefusal (st : SystemState)
    (vScId : SeLe4n.ValidObjId) (ntfnId : SeLe4n.ObjId) : KernelError :=
  match st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vScId.val) with
  | none => .objectNotFound
  | some sc =>
    if sc.notificationCode != 0 then .illegalState else
    match st.getNotification? ntfnId with
    | none => .objectNotFound
    | some _ => .illegalState

theorem schedContextBindNotification_of_refused {st : SystemState}
    {vScId : SeLe4n.ValidObjId} {ntfnId : SeLe4n.ObjId}
    (h : schedContextBindNotificationAdmitted st vScId ntfnId = false) :
    schedContextBindNotification vScId ntfnId st =
      .error (schedContextBindNotificationRefusal st vScId ntfnId) := by
  unfold schedContextBindNotificationAdmitted at h
  unfold schedContextBindNotification schedContextBindNotificationRefusal
  cases hS : st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vScId.val) with
  | none => rfl
  | some sc =>
    simp only [hS] at h ⊢
    by_cases hC : (sc.notificationCode != 0) = true
    · simp only [hC, ↓reduceIte]
    · simp only [hC, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hN : st.getNotification? ntfnId with
      | none => rfl
      | some ntfn =>
        simp only [hN, beq_eq_false_iff_ne, ne_eq] at h ⊢
        simp [h]

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The refusal a context's thread bind answers**, in
`SchedContextOps.schedContextBind`'s order. -/
@[inline] def schedContextBindRefusal (st : SystemState) (vScId : SeLe4n.ValidObjId)
    (vThreadId : SeLe4n.ValidThreadId) : KernelError :=
  match st.getSchedContextWitnessed? (SeLe4n.SchedContextId.ofObjId vScId.val) with
  | none => .objectNotFound
  | some ⟨sc, _⟩ =>
    if sc.boundThread.isSome then .illegalState
    else
      match st.getTcb? vThreadId.val with
      | none => .objectNotFound
      | some _ => .illegalState

theorem schedContextBind_of_refused {st : SystemState} {vScId : SeLe4n.ValidObjId}
    {vThreadId : SeLe4n.ValidThreadId}
    (h : SchedContextOps.schedContextDonateAdmitted st vScId vThreadId = false) :
    SchedContextOps.schedContextBind vScId vThreadId st =
      .error (schedContextBindRefusal st vScId vThreadId) := by
  unfold SchedContextOps.schedContextDonateAdmitted at h
  unfold SchedContextOps.schedContextBind schedContextBindRefusal
  cases hS : st.getSchedContextWitnessed? (SeLe4n.SchedContextId.ofObjId vScId.val) with
  | none => rfl
  | some p =>
    obtain ⟨sc, hSc⟩ := p
    simp only [hS] at h ⊢
    by_cases hB : sc.boundThread.isSome = true
    · simp only [hB, ↓reduceIte]
    · simp only [hB, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hT : st.getTcb? vThreadId.val with
      | none => rfl
      | some tcb =>
        simp only [hT] at h ⊢
        cases hBd : tcb.schedContextBinding <;> simp_all

/-- **The refusal a context's notification unbind-object answers**. -/
@[inline] def schedContextUnbindNotificationObjectRefusal (st : SystemState)
    (vScId : SeLe4n.ValidObjId) : KernelError :=
  match st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vScId.val) with
  | none => .objectNotFound
  | some _ => .illegalState

theorem schedContextUnbindNotificationObject_of_refused {st : SystemState}
    {vScId : SeLe4n.ValidObjId} {ntfnId : SeLe4n.ObjId}
    (h : SchedContextOps.schedContextUnbindNotificationObjectAdmitted st vScId ntfnId = false) :
    SchedContextOps.schedContextUnbindNotificationObject vScId ntfnId st =
      .error (schedContextUnbindNotificationObjectRefusal st vScId) := by
  unfold SchedContextOps.schedContextUnbindNotificationObjectAdmitted at h
  unfold SchedContextOps.schedContextUnbindNotificationObject
    schedContextUnbindNotificationObjectRefusal
  cases hS : st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vScId.val) with
  | none => rfl
  | some sc =>
    simp only [hS] at h ⊢
    simp [h]

-- ============================================================================
-- A thread's notification bind and unbind
-- ============================================================================

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The refusal a thread's notification bind answers**, in
`bindNotification`'s order; `none` where its checks pass.  The bind's admitted
predicate (`bindNotificationInPlace`) also asks that its writes land in place,
so a state this reader finds no refusal in is one the arm hands to the
specification. -/
@[inline] def bindNotificationRefusalAt (notificationId : SeLe4n.ObjId)
    (tcbId : SeLe4n.ThreadId) (st : SystemState) : Option KernelError :=
  match st.getNotification? notificationId with
  | some ntfn =>
    match lookupTcb st tcbId with
    | none => some .objectNotFound
    | some tcb =>
      if ntfn.boundTCBCode != 0 || tcb.boundNotificationCode != 0 || ntfn.waitHeadCode != 0 then
        some .illegalState
      else none
  | none => some (if (st.getObject? notificationId).isSome then .illegalState else .objectNotFound)

theorem bindNotification_of_refusalAt {notificationId : SeLe4n.ObjId} {tcbId : SeLe4n.ThreadId}
    {st : SystemState} {e : KernelError}
    (h : bindNotificationRefusalAt notificationId tcbId st = some e) :
    bindNotification notificationId tcbId st = .error e := by
  unfold bindNotificationRefusalAt at h
  unfold bindNotification
  cases hN : st.getNotification? notificationId with
  | none =>
    simp only [hN, Option.some.injEq] at h ⊢
    rw [← h]; split <;> rfl
  | some ntfn =>
    simp only [hN] at h ⊢
    cases hT : lookupTcb st tcbId with
    | none => simp only [hT, Option.some.injEq] at h ⊢; rw [h]
    | some tcb =>
      simp only [hT] at h ⊢
      have hB : (ntfn.boundTCB.isSome || tcb.boundNotification.isSome || ntfn.waitHeadCode != 0) =
          (ntfn.boundTCBCode != 0 || tcb.boundNotificationCode != 0 || ntfn.waitHeadCode != 0) := by
        simp only [Notification.boundTCB, TCB.boundNotification, threadId_ofOptCode_isSome,
          objId_ofOptCode_isSome]
      rw [hB]
      split at h
      · rename_i hC; simp only [Option.some.injEq] at h; simp only [hC, ↓reduceIte, h]
      · cases h

/-- **The bind's reader is exact**: where it finds no refusal, the bind is
admitted in place. -/
theorem bindNotificationInPlace_of_refusalAt_none {notificationId : SeLe4n.ObjId}
    {tcbId : SeLe4n.ThreadId} {st : SystemState}
    (h : bindNotificationRefusalAt notificationId tcbId st = none) :
    bindNotificationInPlace st notificationId tcbId = true := by
  unfold bindNotificationRefusalAt at h
  cases hN : st.getNotification? notificationId with
  | none => simp [hN] at h
  | some ntfn =>
  simp only [hN] at h
  cases hT : lookupTcb st tcbId with
  | none => simp [hT] at h
  | some tcb =>
  simp only [hT] at h
  have hR : tcbId.isReserved = false := by
    unfold lookupTcb at hT; cases hr : tcbId.isReserved <;> simp_all
  have hT' : st.getTcb? tcbId = some tcb := by
    unfold lookupTcb at hT; simpa [hR] using hT
  split at h
  · cases h
  rename_i hC
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hC
  obtain ⟨⟨h1, h2⟩, h3⟩ := hC
  have hnObj := (SystemState.getNotification?_eq_some_iff st _ ntfn).mp hN
  have htObj := (SystemState.getTcb?_eq_some_iff st tcbId tcb).mp hT'
  unfold bindNotificationInPlace storeLeavesIndexAndTypes storeKeepsKind
  simp [hR, hN, hT', h1, h2, h3, hnObj, htObj, KernelObject.objectType]

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The refusal a thread's notification unbind answers**, in
`unbindNotification`'s order; `none` where its checks pass.  The unbind's
admitted predicate (`unbindNotificationInPlace`) also asks that its writes land
in place and that the bound notification is stored, so a state this reader
finds no refusal in is one the arm hands to the specification. -/
@[inline] def unbindNotificationRefusalAt (tcbId : SeLe4n.ThreadId) (st : SystemState) :
    Option KernelError :=
  match lookupTcb st tcbId with
  | none => some .objectNotFound
  | some tcb => if tcb.boundNotificationCode == 0 then some .illegalState else none

/-- **The unbind's reader is exact**: where it finds no refusal, the unbind is
admitted. -/
theorem unbindNotificationAdmitted_of_refusalAt_none {tcbId : SeLe4n.ThreadId}
    {st : SystemState} (h : unbindNotificationRefusalAt tcbId st = none) :
    unbindNotificationAdmitted st tcbId = true := by
  unfold unbindNotificationRefusalAt at h
  cases hT : lookupTcb st tcbId with
  | none => simp [hT] at h
  | some tcb =>
  simp only [hT] at h
  have hR : tcbId.isReserved = false := by
    unfold lookupTcb at hT; cases hr : tcbId.isReserved <;> simp_all
  have hT' : st.getTcb? tcbId = some tcb := by
    unfold lookupTcb at hT; simpa [hR] using hT
  unfold unbindNotificationAdmitted boundNotificationCodeOf
  cases hc : tcb.boundNotificationCode with
  | zero => simp [hc] at h
  | succ c => simp [hR, hT', hc]

theorem unbindNotification_of_refusalAt {tcbId : SeLe4n.ThreadId} {st : SystemState}
    {e : KernelError} (h : unbindNotificationRefusalAt tcbId st = some e) :
    unbindNotification tcbId st = .error e := by
  unfold unbindNotificationRefusalAt at h
  unfold unbindNotification
  cases hT : lookupTcb st tcbId with
  | none => simp only [hT, Option.some.injEq] at h ⊢; rw [h]
  | some tcb =>
    simp only [hT] at h ⊢
    cases hc : tcb.boundNotificationCode with
    | zero =>
      simp only [hc, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      simp only [TCB.boundNotification, hc, SeLe4n.ObjId.ofOptCode, h]
    | succ k => simp [hc] at h

end SeLe4n.Kernel
