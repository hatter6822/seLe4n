/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.Invariant.SchedLinkFrame
import SeLe4n.Kernel.IPC.Invariant.FinaliseRetirable
import SeLe4n.Kernel.IPC.Invariant.CancelAllReachability
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Capability

/-!
# A thread's finalisation keeps every finalised thread finalised

WS-SX SX53.3 part 2: the delete loop's restarts end because each run that
stops has deleted a slot or finalised a thread, and nothing it does undoes a
finalisation.  This module proves the second half for a thread's finalisation
(`finaliseThread`): every thread the zombie loop reads as finalised
(`zombieThreadFinalised`) before it is still finalised after it.

* **A thread quiescent on its links stays so** (`quiescentThreadsKept`).  Each
  step of the finalisation writes the thread it acts on, which is not quiescent
  (each step's own guard says so), and threads some object names, which no
  quiescent thread is (`threadLinksQuiescent.namedByNone`); every other thread
  keeps what quiescence reads (`quiescentKeptOff`).  The yield steps clear a
  yield link and write nothing else quiescence reads, so they keep it outright.
* **No core takes a new hold** (`threadHoldsShrink`): the steps clear a core's
  current thread, FP/SIMD owner and resident, and set none.

Each half is derived per step from the finalisation's step predicates
(`finaliseThread_closed`), with the invariants each step reads carried along
(`finaliseStepInvariant`, the run-queue stage, `schedContextLinkInvariant`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId numCores)

-- ============================================================================
-- §1  What quiescence reads, and the frames over it
-- ============================================================================

/-- **What the finalised test reads of a thread's own record**: whether it is
quiescent on its links, and its id. -/
def _root_.SeLe4n.Model.TCB.quiescentView (t : TCB) : Bool × SeLe4n.ThreadId := (threadLinksQuiescent t, t.tid)

/-- **Some object of `s` names the thread `y`** (`objectNamesThread`). -/
def threadNamedAt (s : SystemState) (y : SeLe4n.ThreadId) : Prop :=
  ∃ (k : SeLe4n.ObjId) (o : KernelObject), s.objects[k]? = some o ∧
    objectNamesThread o (y.val + 1) = true

/-- **Every thread off `E` keeps what quiescence reads**, and holds a TCB exactly
where it did. -/
def quiescentKeptOff (E : SeLe4n.ThreadId → Prop) (s s' : SystemState) : Prop :=
  ∀ y : SeLe4n.ThreadId, ¬ E y →
    (s'.getTcb? y).map TCB.quiescentView = (s.getTcb? y).map TCB.quiescentView

/-- **Every thread quiescent on its links stays so, under its own id.** -/
def quiescentThreadsKept (s s' : SystemState) : Prop :=
  ∀ (y : SeLe4n.ThreadId) (t : TCB), s.getTcb? y = some t → threadLinksQuiescent t = true →
    ∃ t', s'.getTcb? y = some t' ∧ t'.tid = t.tid ∧ threadLinksQuiescent t' = true

/-- **No core takes a hold on a thread it did not hold**: current, FP/SIMD
owner or resident. -/
def threadHoldsShrink (s s' : SystemState) : Prop :=
  ∀ tid : SeLe4n.ThreadId, threadHeldOnSomeCore s' tid = true → threadHeldOnSomeCore s tid = true

namespace quiescentKeptOff

variable {E : SeLe4n.ThreadId → Prop}

theorem refl (s : SystemState) : quiescentKeptOff E s s := fun _ _ => rfl

theorem trans {a b c : SystemState} (h₁ : quiescentKeptOff E a b) (h₂ : quiescentKeptOff E b c) :
    quiescentKeptOff E a c := fun y hy => (h₂ y hy).trans (h₁ y hy)

theorem mono {E' : SeLe4n.ThreadId → Prop} {a b : SystemState} (h : quiescentKeptOff E a b)
    (hE : ∀ y, E y → E' y) : quiescentKeptOff E' a b := fun y hy => h y (fun e => hy (hE y e))

/-- A step keeping the view of every thread keeps it off any set. -/
theorem of_proj {a b : SystemState} (h : tcbProjKept TCB.quiescentView b a) :
    quiescentKeptOff E a b := fun y _ => h y

theorem of_objects {a b : SystemState} (h : b.objects = a.objects) : quiescentKeptOff E a b :=
  of_proj (tcbProjKept.of_objects h)

/-- A write of a thread in `E` keeps every other thread. -/
theorem updateTcb (s : SystemState) (w : SeLe4n.ThreadId) (f : TCB → TCB)
    (hInv : s.objects.invExt) (hw : E w) : quiescentKeptOff E s (s.updateTcb w f) := by
  intro y hy
  have hne : w.toObjId ≠ y.toObjId := fun h => by
    rw [SeLe4n.ThreadId.toObjId_injective w y h] at hw; exact hy hw
  rw [SystemState.updateTcb_getTcb?_ne s w f hInv y hne]

end quiescentKeptOff

namespace quiescentThreadsKept

theorem refl (s : SystemState) : quiescentThreadsKept s s := fun _ t h q => ⟨t, h, rfl, q⟩

theorem trans {a b c : SystemState} (h₁ : quiescentThreadsKept a b) (h₂ : quiescentThreadsKept b c) :
    quiescentThreadsKept a c := fun y t h q => by
  obtain ⟨m, hm, im, qm⟩ := h₁ y t h q
  obtain ⟨n, hn, i_n, qn⟩ := h₂ y m hm qm
  exact ⟨n, hn, i_n.trans im, qn⟩

/-- A view kept off no thread keeps every quiescent thread. -/
theorem of_off {a b : SystemState} (h : quiescentKeptOff (fun _ => False) a b) :
    quiescentThreadsKept a b := fun y t ht q => by
  have e := h y id
  rw [ht] at e
  cases hb : b.getTcb? y with
  | none => rw [hb] at e; cases e
  | some t' =>
    rw [hb] at e
    simp only [Option.map_some, Option.some.injEq, TCB.quiescentView, Prod.mk.injEq] at e
    exact ⟨t', rfl, e.2, e.1.trans q⟩

/-- **A step keeping the view off its own thread and the threads some object
names keeps every quiescent thread**, on a reachable state with the binding
pair, when its own thread is not quiescent: no object names a quiescent thread
(`threadLinksQuiescent.namedByNone`). -/
theorem of_named {a b : SystemState} {w : SeLe4n.ThreadId} (hR : ipcReachable a)
    (hBind : schedContextBindingConsistent a)
    (h : quiescentKeptOff (fun y => y = w ∨ threadNamedAt a y) a b)
    (hw : ∀ u, a.getTcb? w = some u → threadLinksQuiescent u = false) :
    quiescentThreadsKept a b := fun y t ht q => by
  have hOff : ¬ (y = w ∨ threadNamedAt a y) := by
    rintro (e | ⟨k, o, hk, hn⟩)
    · subst e; rw [hw t ht] at q; cases q
    · have hT : a.objects[y.toObjId]? = some (.tcb t) := (SystemState.getTcb?_eq_some_iff _ _ _).mp ht
      have e := threadLinksQuiescent.namedByNone hR hBind hT q hk
      exact absurd hn (by rw [show y.val = y.toObjId.val from rfl, e]; decide)
  have e := h y hOff
  rw [ht] at e
  cases hb : b.getTcb? y with
  | none => rw [hb] at e; cases e
  | some t' =>
    rw [hb] at e
    simp only [Option.map_some, Option.some.injEq, TCB.quiescentView, Prod.mk.injEq] at e
    exact ⟨t', rfl, e.2, e.1.trans q⟩

end quiescentThreadsKept

namespace threadHoldsShrink

theorem refl (s : SystemState) : threadHoldsShrink s s := fun _ h => h

theorem trans {a b c : SystemState} (h₁ : threadHoldsShrink a b) (h₂ : threadHoldsShrink b c) :
    threadHoldsShrink a c := fun t h => h₁ t (h₂ t h)

end threadHoldsShrink

namespace threadHoldsShrink

/-- **No core's current thread, FP/SIMD owner or resident is set** but to one it
held before: the holds shrink. -/
theorem of_parts {s s' : SystemState}
    (hC : ∀ c t, s'.scheduler.currentOnCore c = some t → s.scheduler.currentOnCore c = some t)
    (hF : ∀ c t, s'.machine.fpOwnerOnCore c = some t → s.machine.fpOwnerOnCore c = some t)
    (hR : ∀ c t, s'.machine.residentOnCore c = some t → s.machine.residentOnCore c = some t) :
    threadHoldsShrink s s' := fun tid h => by
  unfold threadHeldOnSomeCore threadCurrentOnSomeCore MachineState.fpOwnedOnSomeCore
    MachineState.residentOnSomeCore at h ⊢
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h ⊢
  rcases h with (⟨c, hc, e⟩ | ⟨c, hc, e⟩) | ⟨c, hc, e⟩
  · exact Or.inl (Or.inl ⟨c, hc, hC c tid e⟩)
  · exact Or.inl (Or.inr ⟨c, hc, hF c tid e⟩)
  · exact Or.inr ⟨c, hc, hR c tid e⟩

/-- A step keeping the scheduler's current slots and the machine keeps every
hold. -/
theorem of_eq {s s' : SystemState}
    (hC : ∀ c, s'.scheduler.currentOnCore c = s.scheduler.currentOnCore c)
    (hM : s'.machine = s.machine) : threadHoldsShrink s s' :=
  of_parts (fun c _ h => (hC c) ▸ h) (fun _ _ h => hM ▸ h) (fun _ _ h => hM ▸ h)

/-- **The release lets go of a thread's holds and takes none.** -/
theorem releaseCores (s : SystemState) (t : SeLe4n.ThreadId) :
    threadHoldsShrink s (finaliseThreadReleaseCores s t) := by
  refine of_parts (fun c _ h => by rwa [finaliseThreadReleaseCores_scheduler] at h)
    (fun c u h => ?_) (fun c u h => ?_)
  · unfold finaliseThreadReleaseCores at h; dsimp only at h
    unfold MachineState.releaseThread at h
    rw [MachineState.releaseThreadOnCores_fpOwnerOnCore] at h
    split at h
    · cases h
    · exact h
  · unfold finaliseThreadReleaseCores at h; dsimp only at h
    unfold MachineState.releaseThread at h
    rw [MachineState.releaseThreadOnCores_residentOnCore] at h
    split at h
    · cases h
    · exact h

end threadHoldsShrink

-- ============================================================================
-- §2  The steps that write no quiescent field: the release and the yield
-- ============================================================================

/-- **The release keeps every quiescent thread**: it writes no object. -/
theorem quiescentThreadsKept.releaseCores (s : SystemState) (t : SeLe4n.ThreadId) :
    quiescentThreadsKept s (finaliseThreadReleaseCores s t) :=
  .of_off (.of_objects (finaliseThreadReleaseCores_objects s t))

/-- **A write of the yield fields alone that sets no yield link keeps every
quiescent thread**: every thread keeps every field but its yield link and its
return registers, and its yield link is cleared or kept. -/
theorem quiescentThreadsKept.of_yieldWrites {s s' : SystemState}
    (hA : SystemState.objectsAgreeOffYield s' s) (hU : YieldToCodesUnset s' s) :
    quiescentThreadsKept s s' := fun y t ht q => by
  have e := hA.getTcb?_map TCB.withoutYieldWrites (fun _ => rfl) y
  rw [ht] at e
  cases hb : s'.getTcb? y with
  | none => rw [hb] at e; cases e
  | some t' =>
    rw [hb] at e
    simp only [Option.map_some, Option.some.injEq] at e
    have hq0 : t.yieldToCode = 0 := (threadLinksQuiescent_codes q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h0 : t'.yieldToCode = 0 := by
      have hk := hU.zero (k := y.toObjId) (fun h => h) (by
        rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp ht]; exact hq0)
      rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp hb] at hk; exact hk
    refine ⟨t', rfl, (by have k := congrArg TCB.tid e; exact k), ?_⟩
    rw [threadLinksQuiescent_eq_withoutYieldWrites h0, e, ← threadLinksQuiescent_eq_withoutYieldWrites hq0]
    exact q

theorem quiescentThreadsKept.cancelYieldTo (s : SystemState) (t : SeLe4n.ThreadId)
    (hInv : s.objects.invExt) : quiescentThreadsKept s (cancelYieldTo s t) :=
  .of_yieldWrites (SystemState.cancelYieldTo_objectsAgreeOffYield s t hInv)
    (SystemState.cancelYieldTo_yieldToCodesUnset s t hInv)

theorem quiescentThreadsKept.completeYieldFrom (s : SystemState) (c : SeLe4n.SchedContextId)
    (hInv : s.objects.invExt) : quiescentThreadsKept s (completeYieldFrom s c) :=
  .of_yieldWrites (SystemState.completeYieldFrom_objectsAgreeOffYield s c hInv)
    (SystemState.completeYieldFrom_yieldToCodesUnset s c hInv)

theorem threadHoldsShrink.cancelYieldTo (s : SystemState) (t : SeLe4n.ThreadId) :
    threadHoldsShrink s (cancelYieldTo s t) :=
  .of_eq (fun c => by rw [SystemState.cancelYieldTo_scheduler])
    (SystemState.cancelYieldTo_machine s t)

theorem threadHoldsShrink.completeYieldFrom (s : SystemState) (c : SeLe4n.SchedContextId) :
    threadHoldsShrink s (completeYieldFrom s c) :=
  .of_eq (fun _ => by rw [SystemState.completeYieldFrom_scheduler])
    (by rw [SystemState.completeYieldFrom_eq_objects])

-- ============================================================================
-- §3  The steps that write their own thread alone, or run links besides
-- ============================================================================

/-- A thread with its bound-notification code set is not quiescent. -/
theorem threadLinksQuiescent_false_of_boundNotification {u : TCB}
    (h : u.boundNotificationCode ≠ 0) : threadLinksQuiescent u = false := by
  cases q : threadLinksQuiescent u
  · rfl
  · exact absurd (threadLinksQuiescent_codes q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h

/-- A thread with its IPC state word set is not quiescent. -/
theorem threadLinksQuiescent_false_of_ipcStateCode {u : TCB}
    (h : u.ipcStateCode ≠ 0) : threadLinksQuiescent u = false := by
  cases q : threadLinksQuiescent u
  · rfl
  · exact absurd (threadLinksQuiescent_codes q).2.1 h

/-- A thread bound to a scheduling context is not quiescent. -/
theorem threadLinksQuiescent_false_of_scBinding {u : TCB}
    (h : u.scBindingScCode ≠ 0) : threadLinksQuiescent u = false := by
  cases q : threadLinksQuiescent u
  · rfl
  · exact absurd (threadLinksQuiescent_codes q).2.2.2.2.2.2.2.2.2.2.2.2.2.1 h

/-- A thread not suspended, or holding a message, is not quiescent. -/
theorem threadLinksQuiescent_false_of_active {u : TCB}
    (h : u.threadState ≠ .Inactive ∨ u.pendingMessage.isSome = true) :
    threadLinksQuiescent u = false := by
  cases q : threadLinksQuiescent u
  · rfl
  · obtain ⟨h1, -, -, h4, -⟩ := threadLinksQuiescent_codes q
    rcases h with h | h
    · exact absurd h1 h
    · rw [h4] at h; cases h

namespace quiescentThreadsKept

/-- **A step keeping the view off its own thread keeps every quiescent thread**
when its own thread is not quiescent. -/
theorem of_self {a b : SystemState} {w : SeLe4n.ThreadId}
    (h : quiescentKeptOff (· = w) a b)
    (hw : ∀ u, a.getTcb? w = some u → threadLinksQuiescent u = false) :
    quiescentThreadsKept a b := fun y t ht q => by
  have hOff : ¬ y = w := fun e => by subst e; rw [hw t ht] at q; cases q
  have e := h y hOff
  rw [ht] at e
  cases hb : b.getTcb? y with
  | none => rw [hb] at e; cases e
  | some t' =>
    rw [hb] at e
    simp only [Option.map_some, Option.some.injEq, TCB.quiescentView, Prod.mk.injEq] at e
    exact ⟨t', rfl, e.2, e.1.trans q⟩

end quiescentThreadsKept

namespace quiescentKeptOff

variable {E : SeLe4n.ThreadId → Prop}

/-- An object update that leaves every TCB a TCB as it is keeps every thread. -/
theorem modifyObject (s : SystemState) (k : SeLe4n.ObjId) {f : KernelObject → KernelObject}
    (hInv : s.objects.invExt) (hT : ∀ t, f (.tcb t) = .tcb t)
    (hN : ∀ o, (∀ t, o ≠ .tcb t) → ∀ t, f o ≠ .tcb t) : quiescentKeptOff E s (s.modifyObject k f) :=
  of_proj (tcbProjKept.modifyObject s k hInv hT hN)

/-- An in-place write of a thread in `E` keeps every other thread. -/
theorem mapTcbInPlace (s : SystemState) (w : SeLe4n.ThreadId) (f : TCB → TCB) (hw : E w) :
    quiescentKeptOff E s (s.mapTcbInPlace w f) := fun y hy => by
  have hne : w.toObjId ≠ y.toObjId := fun h => by
    rw [SeLe4n.ThreadId.toObjId_injective w y h] at hw; exact hy hw
  rw [SystemState.mapTcbInPlace_getTcb?_ne s w f y hne]

/-- A write by code of what quiescence does not read keeps every thread. -/
theorem updateTcbAtCode (s : SystemState) (k : Nat) (f : TCB → TCB)
    (hf : ∀ u, (f u).quiescentView = u.quiescentView) :
    quiescentKeptOff E s (s.updateTcbAtCode k f) := by
  unfold SystemState.updateTcbAtCode
  split
  · exact refl s
  · exact of_proj (tcbProjKept.mapTcbInPlace s _ hf)

/-- **The run unlink keeps every thread but the one it unlinks**: it writes its
neighbours' run links, which quiescence does not read. -/
theorem runUnlinkLinks (s : SystemState) (t : SeLe4n.ThreadId) (pv nx bpv bnx : Nat) (ht : E t) :
    quiescentKeptOff E s (s.runUnlinkLinks t pv nx bpv bnx) := by
  unfold SystemState.runUnlinkLinks
  have k1 := updateTcbAtCode (E := E) s pv (fun y => { y with runNextCode := nx }) (fun _ => rfl)
  have k2 := updateTcbAtCode (E := E) (s.updateTcbAtCode pv (fun y => { y with runNextCode := nx }))
    nx (fun y => { y with runPrevCode := pv }) (fun _ => rfl)
  have k3 := updateTcbAtCode (E := E) ((s.updateTcbAtCode pv (fun y => { y with runNextCode := nx })).updateTcbAtCode
    nx (fun y => { y with runPrevCode := pv })) bpv (fun y => { y with runBucketNextCode := bnx }) (fun _ => rfl)
  have k4 := updateTcbAtCode (E := E) (((s.updateTcbAtCode pv (fun y => { y with runNextCode := nx })).updateTcbAtCode
    nx (fun y => { y with runPrevCode := pv })).updateTcbAtCode bpv (fun y => { y with runBucketNextCode := bnx }))
    bnx (fun y => { y with runBucketPrevCode := bpv }) (fun _ => rfl)
  exact (((k1.trans k2).trans k3).trans k4).trans (mapTcbInPlace _ t _ ht)

/-- ...and so does the deschedule wherever the thread is placed. -/
theorem descheduleAtPlacement (s : SystemState) (t : SeLe4n.ThreadId) (ht : E t) :
    quiescentKeptOff E s (SeLe4n.Kernel.descheduleAtPlacement s t) := by
  unfold SeLe4n.Kernel.descheduleAtPlacement descheduleAt
  split
  · rename_i c _
    have hO : (removeRunnableOnCore s t c).objects = (s.runRemoveOnCore c t).objects := rfl
    intro y hy
    rw [SystemState.getTcb?_frame hO]
    have hR := SystemState.runRemoveOnCore_objects s c t
    by_cases hq : (s.runLinkOn c t).queued = true
    · rw [if_pos hq] at hR
      rw [SystemState.getTcb?_frame hR]
      exact runUnlinkLinks s t _ _ _ _ ht y hy
    · rw [if_neg hq] at hR
      rw [SystemState.getTcb?_frame hR]
  · exact refl s

end quiescentKeptOff

/-- The holds of a step writing the objects alone. -/
theorem threadHoldsShrink.of_objects_only {s s' : SystemState}
    (hS : s'.scheduler = s.scheduler) (hM : s'.machine = s.machine) : threadHoldsShrink s s' :=
  .of_eq (fun _ => by rw [hS]) hM

/-- **The deschedule clears a core's current slot or keeps it**, and writes no
hold record. -/
theorem threadHoldsShrink.descheduleAtPlacement (s : SystemState) (t : SeLe4n.ThreadId) :
    threadHoldsShrink s (SeLe4n.Kernel.descheduleAtPlacement s t) := by
  unfold SeLe4n.Kernel.descheduleAtPlacement descheduleAt
  split
  · rename_i c _
    refine .of_parts (fun d u h => ?_) (fun _ _ h => by rwa [removeRunnableOnCore_machine_eq] at h)
      (fun _ _ h => by rwa [removeRunnableOnCore_machine_eq] at h)
    unfold removeRunnableOnCore at h
    rw [SystemState.runDescheduleOnCore_currentOnCore] at h
    split at h
    · cases h
    · exact h
  · exact .refl s

/-- **The notification unbind keeps every quiescent thread**: it writes the
thread it unbinds, which is bound and so not quiescent, and a notification. -/
theorem quiescentThreadsKept.unbindStep (s : SystemState) (n : SeLe4n.ObjId) (t : SeLe4n.ThreadId)
    (hInv : s.objects.invExt) (hCode : boundNotificationCodeOf s t = n.val + 1) :
    quiescentThreadsKept s (storeUnbindNotification s t n) := by
  refine .of_self (w := t) ?_ (fun u hu => threadLinksQuiescent_false_of_boundNotification ?_)
  · unfold storeUnbindNotification
    exact (quiescentKeptOff.updateTcb (E := (· = t)) s t _ hInv rfl).trans
      (quiescentKeptOff.modifyObject _ n (f := mapNotificationObject fun n => { n with boundTCBCode := 0 })
        (SystemState.updateTcb_preserves_objects_invExt _ _ _ hInv) (fun _ => rfl) (fun o ho t' => by
          cases o with
          | tcb w => exact (ho w rfl).elim
          | notification _ => intro hc; cases hc
          | _ => exact ho t'))
  · simp only [boundNotificationCodeOf, hu] at hCode; rw [hCode]; omega

theorem threadHoldsShrink.unbindStep (s : SystemState) (n : SeLe4n.ObjId) (t : SeLe4n.ThreadId) :
    threadHoldsShrink s (storeUnbindNotification s t n) :=
  .of_objects_only (by unfold storeUnbindNotification SystemState.modifyObject; exact
    SystemState.updateTcb_scheduler s t _)
    (by unfold storeUnbindNotification SystemState.modifyObject; exact SystemState.updateTcb_machine s t _)

/-- **The suspend keeps every quiescent thread**: it deschedules and marks the
thread it suspends, which is active or holds a message, and writes its run
neighbours' run links. -/
theorem quiescentThreadsKept.suspendStep (s : SystemState) (t : SeLe4n.ThreadId) (tcb : TCB)
    (hInv : s.objects.invExt) (hT : s.getTcb? t = some tcb)
    (hS : tcb.threadState ≠ .Inactive ∨ tcb.pendingMessage.isSome = true) :
    quiescentThreadsKept s ((descheduleAtPlacement s t).updateTcb t finalisedSuspendMark) := by
  refine .of_self (w := t) ((quiescentKeptOff.descheduleAtPlacement (E := (· = t)) s t rfl).trans
    (quiescentKeptOff.updateTcb (E := (· = t)) _ t finalisedSuspendMark
      (descheduleAtPlacement_preserves_objects_invExt s t hInv) rfl))
    (fun u hu => ?_)
  rw [hT] at hu; cases hu
  exact threadLinksQuiescent_false_of_active hS

theorem threadHoldsShrink.suspendStep (s : SystemState) (t : SeLe4n.ThreadId) :
    threadHoldsShrink s ((SeLe4n.Kernel.descheduleAtPlacement s t).updateTcb t finalisedSuspendMark) :=
  (threadHoldsShrink.descheduleAtPlacement s t).trans
    (.of_objects_only (SystemState.updateTcb_scheduler _ t _) (SystemState.updateTcb_machine _ t _))

-- ============================================================================
-- §4  The endpoint cancel: the thread and its queue neighbours
-- ============================================================================

/-- A thread a TCB of `s` names is named. -/
theorem threadNamedAt.of_tcb {s : SystemState} {t y : SeLe4n.ThreadId} {tcb : TCB}
    (hT : s.getTcb? t = some tcb) (h : objectNamesThread (.tcb tcb) (y.val + 1) = true) :
    threadNamedAt s y :=
  ⟨t.toObjId, .tcb tcb, (SystemState.getTcb?_eq_some_iff _ _ _).mp hT, h⟩

/-- An endpoint-queue predecessor link, read back as its code. -/
theorem TCB.queuePPrevCode_of_tcbNext {u : TCB} {p : SeLe4n.ThreadId}
    (h : u.queuePPrev = some (.tcbNext p)) : u.queuePPrevCode = p.val + 1 + 1 := by
  have e : QueuePPrev.ofOptCode u.queuePPrevCode = some (.tcbNext p) := h
  generalize u.queuePPrevCode = c at e ⊢
  match c, e with
  | k + 2, e =>
    simp only [QueuePPrev.ofOptCode, Option.some.injEq, QueuePPrev.tcbNext.injEq] at e
    subst e; rfl

/-- The predecessor a thread's endpoint-queue link names is named by it. -/
theorem threadNamedAt.of_queuePPrev {s : SystemState} {t p : SeLe4n.ThreadId} {tcb : TCB}
    (hT : s.getTcb? t = some tcb) (h : tcb.queuePPrev = some (.tcbNext p)) : threadNamedAt s p :=
  .of_tcb hT (by simp [objectNamesThread, TCB.queuePPrevCode_of_tcbNext h])

/-- The successor a thread's endpoint-queue link names is named by it. -/
theorem threadNamedAt.of_queueNext {s : SystemState} {t n : SeLe4n.ThreadId} {tcb : TCB}
    (hT : s.getTcb? t = some tcb) (h : tcb.queueNext = some n) : threadNamedAt s n := by
  have e : SeLe4n.ThreadId.ofOptCode tcb.queueNextCode = some n := h
  rw [SeLe4n.ThreadId.ofOptCode_eq_some_iff] at e
  exact .of_tcb hT (by simp [objectNamesThread, e])

/-- **The endpoint-queue removal keeps every thread but the one it removes and
the neighbours that thread names.** -/
theorem quiescentKeptOff.storeQueueRemove (s : SystemState) (e : SeLe4n.ObjId) (q : Bool)
    (t : SeLe4n.ThreadId) (ep : Endpoint) (tcb : TCB) (hInv : s.objects.invExt)
    (hT : s.getTcb? t = some tcb) :
    quiescentKeptOff (fun y => y = t ∨ threadNamedAt s y) s
      (SeLe4n.Kernel.storeQueueRemove s e q t ep tcb) := by
  have hEnd : ∀ (b : Bool) (h tl : Nat) (o : KernelObject), (∀ u, o ≠ .tcb u) →
      ∀ u, endsSetEndpoint b h tl o ≠ .tcb u := by
    intro b h tl o ho u
    cases o with
    | tcb w => exact (ho w rfl).elim
    | endpoint _ => intro hc; cases hc
    | _ => exact ho u
  have hHead : ∀ (b : Bool) (c : Nat) (o : KernelObject), (∀ u, o ≠ .tcb u) →
      ∀ u, headAdvancedEndpoint b c o ≠ .tcb u := by
    intro b c o ho u
    cases o with
    | tcb w => exact (ho w rfl).elim
    | endpoint _ => intro hc; cases hc
    | _ => exact ho u
  generalize hE : (fun y => y = t ∨ threadNamedAt s y) = E
  have fin : ∀ (S : SystemState) (h tl : Nat), quiescentKeptOff E s S → S.objects.invExt →
      quiescentKeptOff E s ((S.modifyObject e (endsSetEndpoint q h tl)).updateTcb t tcbOffQueue) :=
    fun S h tl k i => (k.trans (quiescentKeptOff.modifyObject (E := E) S e i (fun _ => rfl)
      (hEnd q h tl))).trans (quiescentKeptOff.updateTcb (E := E) _ t _
        (modifyObject_preserves_objects_invExt i) (by rw [← hE]; exact Or.inl rfl))
  have succ : ∀ (S : SystemState) (n : SeLe4n.ThreadId), tcb.queueNext = some n →
      quiescentKeptOff E s S → S.objects.invExt →
      quiescentKeptOff E s (S.updateTcb n (queueUnlinkSuccessor tcb)) ∧
        (S.updateTcb n (queueUnlinkSuccessor tcb)).objects.invExt :=
    fun S n hn k i => ⟨k.trans (quiescentKeptOff.updateTcb (E := E) S n _ i
      (by rw [← hE]; exact Or.inr (threadNamedAt.of_queueNext hT hn))),
      SystemState.updateTcb_preserves_objects_invExt _ _ _ i⟩
  have pred : ∀ p : SeLe4n.ThreadId, tcb.queuePPrev = some (.tcbNext p) →
      quiescentKeptOff E s (s.updateTcb p (queueUnlinkPredecessor tcb)) ∧
        (s.updateTcb p (queueUnlinkPredecessor tcb)).objects.invExt :=
    fun p hp => ⟨quiescentKeptOff.updateTcb (E := E) s p _ hInv
      (by rw [← hE]; exact Or.inr (threadNamedAt.of_queuePPrev hT hp)),
      SystemState.updateTcb_preserves_objects_invExt _ _ _ hInv⟩
  have head : quiescentKeptOff E s (s.modifyObject e (headAdvancedEndpoint q tcb.queueNextCode)) ∧
      (s.modifyObject e (headAdvancedEndpoint q tcb.queueNextCode)).objects.invExt :=
    ⟨quiescentKeptOff.modifyObject (E := E) s e hInv (fun _ => rfl) (hHead q _),
      modifyObject_preserves_objects_invExt hInv⟩
  unfold SeLe4n.Kernel.storeQueueRemove
  rcases hp : tcb.queuePPrev with _ | _ | p <;> rcases hn : tcb.queueNext with _ | n <;>
    simp only []
  · exact fin _ _ _ (quiescentKeptOff.refl s) hInv
  · exact fin _ _ _ (succ s n hn (quiescentKeptOff.refl s) hInv).1 (succ s n hn (quiescentKeptOff.refl s) hInv).2
  · exact fin _ _ _ head.1 head.2
  · exact fin _ _ _ (succ _ n hn head.1 head.2).1 (succ _ n hn head.1 head.2).2
  · exact fin _ _ _ (pred p hp).1 (pred p hp).2
  · exact fin _ _ _ (succ _ n hn (pred p hp).1 (pred p hp).2).1 (succ _ n hn (pred p hp).1 (pred p hp).2).2

/-- A thread blocked on an endpoint is not quiescent. -/
theorem threadLinksQuiescent_false_of_blockedOnQueueSide {q : Bool} {e : SeLe4n.ObjId} {u : TCB}
    (h : blockedOnQueueSide q e u = true) : threadLinksQuiescent u = false := by
  cases hq : threadLinksQuiescent u
  · rfl
  · obtain ⟨-, h1, h2, -⟩ := threadLinksQuiescent_codes hq
    unfold blockedOnQueueSide at h
    rw [h1, h2] at h
    split at h <;> simp at h

/-- **The endpoint cancel keeps every quiescent thread**: it writes the thread
it cancels, which is blocked on the endpoint, and the neighbours it names. -/
theorem quiescentThreadsKept.endpointCancelStep (s : SystemState) (e : SeLe4n.ObjId) (q : Bool)
    (t : SeLe4n.ThreadId) (ep : Endpoint) (tcb : TCB) (hR : ipcReachable s)
    (hBind : schedContextBindingConsistent s) (hT : s.getTcb? t = some tcb)
    (hC : endpointBlockedCancellable s e q t ep tcb = true) :
    quiescentThreadsKept s (storeEndpointBlockedCancelled s e q t ep tcb) := by
  refine .of_named (w := t) hR hBind ?_ (fun u hu => ?_)
  · unfold storeEndpointBlockedCancelled
    exact (quiescentKeptOff.storeQueueRemove s e q t ep tcb hR.objects_invExt hT).trans
      (quiescentKeptOff.updateTcb (E := fun y => y = t ∨ threadNamedAt s y) _ t _
        (FinaliseFrame.storeQueueRemove s e q t ep tcb hR.objects_invExt).invExt (Or.inl rfl))
  · rw [hT] at hu; cases hu
    exact threadLinksQuiescent_false_of_blockedOnQueueSide
      (endpointBlockedCancellable_parts hC).1

-- ============================================================================
-- §5  The notification cancel: the thread and its queue neighbours
-- ============================================================================

/-- A thread not ready in IPC is not quiescent. -/
theorem threadLinksQuiescent_false_of_ipcState {u : TCB} (h : u.ipcState ≠ .ready) :
    threadLinksQuiescent u = false := by
  cases hq : threadLinksQuiescent u
  · rfl
  · exact absurd (threadLinksQuiescent_ipcState hq) h

namespace quiescentKeptOff

variable {E : SeLe4n.ThreadId → Prop}

/-- An in-place rewrite of an object that is no thread keeps every thread. -/
theorem rewriteObject (s : SystemState) (k : SeLe4n.ObjId) (new : KernelObject)
    (h : s.rewriteAdmissible k new) (hInv : s.objects.invExt) (hNew : ∀ u, new ≠ .tcb u) :
    quiescentKeptOff E s (s.rewriteObject k new h) := fun y _ => by
  by_cases hk : k = y.toObjId
  · subst hk
    obtain ⟨old, hOld, hTy, -⟩ := id h
    have e1 : (s.rewriteObject y.toObjId new h).getTcb? y = none := by
      unfold SystemState.getTcb?
      rw [SystemState.rewriteObject_objects_self _ _ _ _ hInv]
      cases new with
      | tcb u => exact absurd rfl (hNew u)
      | _ => rfl
    have e2 : s.getTcb? y = none := by
      unfold SystemState.getTcb?
      rw [hOld]
      cases old with
      | tcb u =>
        cases new with
        | tcb w => exact absurd rfl (hNew w)
        | _ => simp [KernelObject.objectType] at hTy
      | _ => rfl
    rw [e1, e2]
  · rw [SystemState.rewriteObject_getTcb?_ne _ _ _ _ hInv y hk]

/-- **The notification neighbours' unlink keeps every thread off `E`** when the
neighbours it writes are in `E`. -/
theorem unlinkNtfnNeighbours (s : SystemState) (prev next : Option SeLe4n.ThreadId)
    (hInv : s.objects.invExt) (hP : ∀ p, prev = some p → E p) (hN : ∀ n, next = some n → E n) :
    quiescentKeptOff E s (SeLe4n.Kernel.unlinkNtfnNeighbours s prev next) := by
  unfold SeLe4n.Kernel.unlinkNtfnNeighbours
  cases prev with
  | some p =>
    have k1 := updateTcb s p (fun t => { t with ntfnNextCode := SeLe4n.ThreadId.optCode next }) hInv
      (hP p rfl)
    have i1 := SystemState.updateTcb_preserves_objects_invExt s p
      (fun t => { t with ntfnNextCode := SeLe4n.ThreadId.optCode next }) hInv
    cases next with
    | some n => exact k1.trans (updateTcb _ n _ i1 (hN n rfl))
    | none => exact k1
  | none =>
    cases next with
    | some n => exact updateTcb s n _ hInv (hN n rfl)
    | none => exact refl s

end quiescentKeptOff

/-- The notification-queue predecessor a thread's link names is named by it. -/
theorem threadNamedAt.of_ntfnPrev {s : SystemState} {t p : SeLe4n.ThreadId} {tcb : TCB}
    (hT : s.getTcb? t = some tcb) (h : tcb.ntfnPrev = some p) : threadNamedAt s p := by
  have e : SeLe4n.ThreadId.ofOptCode tcb.ntfnPrevCode = some p := h
  rw [SeLe4n.ThreadId.ofOptCode_eq_some_iff] at e
  exact .of_tcb hT (by simp [objectNamesThread, e])

/-- The notification-queue successor a thread's link names is named by it. -/
theorem threadNamedAt.of_ntfnNext {s : SystemState} {t n : SeLe4n.ThreadId} {tcb : TCB}
    (hT : s.getTcb? t = some tcb) (h : tcb.ntfnNext = some n) : threadNamedAt s n := by
  have e : SeLe4n.ThreadId.ofOptCode tcb.ntfnNextCode = some n := h
  rw [SeLe4n.ThreadId.ofOptCode_eq_some_iff] at e
  exact .of_tcb hT (by simp [objectNamesThread, e])

/-- **The notification-queue removal keeps every thread but the one it removes
and the neighbours that thread names.** -/
theorem quiescentKeptOff.removeFromNotificationWaitQueue (s : SystemState) (t : SeLe4n.ThreadId)
    (tcb : TCB) (hInv : s.objects.invExt) (hT : s.getTcb? t = some tcb) :
    quiescentKeptOff (fun y => y = t ∨ threadNamedAt s y) s
      (SeLe4n.Kernel.removeFromNotificationWaitQueue s t) := by
  unfold SeLe4n.Kernel.removeFromNotificationWaitQueue
  rw [hT]
  dsimp only
  split
  · split
    · rename_i oid _ _ notif hN _
      have key : ∀ (n' : Notification) (h : s.rewriteAdmissible oid (.notification n'))
          (pv : Option SeLe4n.ThreadId), (∀ p, pv = some p → tcb.ntfnPrev = some p) →
          quiescentKeptOff (fun y => y = t ∨ threadNamedAt s y) s
            (SeLe4n.Kernel.unlinkNtfnNeighbours (SeLe4n.Kernel.clearNtfnLinks (s.rewriteObject oid (.notification n') h) t)
              pv tcb.ntfnNext) := by
        intro n' h pv hpv
        have i1 := SystemState.rewriteObject_preserves_objects_invExt s _ _ h hInv
        unfold SeLe4n.Kernel.clearNtfnLinks
        refine (quiescentKeptOff.rewriteObject (E := fun y => y = t ∨ threadNamedAt s y) s _ _ h
          hInv (fun u e => by cases e)).trans
          ((quiescentKeptOff.updateTcb (E := fun y => y = t ∨ threadNamedAt s y) _ t _ i1
            (Or.inl rfl)).trans (quiescentKeptOff.unlinkNtfnNeighbours _ _ _
              (SystemState.updateTcb_preserves_objects_invExt _ _ _ i1)
              (fun p hp => Or.inr (threadNamedAt.of_ntfnPrev hT (hpv p hp)))
              (fun n hn => Or.inr (threadNamedAt.of_ntfnNext hT hn))))
      refine key _ _ _ (fun p hp => ?_)
      split at hp
      · cases hp
      · exact hp
    · exact quiescentKeptOff.refl s
  · exact quiescentKeptOff.refl s

/-- **The notification cancel keeps every quiescent thread**: it writes the
thread it cancels, which waits on the notification, and the neighbours it
names. -/
theorem quiescentThreadsKept.notificationCancelStep (s : SystemState) (n : SeLe4n.ObjId)
    (t : SeLe4n.ThreadId) (tcb : TCB) (hR : ipcReachable s)
    (hBind : schedContextBindingConsistent s) (hT : s.getTcb? t = some tcb)
    (hIpc : tcb.ipcState = .blockedOnNotification n) :
    quiescentThreadsKept s (Lifecycle.Suspend.cancelIpcBlocking s t tcb) := by
  refine .of_named (w := t) hR hBind ?_ (fun u hu => ?_)
  · unfold Lifecycle.Suspend.cancelIpcBlocking
    rw [hIpc]
    dsimp only
    unfold Lifecycle.Suspend.restoreToReadyCancelled Lifecycle.Suspend.restoreToReadyStaging
    exact (quiescentKeptOff.removeFromNotificationWaitQueue s t tcb hR.objects_invExt hT).trans
      (quiescentKeptOff.updateTcb (E := fun y => y = t ∨ threadNamedAt s y) _ t _
        (removeFromNotificationWaitQueue_preserves_objects_invExt s t hR.objects_invExt) (Or.inl rfl))
  · rw [hT] at hu; cases hu
    exact threadLinksQuiescent_false_of_ipcState (by rw [hIpc]; intro h; cases h)

-- ============================================================================
-- §6  The orphan step: the caller, its reply-waiter neighbours and its server
-- ============================================================================

/-- A caller waiting on the server `x` holds `x` in its IPC state word. -/
theorem TCB.ipcStateCode_of_serverCode {u : TCB} {x : SeLe4n.ThreadId}
    (h : replyCallerServerCode u = x.val + 1) : u.ipcStateCode = x.val + 1 + 4 := by
  unfold replyCallerServerCode at h
  split at h
  · rename_i srv hb
    have e : (match ThreadIpcState.ofCodes u.ipcObjectCode u.ipcStateCode with
        | .blockedOnReply _ (some server) => some server
        | _ => none) = some srv := hb
    generalize u.ipcObjectCode = o at e
    generalize u.ipcStateCode = c at e ⊢
    rcases c with _ | _ | _ | _ | c
    · rcases o <;> simp [ThreadIpcState.ofCodes] at e
    all_goals simp only [ThreadIpcState.ofCodes] at e
    · cases e
    · cases e
    · cases e
    · split at e
      · rename_i hc
        cases e
        simp only [ThreadIpcState.blockedOnReply.injEq, SeLe4n.ThreadId.ofOptCode_eq_some_iff] at hc
        omega
      · cases e
  · cases h

namespace quiescentKeptOff

variable {E : SeLe4n.ThreadId → Prop}

/-- A write by code of a thread in `E` keeps every other thread. -/
theorem updateTcbAtCode_of (s : SystemState) (k : Nat) (f : TCB → TCB)
    (hk : k ≠ 0 → E (LinkedQueue.decode k)) : quiescentKeptOff E s (s.updateTcbAtCode k f) := by
  unfold SystemState.updateTcbAtCode
  split
  · exact refl s
  · rename_i h; exact mapTcbInPlace s _ f (hk h)

end quiescentKeptOff

/-- The thread a nonzero code names is named by any TCB holding the code in a
field `objectNamesThread` reads. -/
theorem threadNamedAt.of_code {s : SystemState} {t : SeLe4n.ThreadId} {tcb : TCB} {k : Nat}
    (hT : s.getTcb? t = some tcb) (hk : k ≠ 0)
    (h : ∀ y : SeLe4n.ThreadId, y.val + 1 = k → objectNamesThread (.tcb tcb) (y.val + 1) = true) :
    threadNamedAt s (LinkedQueue.decode k) :=
  .of_tcb hT (h _ (by simp only [LinkedQueue.decode]; omega))

/-- **The orphan step keeps every quiescent thread**: it writes the caller it
orphans, which is reply-blocked, its reply-waiter neighbours and its server,
each of which the caller names. -/
theorem quiescentThreadsKept.orphanStep (s : SystemState) (w x : SeLe4n.ThreadId) (t : TCB)
    (hR : ipcReachable s) (hBind : schedContextBindingConsistent s) (hT : s.getTcb? w = some t)
    (hS : replyCallerServerCode t = x.val + 1) :
    quiescentThreadsKept s (orphanReplyWaiter s w x) := by
  have hCode := TCB.ipcStateCode_of_serverCode hS
  refine .of_named (w := w) hR hBind ?_ (fun u hu => ?_)
  · let E : SeLe4n.ThreadId → Prop := fun y => y = w ∨ threadNamedAt s y
    have hT1 : (s.mapTcbInPlace w TCB.serverForgotten).getTcb? w = some t.serverForgotten := by
      rw [SystemState.mapTcbInPlace_getTcb?_self, hT]; rfl
    have k1 := quiescentKeptOff.mapTcbInPlace (E := E) s w TCB.serverForgotten (Or.inl rfl)
    unfold orphanReplyWaiter SystemState.unlinkReplyWaiter
    dsimp only
    rw [SystemState.replyPrevCode_eq_getTcb?, SystemState.replyNextCode_eq_getTcb?, hT1]
    simp only [Option.map_some, Option.getD_some]
    refine k1.trans ((quiescentKeptOff.updateTcbAtCode_of (E := E) _ _ _ (fun hk => Or.inr ?_)).trans
      ((quiescentKeptOff.updateTcbAtCode_of (E := E) _ _ _ (fun hk => Or.inr ?_)).trans
      ((quiescentKeptOff.mapTcbInPlace (E := E) _ x _ (Or.inr ?_)).trans
      (quiescentKeptOff.mapTcbInPlace (E := E) _ w _ (Or.inl rfl)))))
    · exact threadNamedAt.of_code hT hk (fun y hy => by
        simp only [objectNamesThread, TCB.serverForgotten] at hy ⊢; simp [hy])
    · exact threadNamedAt.of_code hT hk (fun y hy => by
        simp only [objectNamesThread, TCB.serverForgotten] at hy ⊢; simp [hy])
    · exact .of_tcb hT (by simp [objectNamesThread, hCode])
  · rw [hT] at hu; cases hu
    exact threadLinksQuiescent_false_of_ipcStateCode (by rw [hCode]; omega)

-- ============================================================================
-- §7  The cut: no thread's view moves
-- ============================================================================

/-- A thread holding a context on loan has its binding code set. -/
theorem TCB.scBindingScCode_ne_zero_of_donated {u : TCB} {c : SeLe4n.SchedContextId}
    {o : SeLe4n.ThreadId} (h : u.schedContextBinding = .donated c o) : u.scBindingScCode ≠ 0 := by
  intro e
  unfold TCB.schedContextBinding SchedContextBinding.ofCodes at h
  rw [e] at h
  cases h

/-- **The head cut keeps every thread's view**: it writes a reply, a context and,
when the context's holder holds it on loan, the holder's owner code; the holder
is bound, so not quiescent either side, and keeps its id. -/
theorem quiescentKeptOff.cutCancelledCallerHead {E : SeLe4n.ThreadId → Prop} (s : SystemState)
    (tcb : TCB) (hInv : s.objects.invExt) :
    quiescentKeptOff E s (Lifecycle.Suspend.cutCancelledCallerHead s tcb) :=
  (Lifecycle.Suspend.cutCancelledCallerHead_closed
    (fun s' => s'.objects.invExt ∧ quiescentKeptOff E s s')
    (fun a a1 rid r scId ⟨hI, hP⟩ _ hR hS => by
      have hI1 := storeObject_preserves_objects_invExt a _ _ _ hI hS
      refine ⟨SystemState.updateSchedContext_preserves_objects_invExt _ scId _ hI1, fun y hy => ?_⟩
      rw [SystemState.updateSchedContext_getTcb? _ _ _ hI1,
        storeObject_replyAt_getTcb?_eq a a1 rid r _ hR hI hS]
      exact hP y hy)
    (fun a _ holder ht _ ⟨hI, hP⟩ _ hHt hD => by
      refine ⟨by
        rw [markKeyChangeFrom_objects]
        exact SystemState.updateTcb_preserves_objects_invExt _ _ _ hI, fun y hy => ?_⟩
      rw [markKeyChangeFrom_getTcb?, ← hP y hy]
      by_cases e : holder = y
      · subst e
        rw [SystemState.updateTcb_getTcb?_self _ _ _ hI, hHt]
        have hB := TCB.scBindingScCode_ne_zero_of_donated hD
        simp only [Option.map_some, Option.some.injEq, TCB.quiescentView, Prod.mk.injEq, and_true]
        rw [threadLinksQuiescent_false_of_scBinding hB,
          threadLinksQuiescent_false_of_scBinding (u := { ht with scBindingOwnerCode := 0 }) hB]
      · rw [SystemState.updateTcb_getTcb?_ne _ _ _ hI y
          (fun h => e (SeLe4n.ThreadId.toObjId_injective _ _ h))])
    s tcb ⟨hInv, quiescentKeptOff.refl s⟩).2

/-- **The cut keeps every quiescent thread.** -/
theorem quiescentThreadsKept.cutStep (s : SystemState) (tcb : TCB) (hInv : s.objects.invExt) :
    quiescentThreadsKept s (Lifecycle.Suspend.cutCancelledCallerHead s tcb) :=
  .of_off (quiescentKeptOff.cutCancelledCallerHead s tcb hInv)

/-- **The cut takes no new hold**: it writes no core's current thread, and only
a key hook beside the objects. -/
theorem threadHoldsShrink.cutStep (s : SystemState) (tcb : TCB) :
    threadHoldsShrink s (Lifecycle.Suspend.cutCancelledCallerHead s tcb) := by
  have k := Lifecycle.Suspend.cutCancelledCallerHead_closed
    (fun s' => (∀ c, s'.scheduler.currentOnCore c = s.scheduler.currentOnCore c) ∧
      s'.machine = s.machine)
    (fun a a1 _ _ _ hP _ _ hS => by
      dsimp only at hP ⊢
      rw [SystemState.updateSchedContext_scheduler, storeObject_scheduler_eq a a1 _ _ hS,
        SystemState.updateSchedContext_machine, storeObject_machine_eq _ _ _ _ hS]
      exact hP)
    (fun _ _ _ _ _ hP _ _ _ => by
      dsimp only at hP ⊢
      refine ⟨fun c => ?_, ?_⟩
      · rw [markKeyChangeFrom_currentOnCore, SystemState.updateTcb_scheduler]; exact hP.1 c
      · rw [markKeyChangeFrom_machine, SystemState.updateTcb_machine]; exact hP.2)
    s tcb ⟨fun _ => rfl, rfl⟩
  exact .of_eq k.1 k.2

-- ============================================================================
-- §8  The context release: the bound thread alone
-- ============================================================================

/-- **The bound unbind keeps every thread's view but the thread it unbinds**: it
writes a context, the replenish queue and that thread. -/
theorem quiescentKeptOff.cancelBoundDonationOnCore (s s' : SystemState) (t : SeLe4n.ThreadId)
    (tcb : TCB) (hInv : s.objects.invExt)
    (h : SeLe4n.Kernel.cancelBoundDonationOnCore s t tcb = .ok s') :
    quiescentKeptOff (· = t) s s' := fun y hy => by
  unfold SeLe4n.Kernel.cancelBoundDonationOnCore at h
  split at h
  · rename_i scId _
    injection h with h
    subst h
    have hI1 := SystemState.updateSchedContext_preserves_objects_invExt s scId
      (fun sc => { sc with boundThreadCode := 0, isActive := false }) hInv
    rw [markKeyChangeFrom_getTcb?, SystemState.updateTcb_getTcb?_ne _ _ _
      (SchedContextOps.purgeReplenishment_objects_invExt _ scId hI1) y
      (fun e => hy (SeLe4n.ThreadId.toObjId_injective _ _ e).symm),
      SchedContextOps.purgeReplenishment_getTcb?, SystemState.updateSchedContext_getTcb? _ _ _ hInv]
  · cases h

/-- **The context release keeps every quiescent thread**: the thread it unbinds
is bound to the context, so not quiescent. -/
theorem quiescentThreadsKept.scReleaseStep (s s' : SystemState) (t : SeLe4n.ThreadId) (tcb : TCB)
    (x : SeLe4n.ObjId) (hInv : s.objects.invExt) (hT : s.getTcb? t = some tcb)
    (hB : tcb.scBindingScCode = x.val + 1)
    (h : cancelBoundDonationOnCore s t { tcb with scBindingOwnerCode := 0 } = .ok s') :
    quiescentThreadsKept s s' :=
  .of_self (quiescentKeptOff.cancelBoundDonationOnCore s s' t _ hInv h) (fun u hu => by
    rw [hT] at hu; cases hu
    exact threadLinksQuiescent_false_of_scBinding (by rw [hB]; omega))

/-- **The context release takes no new hold.** -/
theorem threadHoldsShrink.scReleaseStep (s s' : SystemState) (t : SeLe4n.ThreadId) (tcb : TCB)
    (h : cancelBoundDonationOnCore s t tcb = .ok s') : threadHoldsShrink s s' :=
  .of_eq (fun c => (cancelBoundDonationOnCore_runQueue_current_eq s s' t tcb c h).2)
    (cancelBoundDonationOnCore_machine_eq s s' t tcb h)

-- ============================================================================
-- §9  The reply step: the caller's cancel, the holder's deschedule, the revert
-- ============================================================================

namespace quiescentKeptOff

variable {E : SeLe4n.ThreadId → Prop}

/-- A step keeping every thread's record keeps every view. -/
theorem of_getTcb {a b : SystemState} (h : ∀ y, b.getTcb? y = a.getTcb? y) :
    quiescentKeptOff E a b := fun y _ => by rw [h y]

/-- **A donation pop keeping every thread off `E` keeps every view off `E`**: a
pop materialises and drops no thread (`donationPopFrame`), so a thread it keeps
where it was is all it can be. -/
theorem of_popFrame {a b : SystemState} (hF : donationPopFrame a b)
    (hW : ∀ y : SeLe4n.ThreadId, ¬ E y → ∀ t, a.objects[y.toObjId]? = some (.tcb t) →
      b.objects[y.toObjId]? = some (.tcb t)) : quiescentKeptOff E a b := fun y hy => by
  unfold SystemState.getTcb?
  cases hb : b.objects[y.toObjId]? with
  | some o =>
    cases o with
    | tcb t' =>
      obtain ⟨t, ha, -⟩ := hF.tcbBack _ t' hb
      rw [hW y hy t ha] at hb; cases hb
      rw [ha]
    | _ =>
      cases ha : a.objects[y.toObjId]? with
      | none => rfl
      | some o =>
        cases o with
        | tcb t => rw [hW y hy t ha] at hb; cases hb
        | _ => rfl
  | none =>
    cases ha : a.objects[y.toObjId]? with
    | none => rfl
    | some o =>
      cases o with
      | tcb t => rw [hW y hy t ha] at hb; cases hb
      | _ => rfl

end quiescentKeptOff

/-- The thread a context names as bound is named. -/
theorem threadNamedAt.of_boundThread {s : SystemState} {c : SeLe4n.SchedContextId}
    {sc : SchedContext} {h : SeLe4n.ThreadId} (hSc : s.getSchedContext? c = some sc)
    (hB : sc.boundThread = some h) : threadNamedAt s h := by
  have e : SeLe4n.ThreadId.ofOptCode sc.boundThreadCode = some h := hB
  rw [SeLe4n.ThreadId.ofOptCode_eq_some_iff] at e
  exact ⟨c.toObjId, .schedContext sc, (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc,
    by simp [objectNamesThread, e]⟩

/-- The holder a cancelled caller's donation names holds the context the frame
heads, so the context names it. -/
theorem threadNamedAt.of_cancelledCallerDonation {s : SystemState} {c : SeLe4n.ThreadId}
    {t : TCB} {scId : SeLe4n.SchedContextId} {h : SeLe4n.ThreadId}
    (hD : Lifecycle.Suspend.cancelledCallerDonation? s c t = some (scId, h)) : threadNamedAt s h := by
  obtain ⟨-, rid, -, -, hH⟩ := Lifecycle.Suspend.cancelledCallerDonation?_eq_some hD
  unfold replyFrameHeadHolder? at hH
  split at hH
  · cases hH
  · split at hH
    · cases hH
    · rename_i holder hB
      cases hH
      cases hSc : s.getSchedContext? scId with
      | none => rw [hSc] at hB; cases hB
      | some sc => rw [hSc] at hB; exact .of_boundThread hSc hB

/-- **The donation return to a cancelled caller keeps every thread's view but
the caller's and the holder's**, the holder named by the context it holds. -/
theorem quiescentKeptOff.returnDonationToCancelledCaller (s : SystemState) (c : SeLe4n.ThreadId)
    (t : TCB) (hInv : s.objects.invExt) :
    quiescentKeptOff (fun y => y = c ∨ threadNamedAt s y) s
      (Lifecycle.Suspend.returnDonationToCancelledCaller s c t) :=
  Lifecycle.Suspend.returnDonationToCancelledCaller_elimPops (quiescentKeptOff.refl s)
    (fun scId holder n s' hD hR => quiescentKeptOff.of_popFrame
      (returnDonatedSchedContext_donationPopFrame hInv hR) (fun y hy u hu =>
        returnDonatedSchedContext_other_tcb_eq s s' holder scId c n hInv hR _ u
          (fun e => hy (Or.inl (SeLe4n.ThreadId.toObjId_injective _ _ e)))
          (fun e => hy (Or.inr (by
            rw [SeLe4n.ThreadId.toObjId_injective _ _ e]
            exact threadNamedAt.of_cancelledCallerDonation hD))) hu))
    (fun scId holder n s' hD hK => by
      have hF := keepDonatedSchedContext_donationPopFrame hInv hK
      refine quiescentKeptOff.of_popFrame hF (fun y hy u hu => ?_)
      obtain ⟨u', hu', -⟩ := hF.tcbFwd _ u hu
      rcases keepDonatedSchedContext_tcb_split hInv hK y u' hu' with ⟨e, -⟩ | ⟨-, e⟩
      · subst e; exact absurd (Or.inr (threadNamedAt.of_cancelledCallerDonation hD)) hy
      · rw [hu] at e; cases e; exact hu')

/-- **The cancel of a reply-blocked caller keeps every thread's view but the
caller's and the threads it names**: the donation return writes the caller and
the holder; the frame cut writes replies; the restore and the consume write the
caller; the reply-waiter unlink writes the caller, its neighbours, which it
names with the reply-waiter links every earlier write kept, and its server,
which it names with its state word. -/
theorem quiescentKeptOff.cancelReplyArm (s : SystemState) (c : SeLe4n.ThreadId) (t : TCB)
    (hInv : s.objects.invExt) (hT : s.getTcb? c = some t) {e : SeLe4n.ObjId}
    {rt : Option SeLe4n.ThreadId} (hIpc : t.ipcState = .blockedOnReply e rt) :
    quiescentKeptOff (fun y => y = c ∨ threadNamedAt s y) s
      (Lifecycle.Suspend.cancelIpcBlocking s c t) := by
  let E : SeLe4n.ThreadId → Prop := fun y => y = c ∨ threadNamedAt s y
  let P : TCB → Nat × Nat := fun u => (u.replyWaiterPrevCode, u.replyWaiterNextCode)
  unfold Lifecycle.Suspend.cancelIpcBlocking
  rw [hIpc]
  dsimp only
  generalize hm1 : Lifecycle.Suspend.returnDonationToCancelledCaller s c t = m1
  generalize hm2 : cutThreadReplyFrameOut m1 t = m2
  generalize hm3 : Lifecycle.Suspend.restoreToReadyCancelled m2 c = m3
  generalize hm4 : Lifecycle.Suspend.consumeReplyLink m3 c t = m4
  have i1 : m1.objects.invExt := by
    rw [← hm1]; exact Lifecycle.Suspend.returnDonationToCancelledCaller_preserves_objects_invExt s c t hInv
  have i2 : m2.objects.invExt := by rw [← hm2]; exact cutThreadReplyFrameOut_preserves_objects_invExt m1 t i1
  have i3 : m3.objects.invExt := by
    rw [← hm3]; exact SystemState.updateTcb_preserves_objects_invExt m2 c _ i2
  have k1 : quiescentKeptOff E s m1 := by
    rw [← hm1]; exact quiescentKeptOff.returnDonationToCancelledCaller s c t hInv
  have k2 : quiescentKeptOff E m1 m2 := by
    rw [← hm2]; exact quiescentKeptOff.of_getTcb (cutThreadReplyFrameOut_getTcb?_eq m1 t i1)
  have k3 : quiescentKeptOff E m2 m3 := by
    rw [← hm3]; exact quiescentKeptOff.updateTcb m2 c _ i2 (Or.inl rfl)
  have k4 : quiescentKeptOff E m3 m4 := by
    rw [← hm4]; intro y hy
    rw [consumeReplyLink_getTcb?_ne m3 c t i3 y (fun e => hy (Or.inl e))]
  -- the caller's reply-waiter links, kept up to the unlink
  have p1 : (m1.getTcb? c).map P = (s.getTcb? c).map P := by
    rw [← hm1]
    exact Lifecycle.Suspend.returnDonationToCancelledCaller_elimFrame
      (P := fun x => (x.getTcb? c).map P = (s.getTcb? c).map P) hInv rfl
      (fun _ hF => hF.getTcb?_map_eq P (fun _ _ _ => rfl) c)
  have p4 : (m4.getTcb? c).map P = some (P t) := by
    rw [← hm4, consumeReplyLink_map_frame P (fun _ => rfl) m3 c t i3 c, ← hm3,
      Lifecycle.Suspend.restoreToReadyCancelled_tcb m2 c i2, ← hm2,
      cutThreadReplyFrameOut_getTcb?_eq m1 t i1, Option.map_map]
    have q : P ∘ TCB.restoredToRestart = P := by
      funext u; simp [P, TCB.restoredToRestart, TCB.restoredToReady, TCB.setIpcState]
    rw [q, p1, hT]; rfl
  refine k1.trans (k2.trans (k3.trans (k4.trans ?_)))
  cases hS : t.blockingServer? with
  | none => exact quiescentKeptOff.refl _
  | some x =>
    have hCode : t.ipcStateCode = x.val + 1 + 4 :=
      TCB.ipcStateCode_of_serverCode (by unfold replyCallerServerCode; rw [hS])
    show quiescentKeptOff E m4 (m4.unlinkReplyWaiter c x)
    unfold SystemState.unlinkReplyWaiter
    dsimp only
    have ePv : m4.replyPrevCode c = t.replyWaiterPrevCode := by
      rw [SystemState.replyPrevCode_eq_getTcb?]
      have := congrArg (Option.map Prod.fst) p4
      simp only [Option.map_map] at this
      rw [show (TCB.replyWaiterPrevCode) = Prod.fst ∘ P from rfl, this]; rfl
    have eNx : m4.replyNextCode c = t.replyWaiterNextCode := by
      rw [SystemState.replyNextCode_eq_getTcb?]
      have := congrArg (Option.map Prod.snd) p4
      simp only [Option.map_map] at this
      rw [show (TCB.replyWaiterNextCode) = Prod.snd ∘ P from rfl, this]; rfl
    rw [ePv, eNx]
    refine (quiescentKeptOff.updateTcbAtCode_of (E := E) _ _ _ (fun hk => Or.inr ?_)).trans
      ((quiescentKeptOff.updateTcbAtCode_of (E := E) _ _ _ (fun hk => Or.inr ?_)).trans
      ((quiescentKeptOff.mapTcbInPlace (E := E) _ x _ (Or.inr ?_)).trans
      (quiescentKeptOff.mapTcbInPlace (E := E) _ c _ (Or.inl rfl))))
    · exact threadNamedAt.of_code hT hk (fun y hy => by simp [objectNamesThread, hy])
    · exact threadNamedAt.of_code hT hk (fun y hy => by simp [objectNamesThread, hy])
    · exact .of_tcb hT (by simp [objectNamesThread, hCode])

/-- **What quiescence reads off the run links and the boost**: a record agreeing
with a quiescent one off its run-queue fields and its boost, linked into no run
queue and holding the same reply-waiter links, is quiescent, under the same id. -/
theorem threadLinksQuiescent_of_offRunLinks {t t' : TCB} {p : Nat}
    (hE : t'.withoutRunLinks = { t with pipBoostCode := p }.withoutRunLinks)
    (hR : t'.runCoreCode = 0) (hV : t'.replyView = t.replyView) (hq : threadLinksQuiescent t = true) :
    threadLinksQuiescent t' = true ∧ t'.tid = t.tid := by
  have e := TCB.proj_eq_of_withoutRunLinks_eq (fun u : TCB => (u.threadState, u.ipcStateCode,
    u.ipcObjectCode, u.pendingMessage, u.queueNextCode, u.queuePrevCode, u.queuePPrevCode,
    u.ntfnNextCode, u.ntfnPrevCode, u.scBindingScCode, u.scBindingOwnerCode,
    u.boundNotificationCode, u.replyObjectCode, u.pendingReceiveReplyCode, u.timeoutBudget,
    u.yieldToCode, u.tid)) hE
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ := e
  have v := congrArg (fun r : ReplyView => (r.prevCode, r.nextCode, r.headCode)) hV
  simp only [TCB.replyView, Prod.mk.injEq] at v
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, -, k11, k12, k13, k14, k15, k16, k17, k18, k19,
    k20⟩ := threadLinksQuiescent_codes hq
  refine ⟨?_, e17⟩
  simp only [threadLinksQuiescent, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    and_assoc]
  exact ⟨e1.trans k1, e2.trans k2, e3.trans k3, e4.trans k4, e5.trans k5, e6.trans k6,
    e7.trans k7, e8.trans k8, e9.trans k9, hR, v2.trans k11, v1.trans k12, v3.trans k13,
    e10.trans k14, e11.trans k15, e12.trans k16, e13.trans k17, e14.trans k18, e15.trans k19,
    e16.trans k20⟩

namespace quiescentThreadsKept

/-- **A write of one thread that keeps it quiescent where it was** keeps every
quiescent thread. -/
theorem mapTcbInPlace_mono (s : SystemState) (w : SeLe4n.ThreadId) (f : TCB → TCB)
    (hf : ∀ u, threadLinksQuiescent u = true → threadLinksQuiescent (f u) = true ∧ (f u).tid = u.tid) :
    quiescentThreadsKept s (s.mapTcbInPlace w f) := fun y t ht q => by
  by_cases e : w = y
  · subst e
    rw [SystemState.mapTcbInPlace_getTcb?_self, ht]
    exact ⟨f t, rfl, (hf t q).2, (hf t q).1⟩
  · rw [SystemState.mapTcbInPlace_getTcb?_ne s w f y
      (fun h => e (SeLe4n.ThreadId.toObjId_injective _ _ h))]
    exact ⟨t, ht, rfl, q⟩

/-- **The run unlink keeps every quiescent thread**: its neighbours' run links
are not read, and its own thread's run core, cleared, is clear on a quiescent
thread already. -/
theorem runUnlinkLinks (s : SystemState) (t : SeLe4n.ThreadId) (pv nx bpv bnx : Nat) :
    quiescentThreadsKept s (s.runUnlinkLinks t pv nx bpv bnx) := by
  unfold SystemState.runUnlinkLinks
  have k1 := quiescentKeptOff.updateTcbAtCode (E := fun _ => False) s pv
    (fun y => { y with runNextCode := nx }) (fun _ => rfl)
  have k2 := quiescentKeptOff.updateTcbAtCode (E := fun _ => False)
    (s.updateTcbAtCode pv (fun y => { y with runNextCode := nx }))
    nx (fun y => { y with runPrevCode := pv }) (fun _ => rfl)
  have k3 := quiescentKeptOff.updateTcbAtCode (E := fun _ => False)
    ((s.updateTcbAtCode pv (fun y => { y with runNextCode := nx })).updateTcbAtCode
    nx (fun y => { y with runPrevCode := pv })) bpv (fun y => { y with runBucketNextCode := bnx })
    (fun _ => rfl)
  have k4 := quiescentKeptOff.updateTcbAtCode (E := fun _ => False)
    (((s.updateTcbAtCode pv (fun y => { y with runNextCode := nx })).updateTcbAtCode
    nx (fun y => { y with runPrevCode := pv })).updateTcbAtCode bpv
    (fun y => { y with runBucketNextCode := bnx })) bnx (fun y => { y with runBucketPrevCode := bpv })
    (fun _ => rfl)
  refine (of_off (((k1.trans k2).trans k3).trans k4)).trans
    (mapTcbInPlace_mono _ t TCB.detachRun (fun v qv => ?_))
  have h0 := (threadLinksQuiescent_codes qv).2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, rfl⟩
  unfold threadLinksQuiescent at qv ⊢
  simp only [TCB.detachRun]
  rw [h0] at qv
  exact qv

/-- **The deschedule keeps every quiescent thread**, whichever thread it takes
off: it writes run links, which quiescence does not read, and clears its
thread's run core, which a quiescent thread has clear. -/
theorem descheduleAtPlacement (s : SystemState) (t : SeLe4n.ThreadId) :
    quiescentThreadsKept s (SeLe4n.Kernel.descheduleAtPlacement s t) := by
  unfold SeLe4n.Kernel.descheduleAtPlacement descheduleAt
  split
  · rename_i c _
    have hO : (removeRunnableOnCore s t c).objects = (s.runRemoveOnCore c t).objects := rfl
    have hR := SystemState.runRemoveOnCore_objects s c t
    intro y u hu q
    rw [SystemState.getTcb?_frame hO]
    by_cases hq : (s.runLinkOn c t).queued = true
    · rw [if_pos hq] at hR
      rw [SystemState.getTcb?_frame hR]
      exact runUnlinkLinks s t _ _ _ _ y u hu q
    · rw [if_neg hq] at hR
      rw [SystemState.getTcb?_frame hR]
      exact ⟨u, hu, rfl, q⟩
  · exact refl s

/-- **The priority-inheritance walk keeps every quiescent thread**: each thread
it writes keeps every field but its run links and its boost, its reply-waiter
links, and a clear run core. -/
theorem propagate (s : SystemState) (x : SeLe4n.ThreadId) (ec : Concurrency.CoreId) (fuel : Nat)
    (hInv : s.objects.invExt) :
    quiescentThreadsKept s (PriorityInheritance.propagatePipChainCrossCore s x ec fuel).1 := by
  intro y t ht q
  have hS := PriorityInheritance.propagatePipChainCrossCore_getTcb?_isSome fuel s x ec hInv y
    (by rw [ht]; rfl)
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hS
  obtain ⟨t0, p, h0, hE⟩ := PriorityInheritance.propagatePipChainCrossCore_tcb_backward s x ec
    fuel hInv y t' ((SystemState.getTcb?_eq_some_iff _ _ _).mp ht')
  rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr h0] at ht; cases ht
  obtain ⟨t2, h2, z⟩ := propagatePipChainCrossCore_runCoreCode_zero ec fuel s x hInv y t
    ((SystemState.getTcb?_eq_some_iff _ _ _).mpr h0) (threadLinksQuiescent_codes q).2.2.2.2.2.2.2.2.2.1
  rw [ht'] at h2; cases h2
  have hV := congrFun (propagatePipChainCrossCore_replyViews_eq s x ec fuel hInv)
    y.toObjId
  unfold SystemState.replyViews SystemState.getObject? at hV
  rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp ht', h0] at hV
  simp only [objReplyView, Option.some.injEq] at hV
  obtain ⟨q', e⟩ := threadLinksQuiescent_of_offRunLinks hE z hV q
  exact ⟨t', ht', e, q'⟩

end quiescentThreadsKept

/-- A thread whose state word is at least `4` is blocked on a reply. -/
theorem TCB.ipcState_of_four_le {u : TCB} (h : 4 ≤ u.ipcStateCode) :
    ∃ e rt, u.ipcState = .blockedOnReply e rt := by
  show ∃ e rt, ThreadIpcState.ofCodes u.ipcObjectCode u.ipcStateCode = _
  obtain ⟨k, hk⟩ : ∃ k, u.ipcStateCode = k + 4 := ⟨u.ipcStateCode - 4, by omega⟩
  rw [hk]
  exact ⟨_, _, rfl⟩

/-- **The reply step keeps every quiescent thread**: the cancel writes the
caller, which is reply-blocked, and threads it names; the replenishment
migration writes contexts; the holder's deschedule and the boost revert keep
every quiescent thread whatever they write. -/
theorem quiescentThreadsKept.replyStep (s : SystemState) (x : SeLe4n.ObjId) (r : Reply)
    (c : SeLe4n.ThreadId) (t : TCB) (hR : ipcReachable s) (hBind : schedContextBindingConsistent s)
    (hT : s.getTcb? c = some t) (hAdm : replyCallerFinalisable s x r c t = true) :
    quiescentThreadsKept s
      (finaliseReplyRevert (cancelIpcBlockingReclaimed c t s) t.blockingServer?) := by
  have h4 : 4 ≤ t.ipcStateCode := by
    unfold replyCallerFinalisable at hAdm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAdm
    exact hAdm.1.1.1.1.2
  obtain ⟨e, rt, hIpc⟩ := TCB.ipcState_of_four_le h4
  have hInv := hR.objects_invExt
  have i1 := Lifecycle.Suspend.cancelIpcBlocking_preserves_objects_invExt s c t hInv
  have k1 : quiescentThreadsKept s (Lifecycle.Suspend.cancelIpcBlocking s c t) :=
    .of_named (w := c) hR hBind (quiescentKeptOff.cancelReplyArm s c t hInv hT hIpc)
      (fun u hu => by
        rw [hT] at hu; cases hu
        exact threadLinksQuiescent_false_of_ipcStateCode (by omega))
  have k2 : quiescentThreadsKept (Lifecycle.Suspend.cancelIpcBlocking s c t)
      (cancelIpcBlockingMigrated c t s) :=
    .of_off (quiescentKeptOff.of_getTcb (cancelIpcBlockingMigrated_getTcb? c t s))
  have k3 : quiescentThreadsKept (cancelIpcBlockingMigrated c t s)
      (cancelIpcBlockingReclaimed c t s) := by
    unfold cancelIpcBlockingReclaimed descheduleUnboundHolder
    split
    · exact .refl _
    · exact .descheduleAtPlacement _ _
  refine (k1.trans (k2.trans k3)).trans ?_
  unfold finaliseReplyRevert
  split
  · exact .propagate _ _ _ _ (cancelIpcBlockingReclaimed_objects_invExt c t s i1)
  · exact .refl _

-- ============================================================================
-- §10  No step takes a new hold
-- ============================================================================

namespace threadHoldsShrink

/-- **The endpoint cancel takes no new hold**: it writes objects alone. -/
theorem endpointCancelStep (s : SystemState) (e : SeLe4n.ObjId) (q : Bool) (t : SeLe4n.ThreadId)
    (ep : Endpoint) (tcb : TCB) : threadHoldsShrink s (storeEndpointBlockedCancelled s e q t ep tcb) := by
  have k : (storeEndpointBlockedCancelled s e q t ep tcb).scheduler = s.scheduler ∧
      (storeEndpointBlockedCancelled s e q t ep tcb).machine = s.machine := by
    unfold storeEndpointBlockedCancelled storeQueueRemove
    dsimp only
    refine ⟨?_, ?_⟩ <;>
    · simp only [SystemState.updateTcb_scheduler, SystemState.updateTcb_machine,
        SystemState.modifyObject]
      split <;> split <;> simp only [SystemState.updateTcb_scheduler, SystemState.updateTcb_machine]
  exact of_objects_only k.1 k.2

/-- **An IPC cancel takes no new hold**: it moves only the reschedule flag beside
the objects. -/
theorem cancelIpcBlocking (s : SystemState) (t : SeLe4n.ThreadId) (tcb : TCB) :
    threadHoldsShrink s (Lifecycle.Suspend.cancelIpcBlocking s t tcb) :=
  .of_eq (fun c => by rw [Lifecycle.Suspend.cancelIpcBlocking_scheduler_eq]; rfl)
    (Lifecycle.Suspend.cancelIpcBlocking_machine_eq s t tcb)

/-- **The orphan step takes no new hold**: it writes objects alone. -/
theorem orphanStep (s : SystemState) (w x : SeLe4n.ThreadId) :
    threadHoldsShrink s (orphanReplyWaiter s w x) :=
  of_objects_only (by unfold orphanReplyWaiter; simp)
    (by unfold orphanReplyWaiter; rw [SystemState.unlinkReplyWaiter_machine]; rfl)

/-- **The reply step takes no new hold**: the cancel moves the reschedule flag,
the migration the release queues, the holder's deschedule only clears, and the
revert moves no core's current thread. -/
theorem replyStep (s : SystemState) (c : SeLe4n.ThreadId) (t : TCB) :
    threadHoldsShrink s (finaliseReplyRevert (cancelIpcBlockingReclaimed c t s) t.blockingServer?) := by
  have k2 : threadHoldsShrink (Lifecycle.Suspend.cancelIpcBlocking s c t)
      (cancelIpcBlockingMigrated c t s) := by
    refine .of_eq (fun c' => cancelIpcBlockingMigrated_currentOnCore c t s c') ?_
    rcases cancelIpcBlockingMigrated_cases c t s with h | ⟨_, _, _, _, h⟩
    · rw [h]
    · rw [h, SchedContextOps.settleReturnedContext_machine]
  have k3 : threadHoldsShrink (cancelIpcBlockingMigrated c t s) (cancelIpcBlockingReclaimed c t s) := by
    unfold cancelIpcBlockingReclaimed descheduleUnboundHolder
    split
    · exact .refl _
    · exact .descheduleAtPlacement _ _
  refine ((cancelIpcBlocking s c t).trans (k2.trans k3)).trans ?_
  unfold finaliseReplyRevert
  split
  · refine .of_eq (fun c' => PriorityInheritance.propagatePipChainCrossCore_currentOnCore _ _ _ _ c') ?_
    rename_i srv _
    have h := (propagatePipChainCrossCore_onlyObjectsSchedulerDiffer
      (cancelIpcBlockingReclaimed c t s).objects.size (cancelIpcBlockingReclaimed c t s) srv
      Concurrency.bootCoreId).eq
    rw [h]
  · exact .refl _

end threadHoldsShrink

-- ============================================================================
-- §11  The thread finalisation keeps every finalised thread finalised
-- ============================================================================

/-- **The finalisation's carried state**: the invariant each step reads
(`finaliseStepInvariant`), the run-queue stage from the start, and the two
halves of the frame from the start. -/
def finaliseKeptCarrier (st s : SystemState) : Prop :=
  (finaliseStepInvariant s ∧ SystemState.RunQueueEntryStage st s ∧ quiescentThreadsKept st s ∧
    threadHoldsShrink st s) ∧ s.objects.invExt ∧ schedContextLinkInvariant s

/-- The reachable state, read off the carried parts. -/
theorem finaliseKeptCarrier.reachable {st s : SystemState} (hInv : st.objects.invExt)
    (hRQ : st.runQueueRefined) (h : finaliseKeptCarrier st s) : ipcReachable s :=
  ⟨h.1.1.1, h.2.1, h.2.2.budgets, h.1.1.2.2.1, h.1.1.2.2.2.2.1, (h.1.2.1.1.links hInv hRQ).2,
    h.1.1.2.2.2.1⟩

/-- **A thread's finalisation keeps every quiescent thread quiescent, under its
own id, and takes no new hold on a core**: derived per step from the ten step
predicates (`finaliseThread_closed`), each step reading the reachable state its
predecessors carried. -/
theorem finaliseThread_keepsFinalised (x : SeLe4n.ObjId) (st : SystemState) (h : ipcReachable st)
    (hW : lentContextHeadsLenderFrame st) (hL : schedContextLinkInvariant st) :
    quiescentThreadsKept st (finaliseThread x st) ∧ threadHoldsShrink st (finaliseThread x st) := by
  have hInv := h.objects_invExt
  have hRQ := h.runQueueRefined
  have k := finaliseThread_closed (finaliseKeptCarrier st)
    (fun n s nt t h hN hB hCode hIn =>
      ⟨⟨(h.1.1.unbind hN hCode hIn).1,
        finaliseUnbindStep_runQueueEntryStage st n s nt t h.1.2.1 hN hB hCode hIn,
        h.1.2.2.1.trans (quiescentThreadsKept.unbindStep s n t h.2.1 hCode),
        h.1.2.2.2.trans (threadHoldsShrink.unbindStep s n t)⟩,
       (FinaliseFrame.storeUnbindNotification s t n h.2.1).invExt,
       (SchedLinkFrame.storeUnbindNotification s t n h.2.1).preserves h.2.2⟩)
    (fun s s' t tcb sc x h hT hS hSc hB hOk =>
      ⟨⟨(h.1.1.release hT hS hSc hB hOk).1,
        finaliseScReleaseStep_runQueueEntryStage st s s' t tcb sc x h.1.2.1 hT hS hSc hB hOk,
        h.1.2.2.1.trans (quiescentThreadsKept.scReleaseStep s s' t tcb x h.2.1 hT hS hOk),
        h.1.2.2.2.trans (threadHoldsShrink.scReleaseStep s s' t _ hOk)⟩,
       (FinaliseFrame.cancelBoundDonationOnCore h.2.1 hOk).invExt,
       finaliseScRelease_preserves_schedContextLinkInvariant h.2.1 h.2.2 hT hS hSc hB hOk⟩)
    (fun s n t tcb nt h hT hI hN hC =>
      ⟨⟨(h.1.1.cancel hT hI hN hC).1,
        finaliseNotificationCancelStep_runQueueEntryStage st s n t tcb nt h.1.2.1 hT hI hN hC,
        h.1.2.2.1.trans (quiescentThreadsKept.notificationCancelStep s n t tcb
          (h.reachable hInv hRQ) h.2.2.binding hT hI),
        h.1.2.2.2.trans (threadHoldsShrink.cancelIpcBlocking s t tcb)⟩,
       (FinaliseFrame.notificationCancel s t tcb n h.2.1 hI).invExt,
       (SchedLinkFrame.notificationCancel s t tcb n h.2.1 hI).preserves h.2.2⟩)
    (fun s e q t ep tcb h hT hE hC =>
      ⟨⟨(h.1.1.endpointBlockedCancel hT hE hC).1,
        finaliseEndpointCancelStep_runQueueEntryStage st s e q t ep tcb h.1.2.1 hT hE hC,
        h.1.2.2.1.trans (quiescentThreadsKept.endpointCancelStep s e q t ep tcb
          (h.reachable hInv hRQ) h.2.2.binding hT hC),
        h.1.2.2.2.trans (threadHoldsShrink.endpointCancelStep s e q t ep tcb)⟩,
       (FinaliseFrame.storeEndpointBlockedCancelled s e q t ep tcb h.2.1).invExt,
       (SchedLinkFrame.storeEndpointBlockedCancelled s e q t ep tcb h.2.1).preserves h.2.2⟩)
    (fun s t tcb h hT hS hO hI hId =>
      ⟨⟨(h.1.1.suspend hT hS hO hI hId).1,
        finaliseSuspendStep_runQueueEntryStage st s t tcb h.1.2.1 hT hS hO hI hId,
        h.1.2.2.1.trans (quiescentThreadsKept.suspendStep s t tcb h.2.1 hT hI),
        h.1.2.2.2.trans (threadHoldsShrink.suspendStep s t)⟩,
       (FinaliseFrame.suspend s t h.2.1).invExt, (SchedLinkFrame.suspend s t h.2.1).preserves h.2.2⟩)
    (fun s t h =>
      ⟨⟨(h.1.1.releaseCores t).1, finaliseReleaseStep_runQueueEntryStage st s t h.1.2.1,
        h.1.2.2.1.trans (quiescentThreadsKept.releaseCores s t),
        h.1.2.2.2.trans (threadHoldsShrink.releaseCores s t)⟩,
       (FinaliseFrame.releaseCores s t h.2.1).invExt, (SchedLinkFrame.releaseCores s t).preserves h.2.2⟩)
    (fun s x r c t h hX hC hT hF =>
      ⟨⟨(h.1.1.reply hX hC hT hF).1,
        finaliseReplyStep_runQueueEntryStage st s x r c t h.1.2.1 hX hC hT hF,
        h.1.2.2.1.trans (quiescentThreadsKept.replyStep s x r c t (h.reachable hInv hRQ)
          h.2.2.binding hT hF),
        h.1.2.2.2.trans (threadHoldsShrink.replyStep s c t)⟩,
       (FinaliseFrameAny.replyStep s s x r c t (.refl h.2.1) hX hC hT hF).invExt,
       finaliseReplyCancel_preserves_schedContextLinkInvariant h.2.1 h.2.2
         (replyCallerFinalisable_parts hF).2.2.2.2.1.choose_spec.choose_spec⟩)
    ⟨fun s t h =>
      ⟨⟨(h.1.1.yieldStep (cancelYieldTo_preserves_ipcInvariantFull s t h.2.1 h.1.1.1)
          (ReachFieldFrame.cancelYieldTo s t h.2.1) (FinaliseFrame.cancelYieldTo s t h.2.1)).1,
        h.1.2.1.trans (SystemState.cancelYieldTo_runQueueStage s t).entry,
        h.1.2.2.1.trans (quiescentThreadsKept.cancelYieldTo s t h.2.1),
        h.1.2.2.2.trans (threadHoldsShrink.cancelYieldTo s t)⟩,
       SystemState.cancelYieldTo_preserves_objects_invExt _ _ h.2.1,
       (SchedLinkFrame.of_objectsAgreeOffYield (SystemState.cancelYieldTo_objectsAgreeOffYield s t h.2.1)
         (SystemState.cancelYieldTo_scheduler s t)).preserves h.2.2⟩,
     fun s c h =>
      ⟨⟨(h.1.1.yieldStep (completeYieldFrom_preserves_ipcInvariantFull s c h.2.1 h.1.1.1)
          (ReachFieldFrame.completeYieldFrom s c h.2.1) (FinaliseFrame.completeYieldFrom s c h.2.1)).1,
        h.1.2.1.trans (SystemState.completeYieldFrom_runQueueStage s c).entry,
        h.1.2.2.1.trans (quiescentThreadsKept.completeYieldFrom s c h.2.1),
        h.1.2.2.2.trans (threadHoldsShrink.completeYieldFrom s c)⟩,
       SystemState.completeYieldFrom_preserves_objects_invExt _ _ h.2.1,
       (SchedLinkFrame.of_objectsAgreeOffYield
         (SystemState.completeYieldFrom_objectsAgreeOffYield s c h.2.1)
         (SystemState.completeYieldFrom_scheduler s c)).preserves h.2.2⟩⟩
    (fun s w x t h hT _ hS =>
      ⟨⟨(h.1.1.orphan hT hS).1, h.1.2.1.trans (orphanReplyWaiter_runQueueStage hT hS).entry,
        h.1.2.2.1.trans (quiescentThreadsKept.orphanStep s w x t (h.reachable hInv hRQ)
          h.2.2.binding hT hS),
        h.1.2.2.2.trans (threadHoldsShrink.orphanStep s w x)⟩,
       (FinaliseFrame.orphanReplyWaiter s w x h.2.1).invExt,
       (SchedLinkFrame.orphanReplyWaiter s w x).preserves h.2.2⟩)
    (fun s x r c t h hX hC hT hA =>
      ⟨⟨(h.1.1.cut t).1, h.1.2.1.trans (cutCancelledCallerHead_runQueueStage s t).entry,
        h.1.2.2.1.trans (quiescentThreadsKept.cutStep s t h.2.1),
        h.1.2.2.2.trans (threadHoldsShrink.cutStep s t)⟩,
       (FinaliseFrameAny.cutStep s s x r c t (.refl h.2.1) hX hC hT hA).invExt,
       cutCancelledCallerHead_preserves_schedContextLinkInvariant s t h.2.1 h.2.2⟩)
    x st ⟨⟨.of_ipcReachable h hW, ⟨SystemState.RunQueueLinkStage.refl st, fun _ _ _ d => d⟩,
      .refl st, .refl st⟩, hInv, hL⟩
  exact ⟨k.1.2.2.1, k.1.2.2.2⟩

end SeLe4n.Kernel
