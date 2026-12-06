/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.Invariant.SchedLinkFrame
import SeLe4n.Kernel.IPC.Invariant.FinaliseRetirable
import SeLe4n.Kernel.IPC.Invariant.CancelAllReachability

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

end SeLe4n.Kernel
