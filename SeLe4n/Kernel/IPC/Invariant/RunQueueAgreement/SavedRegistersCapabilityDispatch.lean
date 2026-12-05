/-
Copyright (c) 2026 seLe4n contributors. All rights reserved.
Released under GPL-3.0-or-later license as described in the file LICENSE.
-/
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.SavedRegistersFinalise
import SeLe4n.Kernel.SchedContext.Invariant.NotificationLinkStages

/-!
# The saved-register census over the capability-only dispatch

WS-ZA ZA6.25.  The capability-only dispatch's TCB and scheduling-context arms,
and then the whole dispatch (`dispatchCapabilityOnly_savedRegsKeptOffCore`).

Each arm is read as the threads it writes (`savedRegsWrittenFree`, at the
entry's start), so the census follows from the step's own cross-core frames:

* **The scheduling point.**  The executing core's reschedule
  (`handleRescheduleOnCoreState`) saves the core's outgoing thread alone
  (`handleRescheduleOnCoreState_savedRegsKeptExcept`).  Nothing before it in an
  arm makes a thread current on the executing core (each prior step keeps or
  clears that core's slot), so the outgoing thread is the caller, which no
  other core holds (`offCoreFree_of_current`).
* **The suspend's restore.**  The suspend's teardown moves its victim's saved
  PC to its restart PC only when the victim was blocked in IPC at the entry's
  start, so current nowhere and resident nowhere (`offCoreFree_of_blocked`).
* **The resume.**  Its fault retire writes the restart frame only into a thread
  no core holds (`retirePendingFaultForResume_savedRegsKeptOffCore`); the rest
  of the resume writes no saved register but the scheduling point's.
* **`setConsumed`.**  The Consumed invocation writes the caller's first message
  register, and the caller is the executing core's current thread.
* **`completeYieldFrom`.**  No TCB or scheduling-context arm completes a yield
  outside a finalisation: the suspend cancels its victim's link
  (`cancelYieldTo`), which writes no register.  The completions a finalisation
  runs write a yield-linked thread, which no core holds
  (`yieldLinkedNotResident`); they reach this dispatch through the final delete
  and revoke and the space change's zombie passes, ZA6.24's
  `finaliseCensusChain`.
* **The space change.**  The zombie passes are that chain; the slot copies
  write no saved register, and their retires remove only threads no core holds.

Every other arm writes no saved register.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-! ### A core's own slot -/

/-- A core other than `e` (`numCores` is four), off which a frame or a census
reads core `e` as another core's. -/
def otherCore (e : CoreId) : CoreId :=
  if e.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩

theorem ne_otherCore (e : CoreId) : e ≠ otherCore e := by
  unfold otherCore
  split
  · rename_i h; intro he; rw [he] at h; cases h
  · rename_i h; intro he; rw [he] at h; exact h rfl

/-- **Core `c`'s current slot is kept or cleared** from `pre` to `post`. -/
def currentKeptOnCore (c : CoreId) (pre post : SystemState) : Prop :=
  ∀ t, post.scheduler.currentOnCore c = some t → pre.scheduler.currentOnCore c = some t

namespace currentKeptOnCore

variable {c : CoreId}

theorem refl (st : SystemState) : currentKeptOnCore c st st := fun _ h => h

theorem trans {a b d : SystemState} (h₁ : currentKeptOnCore c a b) (h₂ : currentKeptOnCore c b d) :
    currentKeptOnCore c a d := fun t h => h₁ t (h₂ t h)

theorem of_eq {pre post : SystemState}
    (h : post.scheduler.currentOnCore c = pre.scheduler.currentOnCore c) :
    currentKeptOnCore c pre post := fun _ ht => h ▸ ht

/-- **A frame off every core keeps every core's slot**: there is a second core
(`numCores` is four), off which the frame reads core `c`. -/
theorem of_offCore {pre post : SystemState} (h : ∀ e, currentKeptOffCore e pre post) :
    currentKeptOnCore c pre post := fun t ht =>
  h (otherCore c) c (ne_otherCore c) t ht

/-- A step every core's coverage holds of. -/
theorem of_stepCovers {pre post : SystemState} (h : ∀ e, stepCovers e pre post) :
    currentKeptOnCore c pre post :=
  of_offCore fun e => (h e).currentKept

end currentKeptOnCore

/-! ### The scheduling point -/

namespace savedRegsKeptExcept

variable {W : SeLe4n.ThreadId → Prop}

/-- A write of run-queue links and the scheduler alone. -/
theorem of_runLinks_eq {pre post : SystemState}
    (h : ∀ x, (post.getTcb? x).map TCB.withoutRunLinks = (pre.getTcb? x).map TCB.withoutRunLinks) :
    savedRegsKeptExcept W pre post := fun t _ =>
  TCB.map_proj_eq_of_map_withoutRunLinks_eq TCB.registerContext (h t)

end savedRegsKeptExcept

/-- **The preemption saves core `c`'s current thread alone**: the outgoing
thread's context save, then its re-enqueue, which writes run-queue links. -/
theorem preemptCurrentOnCore_savedRegsKeptExcept (st : SystemState) (c : CoreId)
    (incoming : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    savedRegsKeptExcept (fun t => st.scheduler.currentOnCore c = some t) st
      (preemptCurrentOnCore st c incoming) := fun t ht =>
  TCB.map_proj_eq_of_map_withoutRunLinks_eq TCB.registerContext
    (preemptCurrentOnCore_getTcb?_ne_current st c incoming t hInv ht)

/-- **A preemption on a matching core writes no saved register**: the bank it
saves into the outgoing thread is the thread's saved context already. -/
theorem preemptCurrentOnCore_savedRegs_of_match (st : SystemState) (c : CoreId)
    (incoming : SeLe4n.ThreadId) (hInv : st.objects.invExt)
    (hM : contextMatchesCurrentOnCore st c) (t : SeLe4n.ThreadId) :
    (preemptCurrentOnCore st c incoming).savedRegs t = st.savedRegs t := by
  by_cases hC : st.scheduler.currentOnCore c = some t
  · cases hT : st.getTcb? t with
    | none =>
      by_cases hI : (t == incoming) = true
      · have hId : preemptCurrentOnCore st c incoming = st := by
          unfold preemptCurrentOnCore; rw [hC]; simp only [hI, if_true]
        rw [hId]
      · rw [preemptCurrentOnCore_noop_of_prev_no_tcb st c incoming t hC hI hT]
    | some tcb =>
      obtain ⟨tcb', hT', hR⟩ := preemptCurrentOnCore_getTcb?_regContext st c incoming t tcb hInv hT
      have hBank : st.machine.regsOnCore c = tcb.registerContext := by
        unfold contextMatchesCurrentOnCore at hM
        rw [hC] at hM; simp only [hT] at hM
        exact (SeLe4n.RegisterFile.beq_iff_eq' _ _).mp hM
      unfold SystemState.savedRegs
      rw [hT', hT]
      simp only [Option.map_some, Option.some.injEq]
      rcases hR with hR | ⟨-, hR⟩
      · exact hR
      · exact hR.trans hBank
  · exact preemptCurrentOnCore_savedRegsKeptExcept st c incoming hInv t hC

/-- The decision with nothing dispatched: an out-of-domain incumbent's
preemption, or nothing, then the flag cleared. -/
theorem rescheduleNoCandidateOnCore_savedRegsKeptExcept (st : SystemState) (c : CoreId)
    (hInv : st.objects.invExt) :
    savedRegsKeptExcept (fun t => st.scheduler.currentOnCore c = some t) st
      (rescheduleNoCandidateOnCore st c) := by
  unfold rescheduleNoCandidateOnCore dropCurrentOnCore
  split
  · exact (preemptCurrentOnCore_savedRegsKeptExcept st c _ hInv).trans (.of_objects_eq rfl)
  · exact .of_objects_eq rfl

/-- WS-ZA ZA6.25: **the scheduling point saves the core's outgoing thread
alone**: the preemption writes core `c`'s current thread, and the dequeue and
the incoming restore write run-queue links and the core's bank. -/
theorem handleRescheduleOnCoreState_savedRegsKeptExcept (st : SystemState) (c : CoreId)
    (hInv : st.objects.invExt) :
    savedRegsKeptExcept (fun t => st.scheduler.currentOnCore c = some t) st
      (handleRescheduleOnCoreState st c) := by
  unfold handleRescheduleOnCoreState
  split
  · exact rescheduleNoCandidateOnCore_savedRegsKeptExcept st c hInv
  · dsimp only
    split
    · split
      · split
        · exact ((preemptCurrentOnCore_savedRegsKeptExcept st c _ hInv).trans (.of_runLinks (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks _ c _))).trans
            (.of_objects_eq (restoreIncomingContextOnCoreUnlessCurrent_objects _ c _))
        · exact rescheduleNoCandidateOnCore_savedRegsKeptExcept st c hInv
      · exact rescheduleNoCandidateOnCore_savedRegsKeptExcept st c hInv
    · exact .of_objects_eq rfl

/-- **The scheduling point writes only threads free at `base`**, given the
core's current thread is. -/
theorem handleRescheduleSgiOnCore_savedRegsWrittenFree {e : CoreId} {base s s' : SystemState}
    (hInv : s.objects.invExt)
    (hFree : ∀ t, s.scheduler.currentOnCore e = some t → offCoreFree e base t)
    (h : handleRescheduleSgiOnCore s e = .ok s') : savedRegsWrittenFree e base s s' := by
  rw [handleRescheduleSgiOnCore_eq_state] at h
  cases h
  exact .of_kept (handleRescheduleOnCoreState_savedRegsKeptExcept s e hInv) hFree

/-! ### A current thread free at `base`, or matched by the bank

A scheduling point saves the core's bank into its current thread.  That write
is harmless when the thread is free of every other core at the entry's start
(`offCoreFree`), and harmless again when the bank already is the thread's saved
context (`contextMatchesCurrentOnCore`): the save writes back what is there.
The restart's cancelling arm reaches its second scheduling point (the resume's)
with a current thread that its first (the suspend's) may have switched in, and
the switch's restore is exactly what makes that thread's bank match. -/

/-- **Core `e`'s current thread is free at `base`, or the bank is its saved
context.** -/
def currentFreeOrMatched (e : CoreId) (base s : SystemState) : Prop :=
  ∀ t, s.scheduler.currentOnCore e = some t →
    offCoreFree e base t ∨ contextMatchesCurrentOnCore s e

/-- The match carries across a step that keeps the core's current thread, its
saved registers and the bank. -/
theorem contextMatchesCurrentOnCore_of_savedRegs {e : CoreId} {s0 s : SystemState}
    {t : SeLe4n.ThreadId} (hC : s.scheduler.currentOnCore e = some t)
    (hC0 : s0.scheduler.currentOnCore e = some t) (hR : s.savedRegs t = s0.savedRegs t)
    (hB : s.machine.regsOnCore e = s0.machine.regsOnCore e)
    (hM : contextMatchesCurrentOnCore s0 e) : contextMatchesCurrentOnCore s e := by
  unfold contextMatchesCurrentOnCore at hM ⊢
  rw [hC]; rw [hC0] at hM
  unfold SystemState.savedRegs at hR
  cases hT : s.getTcb? t with
  | none => simp only [hT]
  | some x =>
    cases hT0 : s0.getTcb? t with
    | none => rw [hT, hT0] at hR; cases hR
    | some y =>
      rw [hT, hT0] at hR
      simp only [Option.map_some, Option.some.injEq] at hR
      simp only [hT0] at hM
      simp only [hT, hB, hR]; exact hM

/-- The property carries across a step that writes only threads free at `base`
and keeps the core's slot or clears it and keeps the bank. -/
theorem currentFreeOrMatched.of_frame {e : CoreId} {base s0 s : SystemState}
    (hK : currentKeptOnCore e s0 s) (hB : s.machine.regsOnCore e = s0.machine.regsOnCore e)
    (hW : savedRegsWrittenFree e base s0 s) (hQ : currentFreeOrMatched e base s0) :
    currentFreeOrMatched e base s := fun t ht => by
  have ht0 := hK t ht
  rcases hQ t ht0 with hF | hM
  · exact .inl hF
  · rcases hW t with hR | hF
    · exact .inr (contextMatchesCurrentOnCore_of_savedRegs ht ht0 hR hB hM)
    · exact .inl hF

/-- The decision with nothing dispatched writes no saved register on a matching
core. -/
theorem rescheduleNoCandidateOnCore_savedRegsKept_of_match (st : SystemState) (c : CoreId)
    (hInv : st.objects.invExt) (hM : contextMatchesCurrentOnCore st c) :
    savedRegsKeptExcept (fun _ => False) st (rescheduleNoCandidateOnCore st c) := by
  unfold rescheduleNoCandidateOnCore dropCurrentOnCore
  split
  · exact (show savedRegsKeptExcept (fun _ => False) st (preemptCurrentOnCore st c _) from
      fun t _ => preemptCurrentOnCore_savedRegs_of_match st c _ hInv hM t).trans
      (.of_objects_eq rfl)
  · exact .of_objects_eq rfl

/-- **The scheduling point writes no saved register on a matching core**: the
outgoing thread's save writes back its saved context. -/
theorem handleRescheduleOnCoreState_savedRegsKept_of_match (st : SystemState) (c : CoreId)
    (hInv : st.objects.invExt) (hM : contextMatchesCurrentOnCore st c) :
    savedRegsKeptExcept (fun _ => False) st (handleRescheduleOnCoreState st c) := by
  unfold handleRescheduleOnCoreState
  split
  · exact rescheduleNoCandidateOnCore_savedRegsKept_of_match st c hInv hM
  · dsimp only
    split
    · split
      · split
        · exact ((show savedRegsKeptExcept (fun _ => False) st (preemptCurrentOnCore st c _) from
            fun t _ => preemptCurrentOnCore_savedRegs_of_match st c _ hInv hM t).trans
            (.of_runLinks (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks _ c _))).trans
            (.of_objects_eq (restoreIncomingContextOnCoreUnlessCurrent_objects _ c _))
        · exact rescheduleNoCandidateOnCore_savedRegsKept_of_match st c hInv hM
      · exact rescheduleNoCandidateOnCore_savedRegsKept_of_match st c hInv hM
    · exact .of_objects_eq rfl

/-- Off the match, the current thread is free at `base`. -/
theorem currentFreeOrMatched.free_of_not_match {e : CoreId} {base s : SystemState}
    (hQ : currentFreeOrMatched e base s) (hM : ¬ contextMatchesCurrentOnCore s e) :
    ∀ t, s.scheduler.currentOnCore e = some t → offCoreFree e base t := fun t ht =>
  (hQ t ht).resolve_right hM

/-- **The scheduling point writes only threads free at `base`**, given the
core's current thread is free there or matched by the bank. -/
theorem handleRescheduleSgiOnCore_savedRegsWrittenFree_of_freeOrMatched {e : CoreId}
    {base s s' : SystemState} (hInv : s.objects.invExt) (hQ : currentFreeOrMatched e base s)
    (h : handleRescheduleSgiOnCore s e = .ok s') : savedRegsWrittenFree e base s s' := by
  by_cases hM : contextMatchesCurrentOnCore s e
  · rw [handleRescheduleSgiOnCore_eq_state] at h
    cases h
    exact .of_kept (handleRescheduleOnCoreState_savedRegsKept_of_match s e hInv hM)
      (fun _ h => h.elim)
  · exact handleRescheduleSgiOnCore_savedRegsWrittenFree hInv (hQ.free_of_not_match hM) h

/-- **A switch to a thread not already current makes the bank its saved
context**: the restore loads the incoming thread's context. -/
theorem switchToThreadOnCore_contextMatches_of_ne {st st' : SystemState} {c : CoreId}
    {tid : SeLe4n.ThreadId} (hInv : st.objects.invExt)
    (hself : st.scheduler.currentOnCore c ≠ some tid)
    (h : switchToThreadOnCore st c tid = .ok st') : contextMatchesCurrentOnCore st' c := by
  have hPre : ∃ tidTcb, st.getTcb? tid = some tidTcb := by
    cases hTcb : st.getTcb? tid with
    | none => simp [switchToThreadOnCore, hTcb] at h
    | some t => exact ⟨t, rfl⟩
  obtain ⟨tidTcb, hTcb⟩ := hPre
  obtain ⟨t', hgt, hE⟩ := switchToThreadOnCore_getTcb?_incoming st c tid st' tidTcb hTcb hInv h
  unfold contextMatchesCurrentOnCore
  rw [switchToThreadOnCore_sets_current st c tid st' h]
  simp only [hgt]
  rw [TCB.proj_eq_of_withoutRunLinks_eq TCB.registerContext hE,
    switchToThreadOnCore_machine_regsOnCore_self st c tid st' tidTcb hTcb hInv hself h]
  exact SeLe4n.RegisterFile.beq_self _

/-- **The scheduling point keeps the property**: a matching core stays matched
(`handleRescheduleSgiOnCore_preserves_contextMatchesCurrentOnCore`); off the
match, the point keeps the current thread, which is free at `base`, vacates the
core, or switches in a thread whose context it restores into the bank. -/
theorem handleRescheduleSgiOnCore_currentFreeOrMatched {e : CoreId} {base s s' : SystemState}
    (hInv : s.objects.invExt) (hQ : currentFreeOrMatched e base s)
    (h : handleRescheduleSgiOnCore s e = .ok s') : currentFreeOrMatched e base s' := by
  by_cases hM : contextMatchesCurrentOnCore s e
  · exact fun _ _ =>
      .inr (handleRescheduleSgiOnCore_preserves_contextMatchesCurrentOnCore s e s' hInv hM h)
  have hF := hQ.free_of_not_match hM
  unfold handleRescheduleSgiOnCore at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · rw [Except.ok.injEq] at h; subst h
      exact fun _ _ => .inr (dropCurrentOnCore_contextMatchesCurrentOnCore s e)
    · rw [Except.ok.injEq] at h; subst h
      exact fun t ht => .inl (hF t ht)
  · split at h
    · split at h
      · rename_i sSw hSw
        rw [Except.ok.injEq] at h; subst h
        have hC := switchToThreadOnCore_sets_current _ _ _ sSw hSw
        show currentFreeOrMatched e base sSw
        intro t ht
        rw [hC] at ht
        by_cases hself : s.scheduler.currentOnCore e = some t
        · exact .inl (hF t hself)
        · exact .inr (switchToThreadOnCore_contextMatches_of_ne hInv
            (by rw [Option.some.inj ht]; exact hself) hSw)
      · split at h
        · rw [Except.ok.injEq] at h; subst h
          exact fun _ _ => .inr (dropCurrentOnCore_contextMatchesCurrentOnCore s e)
        · rw [Except.ok.injEq] at h; subst h
          exact fun t ht => .inl (hF t ht)
    · rw [Except.ok.injEq] at h; subst h
      exact fun t ht => .inl (hF t ht)

/-! ### One slot written -/

namespace savedRegsKeptExcept

variable {W : SeLe4n.ThreadId → Prop}

/-- **One slot written**: every other slot kept, and the written one holds no
TCB on either side or a TCB on both with the same saved registers. -/
theorem of_oneSlot {pre post : SystemState} (k : SeLe4n.ObjId)
    (hO : ∀ k', k' ≠ k → post.objects[k']? = pre.objects[k']?)
    (hk : ((∀ x : TCB, pre.objects[k]? ≠ some (.tcb x)) ∧ ∀ x : TCB, post.objects[k]? ≠ some (.tcb x)) ∨
      ∃ x y : TCB, pre.objects[k]? = some (.tcb x) ∧ post.objects[k]? = some (.tcb y) ∧
        y.registerContext = x.registerContext) :
    savedRegsKeptExcept W pre post :=
  of_slotsTcb fun k' => by
    by_cases h : k' = k
    · subst h; exact .inr hk
    · exact .inl (hO k' h)

/-- A thread stored over itself with its saved registers. -/
theorem storeObject_tcb {pre post : SystemState} {k : SeLe4n.ObjId} {x y : TCB}
    (hInv : pre.objects.invExt) (hPre : pre.objects[k]? = some (.tcb x))
    (hS : storeObject k (.tcb y) pre = .ok ((), post)) (hr : y.registerContext = x.registerContext) :
    savedRegsKeptExcept W pre post :=
  of_oneSlot k (fun k' h => storeObject_objects_ne pre post k k' _ h hInv hS)
    (.inr ⟨x, y, hPre, storeObject_objects_eq' pre k _ _ hInv hS, hr⟩)

/-- An object that is no thread stored over one that is none. -/
theorem storeObject_notTcb {pre post : SystemState} {k : SeLe4n.ObjId} {obj : KernelObject}
    (hInv : pre.objects.invExt) (hPre : ∀ x : TCB, pre.objects[k]? ≠ some (.tcb x))
    (hS : storeObject k obj pre = .ok ((), post)) (hObj : ∀ x : TCB, obj ≠ .tcb x) :
    savedRegsKeptExcept W pre post :=
  of_oneSlot k (fun k' h => storeObject_objects_ne pre post k k' _ h hInv hS)
    (.inl ⟨hPre, fun x hx => hObj x (by
      rw [storeObject_objects_eq' pre k _ _ hInv hS] at hx; exact Option.some.inj hx)⟩)

/-- A thread rewritten in place with its saved registers. -/
theorem rewriteObject_tcb {st : SystemState} {k : SeLe4n.ObjId} {x y : TCB}
    (h : st.rewriteAdmissible k (.tcb y)) (hInv : st.objects.invExt)
    (hPre : st.objects[k]? = some (.tcb x)) (hr : y.registerContext = x.registerContext) :
    savedRegsKeptExcept W st (st.rewriteObject k (.tcb y) h) :=
  of_oneSlot k (fun k' hk => SystemState.rewriteObject_objects_ne st k k' _ h (Ne.symm hk) hInv)
    (.inr ⟨x, y, hPre, SystemState.rewriteObject_objects_self st k _ h hInv, hr⟩)

/-- An object that is no thread rewritten in place over one that is none. -/
theorem rewriteObject_notTcb {st : SystemState} {k : SeLe4n.ObjId} {obj : KernelObject}
    (h : st.rewriteAdmissible k obj) (hInv : st.objects.invExt)
    (hPre : ∀ x : TCB, st.objects[k]? ≠ some (.tcb x)) (hObj : ∀ x : TCB, obj ≠ .tcb x) :
    savedRegsKeptExcept W st (st.rewriteObject k obj h) :=
  of_oneSlot k (fun k' hk => SystemState.rewriteObject_objects_ne st k k' _ h (Ne.symm hk) hInv)
    (.inl ⟨hPre, fun x hx => hObj x (by
      rw [SystemState.rewriteObject_objects_self st k _ h hInv] at hx; exact Option.some.inj hx)⟩)

end savedRegsKeptExcept

/-! ### The arms that write no saved register -/

/-- The notification bind writes a notification and the bound thread's binding
code. -/
theorem bindNotification_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop} {st st' : SystemState}
    {nid : SeLe4n.ObjId} {tcbId : SeLe4n.ThreadId} (hInv : st.objects.invExt)
    (h : bindNotification nid tcbId st = .ok ((), st')) : savedRegsKeptExcept W st st' := by
  unfold bindNotification at h
  split at h
  · rename_i ntfn hN
    split at h
    · cases h
    · rename_i tcb hT
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i st1 hS1
          split at h
          · cases h
          · rename_i st2 hS2
            cases h
            have hNraw := (SystemState.getNotification?_eq_some_iff st nid ntfn).mp hN
            have hTraw := lookupTcb_some_objects st tcbId tcb hT
            have hI1 := storeObject_preserves_objects_invExt st st1 _ _ hInv hS1
            have hNe : tcbId.toObjId ≠ nid := fun e => by rw [e, hNraw] at hTraw; cases hTraw
            have k1 : savedRegsKeptExcept W st st1 :=
              .storeObject_notTcb hInv (fun x hx => by rw [hNraw] at hx; cases hx) hS1
                (fun x hx => by cases hx)
            have hT1 : st1.objects[tcbId.toObjId]? = some (.tcb tcb) := by
              rw [storeObject_objects_ne st st1 nid _ _ hNe hInv hS1]; exact hTraw
            exact k1.trans (.storeObject_tcb hI1 hT1 hS2 rfl)
  · split at h <;> cases h

namespace savedRegsKeptExcept

variable {W : SeLe4n.ThreadId → Prop}

/-- A write of contexts' release-queue fields alone. -/
theorem of_releaseLinks {pre post : SystemState} (h : post.objectsAgreeOffReleaseLinks pre) :
    savedRegsKeptExcept W pre post := fun t _ => by
  unfold SystemState.savedRegs
  cases hP : pre.getTcb? t with
  | some x =>
    rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr (h.get_of_not_sc (fun _ e => KernelObject.noConfusion e)
      ((SystemState.getTcb?_eq_some_iff _ _ _).mp hP))]
  | none =>
    cases hQ : post.getTcb? t with
    | none => rfl
    | some y =>
      rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr (h.symm.get_of_not_sc
        (fun _ e => KernelObject.noConfusion e) ((SystemState.getTcb?_eq_some_iff _ _ _).mp hQ))] at hP
      cases hP

/-- The boost's re-walk from a waiter: nothing, or one propagation. -/
theorem of_repropagateFromWaiter (st : SystemState) (tid : SeLe4n.ThreadId) (ec : CoreId)
    (fuel : Nat) (hInv : st.objects.invExt) :
    savedRegsKeptExcept W st (PriorityInheritance.repropagateFromWaiter st tid ec fuel) := by
  rcases PriorityInheritance.repropagateFromWaiter_cases st tid ec fuel with h | ⟨srv, -, h⟩
  · rw [h]; exact refl st
  · rw [h]; exact of_propagatePipChainCrossCore st srv ec fuel hInv

end savedRegsKeptExcept

/-- The notification unbind writes the thread's binding code and a
notification. -/
theorem unbindNotification_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop} {st st' : SystemState}
    {tcbId : SeLe4n.ThreadId} (hInv : st.objects.invExt)
    (h : unbindNotification tcbId st = .ok ((), st')) : savedRegsKeptExcept W st st' := by
  unfold unbindNotification at h
  split at h
  · cases h
  · rename_i tcb hT
    have hTraw := lookupTcb_some_objects st tcbId tcb hT
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i st1 hS1
        have k1 : savedRegsKeptExcept W st st1 := .storeObject_tcb hInv hTraw hS1 rfl
        have hI1 := storeObject_preserves_objects_invExt st st1 _ _ hInv hS1
        split at h
        · rename_i ntfn hN
          split at h
          · cases h
          · rename_i st2 hS2
            cases h
            exact k1.trans (.storeObject_notTcb hI1 (fun x hx => by
              rw [(SystemState.getNotification?_eq_some_iff st1 _ ntfn).mp hN] at hx; cases hx) hS2
              (fun x hx => by cases hx))
        · cases h; exact k1

/-- The affinity change rewrites the moved thread's affinity and run-queue
links, and no other thread's TCB but its links. -/
theorem setThreadCpuAffinityWithMigration_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop}
    {st st' : SystemState} {tid : SeLe4n.ThreadId} {affinity : Option CoreId} {ec : CoreId}
    {sgi? : Option (CoreId × Concurrency.SgiKind)} (hInv : st.objects.invExt)
    (h : setThreadCpuAffinityWithMigration st tid affinity ec = .ok (st', sgi?)) :
    savedRegsKeptExcept W st st' := fun u _ => by
  obtain ⟨tcb, hT, -, -, -, hNe, hTv, -, -, -⟩ := setThreadCpuAffinityWithMigration_placement hInv h
  unfold SystemState.savedRegs
  by_cases hu : u = tid
  · subst hu
    rw [TCB.map_proj_eq_of_map_withoutRunLinks_eq TCB.registerContext
      (b := some { tcb with cpuAffinity := affinity }) hTv, hT]
    rfl
  · exact TCB.map_proj_eq_of_map_withoutRunLinks_eq _ (hNe u hu)

/-- **The configure writes no saved register**: the replenishment purge and the
release placement write release fields, the store a context over a context,
the candidacy hook writes the scheduler alone, and the bound thread's resume
tail writes its run-queue links. -/
theorem schedContextConfigure_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop}
    {st st' : SystemState} {vScId : SeLe4n.ValidObjId} {budget period : Nat} {extraRefills badge flags : UInt64}
    (hInv : st.objects.invExt)
    (h : SchedContextOps.schedContextConfigure vScId budget period extraRefills badge flags st =
      .ok ((), st')) : savedRegsKeptExcept W st st' := by
  unfold SchedContextOps.schedContextConfigure at h
  split at h
  · cases h
  · split at h
    · rename_i sc hSc
      dsimp only at h
      split at h
      · have hO := (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc
        simp only [SeLe4n.SchedContextId.toObjId_ofObjId] at hO
        have hA := SchedContextOps.purgeReplenishment_agree st ⟨vScId.val.toNat⟩
        have k1 : savedRegsKeptExcept W st
            (SchedContextOps.purgeReplenishment st ⟨vScId.val.toNat⟩) := .of_releaseLinks hA
        have hI1 := SchedContextOps.purgeReplenishment_objects_invExt st ⟨vScId.val.toNat⟩ hInv
        split at h
        · cases h
        · rename_i st0 hS
          have k2 : savedRegsKeptExcept W st st0 := k1.trans (.storeObject_notTcb hI1
            (fun x hx => by
              have := hA.symm.get_of_not_sc (fun _ e => KernelObject.noConfusion e) hx
              rw [hO] at this; cases this) hS (fun x hx => by cases hx))
          have hI2 := storeObject_preserves_objects_invExt _ st0 _ _ hI1 hS
          split at h
          · cases h; exact k2
          · rename_i boundTid _
            have k3 := k2.trans (.of_releaseLinks (SystemState.releasePlace_agree st0
              (determineTargetCore st boundTid) ⟨vScId.val.toNat⟩))
            have hI3 := SystemState.releasePlace_objects_invExt st0 (determineTargetCore st boundTid)
              ⟨vScId.val.toNat⟩ hI2
            split at h
            · rename_i boundTcb hBound _
              cases h
              exact (k3.trans (.of_objects_eq (markCandidacyGainFor_objects _ _ _))).trans
                (.of_runLinks (SchedContextOps.configureResumeBound_objectsAgreeOffRunLinks _ _ _))
            · cases h; exact k3
      · cases h
    · cases h

/-- **The configure through a control writes no saved register**: the move of
its bound thread to the control's core, then the configure. -/
theorem schedControlConfigure_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop}
    {st st' : SystemState} {core : CoreId} {vScId : SeLe4n.ValidObjId}
    {budget period : Nat} {extraRefills badge flags : UInt64} (hInv : st.objects.invExt)
    (h : SchedContextOps.schedControlConfigure core vScId budget period extraRefills badge flags st =
      .ok ((), st')) : savedRegsKeptExcept W st st' := by
  rcases SchedContextOps.schedControlConfigure_ok_cases h with h | ⟨_, _, _, _, -, -, -, hM, h⟩
  · exact schedContextConfigure_savedRegsKeptExcept hInv h
  · exact (setThreadCpuAffinityWithMigration_savedRegsKeptExcept hInv hM).trans
      (schedContextConfigure_savedRegsKeptExcept
        (setThreadCpuAffinityWithMigration_preserves_objects_invExt _ _ _ _ hInv _ hM) h)

/-- **The bind writes no saved register**: a context over a context, the bound
thread's binding codes, its placement on its home queue, and the release
placement. -/
theorem schedContextBindPerform_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop}
    {st : SystemState} {vScId : SeLe4n.ValidObjId} {vThreadId : SeLe4n.ValidThreadId}
    (hInv : st.objects.invExt)
    (hA : SchedContextOps.schedContextDonateAdmitted st vScId vThreadId = true) :
    savedRegsKeptExcept W st (SchedContextOps.schedContextBindPerform st vScId vThreadId) := by
  obtain ⟨sc, hSc, tcb, -, hT, -, hEq⟩ :=
    SchedContextOps.schedContextBindPerform_of_donateAdmitted st vScId vThreadId hA
  rw [hEq]
  try dsimp only []
  have hO : st.objects[vScId.val]? = some (.schedContext sc) :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc
  refine savedRegsKeptExcept.trans ?_ (.of_releaseLinks (SystemState.releasePlace_agree _ _ _))
  split
  · refine savedRegsKeptExcept.trans ?_
      (.of_objects_eq (SystemState.markReschedulePendingOnCore_objects _ _))
    refine savedRegsKeptExcept.trans ?_
      (.of_runLinks (SystemState.runEnqueueOnCore_objectsAgreeOffRunLinks _ _ _ _))
    refine savedRegsKeptExcept.trans ?_ (.updateTcb _ _ _ ?_ (fun _ => rfl))
    · exact .rewriteObject_notTcb _ hInv (fun x hx => by rw [hO] at hx; cases hx)
        (fun x hx => by cases hx)
    · exact SystemState.rewriteObject_preserves_objects_invExt _ _ _ _ hInv
  · refine savedRegsKeptExcept.trans ?_ (.updateTcb _ _ _ ?_ (fun _ => rfl))
    · exact .rewriteObject_notTcb _ hInv (fun x hx => by rw [hO] at hx; cases hx)
        (fun x hx => by cases hx)
    · exact SystemState.rewriteObject_preserves_objects_invExt _ _ _ _ hInv

/-- **seL4-MCS `maybeDonateSchedContext` writes no saved register**: the
identity, or the bind's perform under seL4's guard. -/
theorem maybeDonateSchedContext_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop}
    {st : SystemState} (n : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    savedRegsKeptExcept W st (maybeDonateSchedContext st n tid) :=
  maybeDonateSchedContext_induct (fun a b => savedRegsKeptExcept W a b) st n tid
    (fun _ _ => rfl) (fun _ _ _ hA => schedContextBindPerform_savedRegsKeptExcept hInv hA)

/-- …so a census survives a donation after it: the donation or
nothing. -/
theorem savedRegsWrittenFree.donate {e : CoreId}
    {base pre post : SystemState}
    (h : savedRegsWrittenFree e base pre post) (n : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (hInv : post.objects.invExt) :
    savedRegsWrittenFree e base pre (maybeDonateSchedContext post n tid) :=
  (fun t => by
      rw [maybeDonateSchedContext_savedRegsKeptExcept (W := fun _ => False) n tid hInv t id]
      exact h t)

/-- The bind is its writes under seL4's donation guard
(`schedContextBind_ok_donate`). -/
theorem schedContextBind_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop}
    {st st' : SystemState} {vScId : SeLe4n.ValidObjId} {vThreadId : SeLe4n.ValidThreadId}
    (hInv : st.objects.invExt)
    (h : SchedContextOps.schedContextBind vScId vThreadId st = .ok ((), st')) :
    savedRegsKeptExcept W st st' := by
  obtain ⟨hA, rfl⟩ := SchedContextOps.schedContextBind_ok_donate h
  exact schedContextBindPerform_savedRegsKeptExcept hInv hA

/-- **The unbind writes no saved register**: a context over a context, the
thread's binding codes, its bucket, the replenishment purge and the key hooks;
the running core's slot is cleared in the scheduler alone. -/
theorem schedContextUnbind_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop}
    {st st' : SystemState} {vScId : SeLe4n.ValidObjId} (hInv : st.objects.invExt)
    (h : SchedContextOps.schedContextUnbind vScId st = .ok ((), st')) :
    savedRegsKeptExcept W st st' := by
  unfold SchedContextOps.schedContextUnbind at h
  split at h
  · rename_i sc hSc _
    have hO : st.objects[vScId.val]? = some (.schedContext sc) :=
      (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc
    split at h
    · cases h
    · split at h
      · cases h
        refine savedRegsKeptExcept.trans ?_ (.of_objects_eq (markKeyChangeFor_objects _ _ _))
        refine savedRegsKeptExcept.trans ?_ (.of_objects_eq (markCandidacyGainFor_objects _ _ _))
        refine savedRegsKeptExcept.trans ?_ (.of_releaseLinks (SchedContextOps.purgeReplenishment_agree _ _))
        refine savedRegsKeptExcept.trans ?_
          (.of_runLinks (SchedContextOps.schedContextUnbindQueueStage_objectsAgreeOffRunLinks _ _ _ _ _))
        refine savedRegsKeptExcept.trans ?_ (.updateTcb _ _ _ ?_ (fun _ => rfl))
        · exact savedRegsKeptExcept.trans (.of_objects_eq rfl) (.rewriteObject_notTcb _ hInv
            (fun x hx => by rw [hO] at hx; cases hx) (fun x hx => by cases hx))
        · exact SystemState.rewriteObject_preserves_objects_invExt _ _ _ _ hInv
      · cases h
        refine savedRegsKeptExcept.trans ?_ (.of_releaseLinks (SchedContextOps.purgeReplenishment_agree _ _))
        exact .rewriteObject_notTcb _ hInv (fun x hx => by rw [hO] at hx; cases hx)
          (fun x hx => by cases hx)
  · cases h

/-- **seL4's `maybeReturnSchedContext` writes no saved register**: it clears
two binding codes and a context's thread link. -/
theorem maybeReturnSchedContext_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop}
    {st : SystemState} (n : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    savedRegsKeptExcept W st (maybeReturnSchedContext st n tid) := fun t _ => by
  unfold SystemState.savedRegs SystemState.getTcb?
  rcases maybeReturnSchedContext_objects st n tid hInv t.toObjId with
    e | ⟨y, hy, e⟩ | ⟨sc, sc', hs, e⟩
  · rw [e]
  · rw [e, hy] <;> rfl
  · rw [e, hs]

/-- …so a census survives a return after it. -/
theorem savedRegsWrittenFree.giveBack {e : CoreId} {base pre post : SystemState}
    (h : savedRegsWrittenFree e base pre post) (n : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (hInv : post.objects.invExt) :
    savedRegsWrittenFree e base pre (maybeReturnSchedContext post n tid) := fun t => by
  rw [maybeReturnSchedContext_savedRegsKeptExcept (W := fun _ => False) n tid hInv t id]
  exact h t

/-- **seL4 `receiveIPC`'s return writes no saved registers**: it clears two
binding codes and a context's thread link. -/
theorem receiveReturnSchedContext_savedRegs (blocks : Bool) (st : SystemState)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) (t : SeLe4n.ThreadId) :
    (receiveReturnSchedContext blocks st tid).savedRegs t = st.savedRegs t := by
  unfold SystemState.savedRegs SystemState.getTcb?
  rcases receiveReturnSchedContext_objects blocks st tid hInv t.toObjId with
    e | ⟨y, hy, e⟩ | ⟨sc, sc', hs, e⟩
  · rw [e]
  · rw [e, hy] <;> rfl
  · rw [e, hs]

/-- …so a census survives the return before the receive. -/
theorem savedRegsWrittenFree.receiveReturn {e : CoreId} {base : SystemState} (blocks : Bool)
    (st : SystemState) (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    savedRegsWrittenFree e base st (receiveReturnSchedContext blocks st tid) := fun t =>
  .inl (receiveReturnSchedContext_savedRegs blocks st tid hInv t)

/-- **A prefix the executing core's scheduling point ends**: the prefix writes
only threads free at `base` and keeps or clears the core's slot, so the outgoing
thread the point saves was the core's current thread at the prefix's start. -/
theorem savedRegsWrittenFree_schedPoint {e : CoreId} {base s0 s s' : SystemState}
    (hW : savedRegsWrittenFree e base s0 s) (hInv : s.objects.invExt)
    (hK : currentKeptOnCore e s0 s)
    (hFree : ∀ t, s0.scheduler.currentOnCore e = some t → offCoreFree e base t)
    (h : s' = s ∨ handleRescheduleSgiOnCore s e = .ok s') : savedRegsWrittenFree e base s0 s' := by
  rcases h with rfl | h
  · exact hW
  · exact hW.trans (handleRescheduleSgiOnCore_savedRegsWrittenFree hInv
      (fun t ht => hFree t (hK t ht)) h)

/-- The caller is the executing core's current thread, which no other core
holds. -/
theorem offCoreFree_of_currentOn {e : CoreId} {st : SystemState} (hU : currentsUnique st)
    (hN : st.currentNotResidentElsewhere) :
    ∀ t, st.scheduler.currentOnCore e = some t → offCoreFree e st t :=
  fun _ ht => offCoreFree_of_current ht hU hN

/-- WS-ZA ZA6.28: **what a scheduling arm does before its scheduling point**: it
writes only threads free of every core at `base`, keeps or clears the executing
core's slot, writes not that core's bank, and ends in no scheduling point or in
the core's reschedule.  The census (`SchedPointPrefix.writtenFree`) and the
executing core's bank agreement both read it. -/
structure SchedPointPrefix (e : CoreId) (base st s st' : SystemState) : Prop where
  writes : ∀ e', savedRegsWrittenFree e' base st s
  current : currentKeptOnCore e st s
  bank : s.machine.regsOnCore e = st.machine.regsOnCore e
  inv : s.objects.invExt
  point : st' = s ∨ handleRescheduleSgiOnCore s e = .ok st'

/-- A prefix that writes no saved register, at any `base`. -/
theorem SchedPointPrefix.of_kept {e : CoreId} {base st s st' : SystemState}
    (k : savedRegsKeptExcept (fun _ => False) st s) (hK : currentKeptOnCore e st s)
    (hB : s.machine.regsOnCore e = st.machine.regsOnCore e) (hI : s.objects.invExt)
    (hP : st' = s ∨ handleRescheduleSgiOnCore s e = .ok st') : SchedPointPrefix e base st s st' :=
  ⟨fun _ => .of_kept k fun _ h => h.elim, hK, hB, hI, hP⟩

/-- A step that writes no saved register, the executing core's slot or its bank,
ahead of a prefix. -/
theorem SchedPointPrefix.cons {e : CoreId} {base st₀ st s st' : SystemState}
    (k : savedRegsKeptExcept (fun _ => False) st₀ st) (hK : currentKeptOnCore e st₀ st)
    (hB : st.machine.regsOnCore e = st₀.machine.regsOnCore e) (P : SchedPointPrefix e base st s st') :
    SchedPointPrefix e base st₀ s st' :=
  ⟨fun e' => (savedRegsWrittenFree.of_kept k fun _ h => h.elim).trans (P.writes e'),
    hK.trans P.current, P.bank.trans hB, P.inv, P.point⟩

/-- **The census of a scheduling arm**: the prefix's, then the scheduling point's
save of the core's current thread, which the prefix found there. -/
theorem SchedPointPrefix.writtenFree {e : CoreId} {base st s st' : SystemState}
    (P : SchedPointPrefix e base st s st')
    (hFree : ∀ t, st.scheduler.currentOnCore e = some t → offCoreFree e base t) :
    savedRegsWrittenFree e base st st' :=
  savedRegsWrittenFree_schedPoint (P.writes e) P.inv P.current hFree P.point

/-- **The census of a scheduling arm whose core's current thread is free at
`base` or matched by the bank.** -/
theorem SchedPointPrefix.writtenFree_of_freeOrMatched {e : CoreId} {base st s st' : SystemState}
    (P : SchedPointPrefix e base st s st') (hQ : currentFreeOrMatched e base st) :
    savedRegsWrittenFree e base st st' := by
  rcases P.point with rfl | h
  · exact P.writes e
  · exact (P.writes e).trans (handleRescheduleSgiOnCore_savedRegsWrittenFree_of_freeOrMatched
      P.inv (hQ.of_frame P.current P.bank (P.writes e)) h)

/-- A scheduling arm keeps its core's current thread free at `base` or matched
by the bank. -/
theorem SchedPointPrefix.currentFreeOrMatched {e : CoreId} {base st s st' : SystemState}
    (P : SchedPointPrefix e base st s st') (hQ : currentFreeOrMatched e base st) :
    currentFreeOrMatched e base st' := by
  rcases P.point with rfl | h
  · exact hQ.of_frame P.current P.bank (P.writes e)
  · exact handleRescheduleSgiOnCore_currentFreeOrMatched P.inv
      (hQ.of_frame P.current P.bank (P.writes e)) h

/-- **`SchedContext_Unbind` writes no saved register**: the thread unbind (the
current thread's context is refused, so no scheduling point runs), then the
notification unbind and the reply-stack unlink. -/
theorem schedContextUnbindAllOnCore_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop}
    {vScId : SeLe4n.ValidObjId} {ec : CoreId} {st st' : SystemState}
    {sgi? : Option (CoreId × Concurrency.SgiKind)} (hInv : st.objects.invExt)
    (h : SchedContextOps.schedContextUnbindAllOnCore vScId ec st = .ok (st', sgi?)) :
    savedRegsKeptExcept W st st' := by
  obtain ⟨stU, hU | ⟨-, -, hU⟩, rfl⟩ := SchedContextOps.schedContextUnbindAllOnCore_ok h
  · obtain ⟨rfl, -⟩ := hU
    exact (unbindSchedContextNotification_savedRegsKeptExcept _ _ hInv).trans
      (schedContextUnbindReply_savedRegsKeptExcept _ _
        (unbindSchedContextNotification_preserves_objects_invExt _ _ hInv))
  · have hIU := (schedContextUnbind_stepCovers st stU vScId ec hInv hU).2
    exact (schedContextUnbind_savedRegsKeptExcept hInv hU).trans
      ((unbindSchedContextNotification_savedRegsKeptExcept _ _ hIU).trans
        (schedContextUnbindReply_savedRegsKeptExcept _ _
          (unbindSchedContextNotification_preserves_objects_invExt _ _ hIU)))

/-- **`SchedContext_UnbindObject` writes no saved register**: on a thread, the
thread unbind (the current thread's context is refused); on a notification,
the notification unbind. -/
theorem schedContextUnbindThreadObjectOnCore_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop}
    {vScId : SeLe4n.ValidObjId} {tid : SeLe4n.ThreadId} {ec : CoreId} {st st' : SystemState}
    {sgi? : Option (CoreId × Concurrency.SgiKind)} (hInv : st.objects.invExt)
    (h : SchedContextOps.schedContextUnbindThreadObjectOnCore vScId tid ec st = .ok (st', sgi?)) :
    savedRegsKeptExcept W st st' :=
  schedContextUnbind_savedRegsKeptExcept hInv
    (SchedContextOps.schedContextUnbindOnCore_ok
      (SchedContextOps.schedContextUnbindThreadObjectOnCore_ok h)).2.1

theorem schedContextUnbindNotificationObject_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop}
    {vScId : SeLe4n.ValidObjId} {n : SeLe4n.ObjId} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (h : SchedContextOps.schedContextUnbindNotificationObject vScId n st = .ok ((), st')) :
    savedRegsKeptExcept W st st' := by
  obtain ⟨-, rfl⟩ := SchedContextOps.schedContextUnbindNotificationObject_ok h
  exact unbindSchedContextNotification_savedRegsKeptExcept _ _ hInv

/-! ### The priority arms -/

/-- The priority write: the thread's priority alone. -/
theorem updatePrioritySource_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop} (st : SystemState)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (p : SeLe4n.Priority) (hInv : st.objects.invExt) :
    savedRegsKeptExcept W st (SchedContext.PriorityManagement.updatePrioritySource st tid tcb p) := by
  unfold SchedContext.PriorityManagement.updatePrioritySource
  exact .updateTcb st tid _ hInv (fun _ => rfl)

/-- The bucket re-key writes run-queue links and the scheduler alone. -/
theorem migrateRunQueueBucketOnCore_machine (st : SystemState) (tid : SeLe4n.ThreadId)
    (p : SeLe4n.Priority) (h : CoreId) :
    (SchedContext.PriorityManagement.migrateRunQueueBucketOnCore st tid p h).machine =
      st.machine := by
  unfold SchedContext.PriorityManagement.migrateRunQueueBucketOnCore
  split <;> simp

/-- WS-ZA ZA6.28: **a priority change writes no saved register, slot or bank
before its scheduling point**: the priority write, the bucket re-key, the key
hook and the boost re-walk write priorities, run-queue links and boost codes. -/
theorem applyPriorityChangeOnCore_schedPointPrefix {e : CoreId} {base st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB} {p : SeLe4n.Priority} {b : Bool}
    {sgi? : Option (CoreId × Concurrency.SgiKind)} (hInv : st.objects.invExt)
    (h : SchedContext.PriorityManagement.applyPriorityChangeOnCore st tid tcb p e b = .ok (st', sgi?)) :
    ∃ s, SchedPointPrefix e base st s st' := by
  unfold SchedContext.PriorityManagement.applyPriorityChangeOnCore at h
  have hI1 := SchedContext.PriorityManagement.updatePrioritySource_preserves_objects_invExt st tid tcb p hInv
  have hI2 := SchedContext.PriorityManagement.migrateRunQueueBucketOnCore_objects_invExt _ tid p
    (determineTargetCore st tid) hI1
  have hI3 : (markKeyChangeFor (SchedContext.PriorityManagement.migrateRunQueueBucketOnCore
      (SchedContext.PriorityManagement.updatePrioritySource st tid tcb p) tid p
      (determineTargetCore st tid)) tid (effectiveSchedParams st tcb)).objects.invExt := by
    rw [markKeyChangeFor_objects]; exact hI2
  have k : savedRegsKeptExcept (fun _ => False) st (PriorityInheritance.repropagateFromWaiter
      (markKeyChangeFor (SchedContext.PriorityManagement.migrateRunQueueBucketOnCore
        (SchedContext.PriorityManagement.updatePrioritySource st tid tcb p) tid p
        (determineTargetCore st tid)) tid (effectiveSchedParams st tcb)) tid e st.objects.size) :=
    (((updatePrioritySource_savedRegsKeptExcept st tid tcb p hInv).trans
      (.of_runLinks (SchedContext.PriorityManagement.migrateRunQueueBucketOnCore_objectsAgreeOffRunLinks
        _ _ _ _))).trans (.of_objects_eq (markKeyChangeFor_objects _ _ _))).trans
      (.of_repropagateFromWaiter _ tid e _ hI3)
  have C := fun e' => (PriorityInheritance.repropagateFromWaiter_preserves
    (fun s => stepCovers e' _ s ∧ s.objects.invExt) _ tid e st.objects.size
    (fun server _ => propagatePipChainCrossCore_stepCovers e' e _ _ server hI3)
    ⟨stepCovers_refl e' _, hI3⟩).1
  obtain ⟨objs, hU⟩ := SchedContext.PriorityManagement.updatePrioritySource_only_modifies_objects st tid tcb p
  refine ⟨_, .of_kept k ((currentKeptOnCore.of_eq ?_).trans (.of_stepCovers C))
    (((C (otherCore e)).banksKept e (ne_otherCore e)).trans ?_)
    (PriorityInheritance.repropagateFromWaiter_preserves_objects_invExt _ tid e _ hI3)
    (SchedContext.PriorityManagement.priorityRescheduleOnCore_state_cases _ _ _ _ _ _ h)⟩
  · rw [markKeyChangeFor_currentOnCore, migrateRunQueueBucketOnCore_currentOnCore, hU]
  · rw [markKeyChangeFor_machine, migrateRunQueueBucketOnCore_machine, hU]

/-- WS-ZA ZA6.25: **a priority change writes no saved register but its
scheduling point's**. -/
theorem applyPriorityChangeOnCore_savedRegsWrittenFree {e : CoreId} {base st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB} {p : SeLe4n.Priority} {b : Bool}
    {sgi? : Option (CoreId × Concurrency.SgiKind)} (hInv : st.objects.invExt)
    (hFree : ∀ t, st.scheduler.currentOnCore e = some t → offCoreFree e base t)
    (h : SchedContext.PriorityManagement.applyPriorityChangeOnCore st tid tcb p e b = .ok (st', sgi?)) :
    savedRegsWrittenFree e base st st' := by
  obtain ⟨_, P⟩ := applyPriorityChangeOnCore_schedPointPrefix (base := base) hInv h
  exact P.writtenFree hFree

/-- WS-ZA ZA6.28: **the priority write's prefix**: the checks read, then the
priority change's. -/
theorem setPriorityOnCore_schedPointPrefix {e : CoreId} {base st st' : SystemState}
    {vCallerTid vTargetTid : SeLe4n.ValidThreadId} {p : SeLe4n.Priority}
    {sgi? : Option (CoreId × Concurrency.SgiKind)} (hInv : st.objects.invExt)
    (h : SchedContext.PriorityManagement.setPriorityOnCore st vCallerTid vTargetTid p e =
      .ok (st', sgi?)) : ∃ s, SchedPointPrefix e base st s st' := by
  unfold SchedContext.PriorityManagement.setPriorityOnCore at h
  split at h
  · split at h
    · cases h
    · split at h
      · exact applyPriorityChangeOnCore_schedPointPrefix hInv h
      · cases h
  · cases h

/-- WS-ZA ZA6.25: **the priority write writes no saved register but its
scheduling point's**. -/
theorem setPriorityOnCore_savedRegsWrittenFree {e : CoreId} {st st' : SystemState}
    {vCallerTid vTargetTid : SeLe4n.ValidThreadId} {p : SeLe4n.Priority}
    {sgi? : Option (CoreId × Concurrency.SgiKind)} (hInv : st.objects.invExt)
    (hU : currentsUnique st) (hN : st.currentNotResidentElsewhere)
    (h : SchedContext.PriorityManagement.setPriorityOnCore st vCallerTid vTargetTid p e =
      .ok (st', sgi?)) : savedRegsWrittenFree e st st st' := by
  obtain ⟨_, P⟩ := setPriorityOnCore_schedPointPrefix (base := st) hInv h
  exact P.writtenFree (offCoreFree_of_currentOn hU hN)

/-- WS-ZA ZA6.28: **the ceiling write's prefix**: the ceiling is the target's
slot rewritten with its saved registers, and a ceiling that bites is a priority
change. -/
theorem setMCPriorityOnCore_schedPointPrefix {e : CoreId} {base st st' : SystemState}
    {vCallerTid vTargetTid : SeLe4n.ValidThreadId} {p : SeLe4n.Priority}
    {sgi? : Option (CoreId × Concurrency.SgiKind)} (hInv : st.objects.invExt)
    (h : SchedContext.PriorityManagement.setMCPriorityOnCore st vCallerTid vTargetTid p e =
      .ok (st', sgi?)) : ∃ s, SchedPointPrefix e base st s st' := by
  unfold SchedContext.PriorityManagement.setMCPriorityOnCore at h
  split at h
  · split at h
    · cases h
    · split at h
      · rename_i targetTcb hTarget _
        have hPre := (SystemState.getTcb?_eq_some_iff st vTargetTid.val targetTcb).mp hTarget
        have hAd := SystemState.rewriteAdmissible_tcb hTarget { targetTcb with maxControlledPriority := p }
        have k : savedRegsKeptExcept (fun _ => False) st
            (st.rewriteObject vTargetTid.val.toObjId (.tcb { targetTcb with maxControlledPriority := p }) hAd) :=
          .rewriteObject_tcb hAd hInv hPre rfl
        have hI := SystemState.rewriteObject_preserves_objects_invExt st _ _ hAd hInv
        have hK : currentKeptOnCore e st
            (st.rewriteObject vTargetTid.val.toObjId (.tcb { targetTcb with maxControlledPriority := p }) hAd) :=
          .of_eq (by rw [SystemState.rewriteObject_scheduler])
        have hB : (st.rewriteObject vTargetTid.val.toObjId
            (.tcb { targetTcb with maxControlledPriority := p }) hAd).machine.regsOnCore e =
              st.machine.regsOnCore e := by rw [SystemState.rewriteObject_machine]
        dsimp only at h
        split at h
        · obtain ⟨s, P⟩ := applyPriorityChangeOnCore_schedPointPrefix (base := base) hI h
          exact ⟨s, .cons k hK hB P⟩
        · cases h; exact ⟨_, .of_kept k hK hB hI (.inl rfl)⟩
      · cases h
  · cases h

/-- WS-ZA ZA6.25: **the ceiling write writes no saved register but its
scheduling point's**. -/
theorem setMCPriorityOnCore_savedRegsWrittenFree {e : CoreId} {st st' : SystemState}
    {vCallerTid vTargetTid : SeLe4n.ValidThreadId} {p : SeLe4n.Priority}
    {sgi? : Option (CoreId × Concurrency.SgiKind)} (hInv : st.objects.invExt)
    (hU : currentsUnique st) (hN : st.currentNotResidentElsewhere)
    (h : SchedContext.PriorityManagement.setMCPriorityOnCore st vCallerTid vTargetTid p e =
      .ok (st', sgi?)) : savedRegsWrittenFree e st st st' := by
  obtain ⟨_, P⟩ := setMCPriorityOnCore_schedPointPrefix (base := st) hInv h
  exact P.writtenFree (offCoreFree_of_currentOn hU hN)

/-! ### The Consumed invocation -/

/-- WS-ZA ZA6.25: **the Consumed invocation writes the caller's saved registers
alone**: its consumed time lands in the caller's first message register, and the
caller is the executing core's current thread. -/
theorem schedContextConsumedOnCore_savedRegsWrittenFree {e : CoreId} {st st' : SystemState}
    {s : SeLe4n.SchedContextId} (hInv : st.objects.invExt) (hU : currentsUnique st)
    (hN : st.currentNotResidentElsewhere) (h : schedContextConsumedOnCore s e st = .ok st') :
    savedRegsWrittenFree e st st st' := by
  obtain ⟨caller, hCur, rfl⟩ := schedContextConsumedOnCore_ok h
  refine savedRegsWrittenFree.of_kept (W := (· = caller)) ?_
    (fun _ ht => ht ▸ offCoreFree_of_currentOn hU hN caller hCur)
  unfold setConsumed
  split
  · exact (savedRegsKeptExcept.updateSchedContext st _ _ hInv).trans
      (.updateTcb_written _ caller _ (SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hInv) rfl)
  · exact .of_objects_eq rfl

/-! ### The yieldTo invocation -/

/-- WS-ZA ZA6.29: `setConsumed` writes its thread's saved registers alone. -/
theorem setConsumed_savedRegsKeptExceptThread {callOnly : Bool} (X : SystemState) (s : SeLe4n.SchedContextId)
    (y : SeLe4n.ThreadId) (hX : X.objects.invExt) :
    savedRegsKeptExcept (· = y) X (setConsumed X s y callOnly) := by
  unfold setConsumed
  split
  · exact (savedRegsKeptExcept.updateSchedContext X _ _ hX).trans
      (.updateTcb_written _ y _ (SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hX) rfl)
  · exact .of_objects_eq rfl

/-- The requeue writes run-queue links and a flag. -/
theorem yieldToRequeue_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop} (S : SystemState)
    (home : CoreId) (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) :
    savedRegsKeptExcept W S (SchedContextOps.yieldToRequeue S home t p) := by
  unfold SchedContextOps.yieldToRequeue
  split
  · exact .of_objects_eq rfl
  · exact ((savedRegsKeptExcept.of_runLinks (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks S home t)).trans
      (.of_runLinks (SystemState.runEnqueueHeadOnCore_objectsAgreeOffRunLinks _ home t p))).trans
      (.of_objects_eq (SystemState.markReschedulePendingOnCore_objects _ _))

/-- The linked branch's prefix writes a yield-to code, a yield-from code and
run-queue links. -/
theorem yieldToLinkPrefix_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop} (S : SystemState)
    (c : CoreId) (s : SeLe4n.SchedContextId) (caller t : SeLe4n.ThreadId) (pC pT : SeLe4n.Priority)
    (hS : S.objects.invExt) :
    savedRegsKeptExcept W S (SchedContextOps.yieldToLinkPrefix S c s caller t pC pT) := by
  have k1 : savedRegsKeptExcept W S (setYieldLink S s caller) := by
    unfold setYieldLink
    exact (savedRegsKeptExcept.updateSchedContext S _ _ hS).trans (.updateTcb _ caller _
      (SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hS) (fun _ => rfl))
  unfold SchedContextOps.yieldToLinkPrefix
  generalize setYieldLink S s caller = X at k1
  have k2 := k1.trans (.of_runLinks (SystemState.runRemoveOnCore_objectsAgreeOffRunLinks X c t))
  generalize X.runRemoveOnCore c t = X2 at k2
  have k3 := k2.trans (.of_runLinks (SystemState.runDescheduleOnCore_objectsAgreeOffRunLinks X2 c caller))
  generalize X2.runDescheduleOnCore c caller = X3 at k3
  have k4 := k3.trans (.of_runLinks (SystemState.runEnqueueHeadOnCore_objectsAgreeOffRunLinks X3 c caller pC))
  generalize X3.runEnqueueHeadOnCore c caller pC = X4 at k4
  exact k4.trans (.of_runLinks (SystemState.runEnqueueHeadOnCore_objectsAgreeOffRunLinks X4 c t pT))

/-- The linked branch's prefix keeps or clears core `c`'s slot. -/
theorem yieldToLinkPrefix_currentKeptOnCore (S : SystemState) (c : CoreId)
    (s : SeLe4n.SchedContextId) (caller t : SeLe4n.ThreadId) (pC pT : SeLe4n.Priority) :
    currentKeptOnCore c S (SchedContextOps.yieldToLinkPrefix S c s caller t pC pT) := by
  intro u hu
  unfold SchedContextOps.yieldToLinkPrefix at hu
  rw [SystemState.runEnqueueHeadOnCore_currentOnCore, SystemState.runEnqueueHeadOnCore_currentOnCore,
    SystemState.runDescheduleOnCore_currentOnCore] at hu
  split at hu
  · cases hu
  · simpa [SchedulerState.setRunQueueOnCore, SchedulerState.setRunQueueEndsOnCore,
      SchedulerState.currentOnCore, SystemState.setYieldLink_scheduler] using hu

/-- WS-ZA ZA6.29: **the yieldTo invocation writes the saved registers of no
thread another core holds**: the completion writes the context's earlier
yielder, which is linked and so held by no core (`yieldLinkedNotResident`);
`setConsumed` writes the caller, the executing core's current thread; the
linked branch's scheduling point saves the core's outgoing thread, which the
prefix found there (the caller, or none once it is descheduled); every other
write is a link or a code. -/
theorem schedContextYieldToOnCore_savedRegsWrittenFree {e : CoreId} {st st' : SystemState}
    {s : SeLe4n.SchedContextId} (hInv : st.objects.invExt) (hU : currentsUnique st)
    (hN : st.currentNotResidentElsewhere) (hYA : st.yieldLinksAgree)
    (hYN : st.yieldLinkedNotResident) (h : SchedContextOps.schedContextYieldToOnCore s e st = .ok st') :
    savedRegsWrittenFree e st st st' := by
  obtain ⟨caller, -, t, -, -, hCur, -, -, -, -, -, -, -, rfl⟩ :=
    SchedContextOps.schedContextYieldToOnCore_ok h
  have hFreeC : offCoreFree e st caller := offCoreFree_of_currentOn hU hN caller hCur
  have h1 : savedRegsWrittenFree e st st (completeYieldFrom st s) :=
    .of_kept (completeYieldFrom_savedRegsKeptExcept hInv)
      (fun _ ⟨_, _, hS, hC, hy⟩ => hy ▸ offCoreFree_of_yieldCode hYN (yieldCode_of_yieldFrom hYA hS hC))
  have hInv1 := SystemState.completeYieldFrom_preserves_objects_invExt st s hInv
  unfold SchedContextOps.yieldToBound
  dsimp only
  have h2 : savedRegsWrittenFree e st st ((completeYieldFrom st s).releasePlace
      (determineTargetCore (completeYieldFrom st s) t) s) :=
    h1.trans (.of_kept (W := fun _ => False)
      (.of_releaseLinks (SystemState.releasePlace_agree _ _ _)) fun _ h => h.elim)
  have hInv2 := SystemState.releasePlace_objects_invExt _
    (determineTargetCore (completeYieldFrom st s) t) s hInv1
  have hCur2 : ((completeYieldFrom st s).releasePlace (determineTargetCore (completeYieldFrom st s) t)
      s).scheduler.currentOnCore e = st.scheduler.currentOnCore e := by
    rw [(SystemState.releasePlace_releaseOnlyWrite _ _ _).currentOnCore e,
      SystemState.completeYieldFrom_scheduler]
  generalize (completeYieldFrom st s).releasePlace (determineTargetCore (completeYieldFrom st s) t)
    s = st2 at h2 hInv2 hCur2 ⊢
  have hSet : ∀ X : SystemState, X.objects.invExt → savedRegsWrittenFree e st st X →
      savedRegsWrittenFree e st st (setConsumed X s caller true) := fun X hX hW =>
    hW.trans (.of_kept (setConsumed_savedRegsKeptExceptThread X s caller hX) fun _ hy => hy ▸ hFreeC)
  have hLink : ∀ pC pT, savedRegsWrittenFree e st st
      (SchedContextOps.yieldToLink st2 e s caller t pC pT) := fun pC pT =>
    savedRegsWrittenFree_schedPoint
      (h2.trans (.of_kept (W := fun _ => False)
        (yieldToLinkPrefix_savedRegsKeptExcept st2 e s caller t pC pT hInv2)
        fun _ h => h.elim))
      (SchedContextOps.yieldToLinkPrefix_objects_invExt st2 e s caller t pC pT hInv2)
      ((currentKeptOnCore.of_eq hCur2).trans
        (yieldToLinkPrefix_currentKeptOnCore st2 e s caller t pC pT))
      (fun u hu => offCoreFree_of_currentOn hU hN u hu)
      (.inr (SchedContextOps.yieldToLink_sgi st2 e s caller t pC pT))
  split
  · exact hSet _ hInv2 h2
  · split
    · exact hSet _ hInv2 h2
    · split
      · exact hSet _ hInv2 h2
      · split
        · split
          · exact hSet _ (SchedContextOps.yieldToRequeue_objects_invExt _ _ _ _ hInv2)
              (h2.trans (.of_kept (W := fun _ => False)
                (yieldToRequeue_savedRegsKeptExcept st2 _ t _) fun _ h => h.elim))
          · exact hLink _ _
        · exact hSet _ hInv2 h2

/-! ### The resume -/

/-- The resume's restore: the IPC clear, the state and boost write, keeping the
thread's own register window (`restoreToReady` stages nothing). -/
theorem resumeReadyMidState_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop} (st : SystemState)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    savedRegsKeptExcept W st (Lifecycle.Suspend.resumeReadyMidState st tid) :=
  (show savedRegsKeptExcept W st (Lifecycle.Suspend.restoreToReady st tid) from
    savedRegsKeptExcept.updateTcb st tid _ hInv (fun _ => rfl)).trans
    (.updateTcb _ tid _ (Lifecycle.Suspend.restoreToReady_invExt st tid hInv) (fun _ => rfl))

/-- WS-ZA ZA6.28: **the resume writes no saved register, slot or bank before
its scheduling point**: the restore keeps the resumed thread's window, the key
hook writes no object, the enqueue writes run-queue links, and every core's slot
is kept up to the local reschedule. -/
theorem resumeThreadOnCore_schedPointPrefix {e : CoreId} {base st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt)
    (h : Lifecycle.Suspend.resumeThreadOnCore st vtid e = .ok (st', sgi?)) :
    ∃ s, SchedPointPrefix e base st s st' := by
  unfold Lifecycle.Suspend.resumeThreadOnCore at h
  dsimp only [] at h
  split at h
  · split at h
    · cases h
    have hMid := resumeReadyMidState_objects_invExt st vtid.val hInv
    have h1Inv : (markKeyChangeFrom st (Lifecycle.Suspend.resumeReadyMidState st vtid.val)
        vtid.val).objects.invExt := by rw [markKeyChangeFrom_objects]; exact hMid
    have hCInv := Lifecycle.Suspend.resumeContext_objects_invExt _ vtid.val
      (determineTargetCore st vtid.val) h1Inv
    -- WS-ZA ZA6.33: the context's resume writes a context and release links.
    have kC : savedRegsKeptExcept (fun _ => False)
        (markKeyChangeFrom st (Lifecycle.Suspend.resumeReadyMidState st vtid.val) vtid.val)
        (Lifecycle.Suspend.resumeContext
          (markKeyChangeFrom st (Lifecycle.Suspend.resumeReadyMidState st vtid.val) vtid.val)
          vtid.val (determineTargetCore st vtid.val)) := by
      rcases Lifecycle.Suspend.resumeContext_cases
        (markKeyChangeFrom st (Lifecycle.Suspend.resumeReadyMidState st vtid.val) vtid.val)
        vtid.val (determineTargetCore st vtid.val) with hc | ⟨sc, hc⟩ <;> rw [hc]
      · exact .refl _
      · exact (savedRegsKeptExcept.of_map fun x => by
          rw [SystemState.updateSchedContext_getTcb? _ _ _ h1Inv]).trans
          (.of_releaseLinks (SchedContextOps.settleReturnedContext_agree _ _ _))
    have hMC : (Lifecycle.Suspend.resumeContext
        (markKeyChangeFrom st (Lifecycle.Suspend.resumeReadyMidState st vtid.val) vtid.val)
        vtid.val (determineTargetCore st vtid.val)).machine = st.machine := by
      rcases Lifecycle.Suspend.resumeContext_cases
        (markKeyChangeFrom st (Lifecycle.Suspend.resumeReadyMidState st vtid.val) vtid.val)
        vtid.val (determineTargetCore st vtid.val) with hc | ⟨sc, hc⟩ <;> rw [hc]
      · rw [markKeyChangeFrom_machine, PriorityInheritance.resumeReadyMidState_machine_eq]
      · rw [SchedContextOps.settleReturnedContext_machine, SystemState.updateSchedContext_machine,
          markKeyChangeFrom_machine, PriorityInheritance.resumeReadyMidState_machine_eq]
    generalize hSC : Lifecycle.Suspend.resumeContext
        (markKeyChangeFrom st (Lifecycle.Suspend.resumeReadyMidState st vtid.val) vtid.val)
        vtid.val (determineTargetCore st vtid.val) = sC at h hCInv kC hMC
    have kC' : savedRegsKeptExcept (fun _ => False) st sC :=
      ((resumeReadyMidState_savedRegsKeptExcept st vtid.val hInv).trans
        (.of_objects_eq (markKeyChangeFrom_objects _ _ _))).trans kC
    have hKC : currentKeptOnCore e st sC :=
      (currentKeptOnCore.of_eq (by
        rw [markKeyChangeFrom_currentOnCore, PriorityInheritance.resumeReadyMidState_scheduler_eq])).trans
        (hSC ▸ currentKeptOnCore.of_stepCovers fun e' =>
          resumeContext_stepCovers e' _ vtid.val (determineTargetCore st vtid.val) h1Inv)
    split at h
    · have k : savedRegsKeptExcept (fun _ => False) st
          (enqueueRunnableOnCore sC (determineTargetCore st vtid.val) vtid.val) :=
        kC'.trans (fun t _ => savedRegs_enqueueRunnableOnCore _ _ _ hCInv t)
      have hK : currentKeptOnCore e st
          (enqueueRunnableOnCore sC (determineTargetCore st vtid.val) vtid.val) :=
        hKC.trans (.of_offCore fun e' => enqueueRunnableOnCore_currentKept e' _ _ _)
      have hB : (enqueueRunnableOnCore sC (determineTargetCore st vtid.val)
          vtid.val).machine.regsOnCore e = st.machine.regsOnCore e := by
        rw [enqueueRunnableOnCore_machineEq, hMC]
      have h2Inv := enqueueRunnableOnCore_preserves_objects_invExt _
        (determineTargetCore st vtid.val) vtid.val hCInv
      split at h
      · split at h
        · rename_i st4 hH
          cases h
          exact ⟨_, .of_kept k hK hB h2Inv (.inr hH)⟩
        · cases h
      · cases h
        exact ⟨_, .of_kept k hK hB h2Inv (.inl rfl)⟩
    · cases h
      exact ⟨_, .of_kept kC' hKC (by rw [hMC]) hCInv (.inl rfl)⟩
  · cases h

/-- WS-ZA ZA6.25: **the resume writes no saved register but its scheduling
point's**. -/
theorem resumeThreadOnCore_savedRegsWrittenFree {e : CoreId} {base st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt)
    (hFree : ∀ t, st.scheduler.currentOnCore e = some t → offCoreFree e base t)
    (h : Lifecycle.Suspend.resumeThreadOnCore st vtid e = .ok (st', sgi?)) :
    savedRegsWrittenFree e base st st' := by
  obtain ⟨_, P⟩ := resumeThreadOnCore_schedPointPrefix (base := base) hInv h
  exact P.writtenFree hFree

/-- A resume that succeeds found its target suspended. -/
theorem resumeThreadOnCore_inactive {st st' : SystemState} {vtid : SeLe4n.ValidThreadId}
    {e : CoreId} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (h : Lifecycle.Suspend.resumeThreadOnCore st vtid e = .ok (st', sgi?)) :
    ∃ tcb, st.getTcb? vtid.val = some tcb ∧ tcb.threadState = .Inactive := by
  unfold Lifecycle.Suspend.resumeThreadOnCore at h
  dsimp only [] at h
  split at h
  · rename_i tcb hT
    split at h
    · cases h
    · rename_i hS
      exact ⟨tcb, hT, by simpa [bne_iff_ne, ne_eq] using hS⟩
  · cases h

/-- WS-ZA ZA6.25: **the resume writes the saved registers of no thread another
core holds.**  Its fault retire writes the restart frame of a suspended thread,
which no core runs (a current thread is active, `currentActive`), and only when
no core holds it resident (`retirePendingFaultForResume_savedRegsKeptOffCore`);
the resume itself writes no saved register but its scheduling point's. -/
theorem tcbResume_savedRegsKeptOffCore {e : CoreId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hN : st.currentNotResidentElsewhere)
    (h : Lifecycle.Suspend.resumeThreadOnCore (retirePendingFaultForResume st vtid.val) vtid e =
      .ok (st', sgi?)) : savedRegsKeptOffCore e st st' := by
  have hSch := retirePendingFaultForResume_scheduler_eq st vtid.val
  have hMach := retirePendingFaultForResume_machine st vtid.val
  have hInv1 := retirePendingFaultForResume_preserves_objects_invExt st vtid.val hInv
  have hStage := retirePendingFaultForResume_runQueueStage st vtid.val
  have hD1 := hStage.2.1 none hInv hR (hStage.1 hInv hR).2 hD
  obtain ⟨tcb, hT, hIn⟩ := resumeThreadOnCore_inactive h
  have hCur : ∀ d, d ≠ e → st.scheduler.currentOnCore d ≠ some vtid.val := fun d _ hd => by
    obtain ⟨x, hx, hA⟩ := hD1.currentActive d vtid.val (by rw [hSch]; exact hd)
    rw [hT] at hx; cases hx; exact hA hIn
  have hFree : ∀ t, (retirePendingFaultForResume st vtid.val).scheduler.currentOnCore e = some t →
      offCoreFree e (retirePendingFaultForResume st vtid.val) t := fun t ht => by
    have hF := offCoreFree_of_currentOn (currentsUnique_of_dequeuedUnique hD) hN t (by rw [← hSch]; exact ht)
    unfold offCoreFree at hF ⊢; rw [hSch, hMach]; exact hF
  have C := (resumeThreadOnCore_stepCovers _ st' vtid e sgi? hInv1 h).1
  exact savedRegsKeptOffCore_trans_stepCovers (retirePendingFaultForResume_savedRegsKeptOffCore hInv hCur)
    ((resumeThreadOnCore_savedRegsWrittenFree hInv1 hFree h).census C.currentKept C.residentKept) C

/-! ### The suspend -/

/-- WS-ZA ZA6.25, ZA6.33: **the suspend's IPC cancel writes the victim alone,
and only when it was blocked**, so then no core runs it or holds it resident
(`offCoreFree_of_blocked`); the head cut before it writes a holder's binding
owner code alone, and a ready victim's cancel writes no thread. -/
theorem cancelIpcKeepingContexts_savedRegsWrittenFree {e : CoreId} {st : SystemState}
    {v : SeLe4n.ThreadId} {tcb : TCB} (hInv : st.objects.invExt) (hB : blockedCurrentNowhere st)
    (hBN : st.blockedNotResident) (hT : st.getTcb? v = some tcb) :
    savedRegsWrittenFree e st st (Lifecycle.Suspend.cancelIpcKeepingContexts st v tcb) := by
  by_cases hS : tcb.ipcState = .ready
  · refine .of_kept (W := fun _ => False) (savedRegsKeptExcept.of_objects_eq ?_)
      (fun _ h => h.elim)
    simp only [Lifecycle.Suspend.cancelIpcKeepingContexts, Lifecycle.Suspend.cutCancelledCallerHead,
      Lifecycle.Suspend.cancelIpcBlocking, hS]
  · exact .of_kept ((savedRegsKeptExcept.of_map
      (cutCancelledCallerHead_getTcb?_map st tcb TCB.registerContext (fun _ => rfl) hInv)).trans
      (cancelIpcBlocking_savedRegsKeptExcept _ v tcb
        (Lifecycle.Suspend.cutCancelledCallerHead_preserves_objects_invExt st tcb hInv)))
      (fun _ ht => ht ▸ offCoreFree_of_blocked hB hBN hT hS)

/-- WS-ZA ZA6.28: **the suspend's prefix writes no saved register but a blocked
victim's, and not the executing core's slot or bank.**  The IPC cancel writes the
victim only when it was blocked (`cancelIpcKeepingContexts_savedRegsWrittenFree`);
the boost revert, the deschedule, the state clears, the release removal and the
yield-link cancel write boost codes, run-queue and release links and state
fields; and none puts a thread in the executing core's slot, so the thread its
scheduling point saves was the core's current thread at the entry. -/
theorem suspendThreadOnCore_schedPointPrefix {e : CoreId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt) (hB : blockedCurrentNowhere st) (hBN : st.blockedNotResident)
    (h : Lifecycle.Suspend.suspendThreadOnCore st vtid e = .ok (st', sgi?)) :
    ∃ s, SchedPointPrefix e st st s st' := by
  unfold Lifecycle.Suspend.suspendThreadOnCore at h
  dsimp only [] at h
  split at h
  · rename_i tcb hT
    split at h
    · cases h
      exact ⟨st, .of_kept (fun _ _ => rfl) (fun _ h => h) rfl hInv (.inl rfl)⟩
    have hW1 := fun e' => cancelIpcKeepingContexts_savedRegsWrittenFree (e := e') hInv hB hBN hT
    have hK1 : currentKeptOnCore e st (Lifecycle.Suspend.cancelIpcKeepingContexts st vtid.val tcb) :=
      .of_stepCovers fun e' => (cancelIpcKeepingContexts_stepCovers e' st vtid.val tcb hInv).1
    have hB1 : (Lifecycle.Suspend.cancelIpcKeepingContexts st vtid.val tcb).machine.regsOnCore e =
        st.machine.regsOnCore e :=
      (cancelIpcKeepingContexts_stepCovers (otherCore e) st vtid.val tcb hInv).1.banksKept e
        (ne_otherCore e)
    have h1Inv := (cancelIpcKeepingContexts_stepCovers e st vtid.val tcb hInv).2
    cases hBS : PriorityInheritance.blockingServer st vtid.val
    case' none =>
      rw [hBS] at h
      dsimp only at h
      generalize Lifecycle.Suspend.cancelIpcKeepingContexts st vtid.val tcb = s2 at h hW1 hK1 hB1 h1Inv
    case' some srv =>
      rw [hBS] at h
      dsimp only at h
      have hc := fun e' => propagatePipChainCrossCore_stepCovers e' e
        (Lifecycle.Suspend.cancelIpcKeepingContexts st vtid.val tcb).objects.size _ srv h1Inv
      replace hW1 := fun e' => (hW1 e').trans (.of_kept (W := fun _ => False)
        (.of_propagatePipChainCrossCore _ srv e
          (Lifecycle.Suspend.cancelIpcKeepingContexts st vtid.val tcb).objects.size h1Inv)
        (fun _ h => h.elim))
      replace hK1 := hK1.trans (.of_stepCovers fun e' => (hc e').1)
      replace hB1 := ((hc (otherCore e)).1.banksKept e (ne_otherCore e)).trans hB1
      replace h1Inv := (hc e).2
      clear hc
      generalize (PriorityInheritance.propagatePipChainCrossCore
        (Lifecycle.Suspend.cancelIpcKeepingContexts st vtid.val tcb) srv e).1 = s2 at h hW1 hK1 hB1 h1Inv
    all_goals
      have h4Inv : (descheduleAt s2 vtid.val (placedCoreOf? st vtid.val)).objects.invExt :=
        descheduleAt_objects_invExt _ _ _ h1Inv
      have h5Inv : (Lifecycle.Suspend.clearPendingStateValid
          (descheduleAt s2 vtid.val (placedCoreOf? st vtid.val)) vtid).objects.invExt :=
        SystemState.updateTcb_preserves_objects_invExt _ _ _ h4Inv
      have h6Inv := SystemState.updateTcb_preserves_objects_invExt _ vtid.val
        (fun t => { t with threadState := .Inactive }) h5Inv
      generalize hS6 : (Lifecycle.Suspend.clearPendingStateValid
          (descheduleAt s2 vtid.val (placedCoreOf? st vtid.val)) vtid).updateTcb vtid.val
          (fun t => { t with threadState := .Inactive }) = s6 at h h6Inv
      have hR := releaseRemoveThread_stepCovers (otherCore e) s6 vtid.val h6Inv
      have h6rInv := hR.2
      have h6bInv := SystemState.cancelYieldTo_preserves_objects_invExt _ vtid.val h6rInv
      have k6 : savedRegsKeptExcept (fun _ => False) s2 s6 := by
        rw [← hS6]
        exact ((savedRegsKeptExcept.of_runLinks (by
          unfold descheduleAt
          split
          · exact removeRunnableOnCore_objectsAgreeOffRunLinks _ _ _
          · exact .refl _)).trans
          (show savedRegsKeptExcept _ (descheduleAt s2 vtid.val (placedCoreOf? st vtid.val))
            (Lifecycle.Suspend.clearPendingStateValid
              (descheduleAt s2 vtid.val (placedCoreOf? st vtid.val)) vtid) from
            .updateTcb _ vtid.val _ h4Inv (fun _ => rfl))).trans
          (.updateTcb _ vtid.val (fun t => { t with threadState := .Inactive }) h5Inv (fun _ => rfl))
      have k : savedRegsKeptExcept (fun _ => False) s2
          (cancelYieldTo (Lifecycle.Suspend.releaseRemoveThread s6 vtid.val) vtid.val) :=
        (k6.trans (.of_releaseLinks (Lifecycle.Suspend.releaseRemoveThread_agree s6 vtid.val))).trans
          (cancelYieldTo_savedRegsKeptExcept _ vtid.val h6rInv)
      have hK6 : currentKeptOnCore e s2 s6 := by
        rw [← hS6]
        exact (currentKeptOnCore.of_stepCovers fun e' =>
          descheduleAt_stepCovers e' s2 vtid.val (placedCoreOf? st vtid.val)).trans
          (.of_eq (by
            rw [SystemState.updateTcb_scheduler]
            unfold Lifecycle.Suspend.clearPendingStateValid Lifecycle.Suspend.clearPendingState
            rw [SystemState.updateTcb_scheduler]))
      have hK : currentKeptOnCore e st
          (cancelYieldTo (Lifecycle.Suspend.releaseRemoveThread s6 vtid.val) vtid.val) :=
        ((hK1.trans hK6).trans (.of_stepCovers fun e' =>
          (releaseRemoveThread_stepCovers e' s6 vtid.val h6Inv).1)).trans
          (.of_eq (by rw [SystemState.cancelYieldTo_scheduler]))
      have hB6 : s6.machine.regsOnCore e = s2.machine.regsOnCore e := by
        rw [← hS6]
        refine Eq.trans ?_ ((descheduleAt_stepCovers (otherCore e) s2 vtid.val
          (placedCoreOf? st vtid.val)).banksKept e (ne_otherCore e))
        rw [SystemState.updateTcb_machine]
        unfold Lifecycle.Suspend.clearPendingStateValid Lifecycle.Suspend.clearPendingState
        rw [SystemState.updateTcb_machine]
      have hBk : (cancelYieldTo (Lifecycle.Suspend.releaseRemoveThread s6 vtid.val)
          vtid.val).machine.regsOnCore e = st.machine.regsOnCore e := by
        rw [SystemState.cancelYieldTo_machine]
        exact ((hR.1.banksKept e (ne_otherCore e)).trans hB6).trans hB1
      exact ⟨_, fun e' => (hW1 e').trans (.of_kept k (fun _ h => h.elim)), hK, hBk, h6bInv,
        (@Lifecycle.Suspend.suspendRescheduleOnCore_state_dichotomy _ _ _ _ _ _ _) h⟩
  · cases h

/-- WS-ZA ZA6.25: **the suspend writes no saved register but a blocked victim's
and its scheduling point's**: its prefix (`suspendThreadOnCore_schedPointPrefix`),
then the scheduling point's save of the core's current thread at the entry. -/
theorem suspendThreadOnCore_savedRegsWrittenFree {e : CoreId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt) (hU : currentsUnique st) (hN : st.currentNotResidentElsewhere)
    (hB : blockedCurrentNowhere st) (hBN : st.blockedNotResident)
    (h : Lifecycle.Suspend.suspendThreadOnCore st vtid e = .ok (st', sgi?)) :
    savedRegsWrittenFree e st st st' := by
  obtain ⟨_, P⟩ := suspendThreadOnCore_schedPointPrefix hInv hB hBN h
  exact P.writtenFree (offCoreFree_of_currentOn hU hN)

/-- Retiring a thread's pending fault writes that thread's saved registers
alone. -/
theorem retirePendingFaultForResume_savedRegs_ne {st : SystemState} {tid t : SeLe4n.ThreadId}
    (hInv : st.objects.invExt) (hNe : t ≠ tid) :
    (retirePendingFaultForResume st tid).savedRegs t = st.savedRegs t := by
  unfold retirePendingFaultForResume
  split
  · split
    · split
      · unfold discardPendingFault; exact savedRegs_updateTcb_ne hInv hNe
      · unfold applyFaultRestart; exact savedRegs_updateTcb_ne hInv hNe
    · rfl
  · rfl

/-- **The restart writes the saved registers of no thread another core holds.**
On an `Inactive` target it is the resume (`tcbResume_savedRegsKeptOffCore`); on
a target that is not stopped it writes nothing.  On a target blocked in an IPC
it is the suspend, the fault retire and the resume, so two scheduling points
on the executing core: the suspend's may switch in a thread that another core
holds resident, which the resume's then saves.  That save writes back the
context the switch restored into the bank, so it changes no saved register
(`currentFreeOrMatched`); every other write is of a thread free at the entry's
start, the target among them, since a blocked thread no core runs or holds
(`offCoreFree_of_blocked`). -/
theorem tcbRestart_savedRegsKeptOffCore {e : CoreId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt) (hR : st.runQueueRefined) (hD : st.currentDequeuedUnique)
    (hU : currentsUnique st) (hN : st.currentNotResidentElsewhere)
    (hB : blockedCurrentNowhere st) (hBN : st.blockedNotResident)
    (h : Lifecycle.Suspend.restartThreadOnCore st vtid e = .ok (st', sgi?)) :
    savedRegsKeptOffCore e st st' := by
  unfold Lifecycle.Suspend.restartThreadOnCore at h
  split at h
  · cases h
  · rename_i tcb hT
    split at h
    · exact tcbResume_savedRegsKeptOffCore hInv hR hD hN h
    · split at h
      · rename_i hBlk
        split at h
        · cases h
        · rename_i st1 sgi1 hSus
          have hS : tcb.ipcState ≠ .ready := by simpa [bne_iff_ne] using hBlk
          have hVF : offCoreFree e st vtid.val := offCoreFree_of_blocked hB hBN hT hS
          obtain ⟨_, P⟩ := suspendThreadOnCore_schedPointPrefix hInv hB hBN hSus
          have C1 := suspendThreadOnCore_stepCovers st st1 vtid e _ hInv hSus
          have hQ0 : currentFreeOrMatched e st st := fun t ht =>
            .inl (offCoreFree_of_currentOn hU hN t ht)
          have W2 : savedRegsWrittenFree e st st1 (retirePendingFaultForResume st1 vtid.val) :=
            fun t => by
              by_cases hNe : t = vtid.val
              · rw [hNe]; exact .inr hVF
              · exact .inl (retirePendingFaultForResume_savedRegs_ne C1.2 hNe)
          have hSch := retirePendingFaultForResume_scheduler_eq st1 vtid.val
          have hMach := retirePendingFaultForResume_machine st1 vtid.val
          have Q2 : currentFreeOrMatched e st (retirePendingFaultForResume st1 vtid.val) :=
            (P.currentFreeOrMatched hQ0).of_frame (fun t ht => by rw [hSch] at ht; exact ht)
              (by rw [hMach]) W2
          have hInv2 := retirePendingFaultForResume_preserves_objects_invExt st1 vtid.val C1.2
          obtain ⟨_, P2⟩ := resumeThreadOnCore_schedPointPrefix (base := st) hInv2 h
          have C3 := (resumeThreadOnCore_stepCovers _ st' vtid e sgi? hInv2 h).1
          exact ((P.writtenFree_of_freeOrMatched hQ0).trans
            (W2.trans (P2.writtenFree_of_freeOrMatched Q2))).census
            (currentKeptOffCore_trans (currentKeptOffCore_trans C1.1.currentKept
              (currentKeptOffCore_of_eq fun _ _ => by rw [hSch])) C3.currentKept)
            (residentKeptOffCore_trans (residentKeptOffCore_trans C1.1.residentKept
              (residentKeptOffCore_of_eq (by rw [hMach]))) C3.residentKept)
      · cases h
        exact savedRegsKeptOffCore_refl e st

/-! ### The space change -/

/-- The thread-slot store keeps the scheduler. -/
theorem storeTcbWith_scheduler (st : SystemState) (id : SeLe4n.ObjId) (f : TCB → TCB) :
    (st.storeTcbWith id f).scheduler = st.scheduler := by
  unfold SystemState.storeTcbWith
  split
  · split
    · rfl
    · split
      · rename_i h; exact storeObject_scheduler_eq _ _ _ _ h
      · rfl
  · rfl

/-- A thread slot's copy keeps the scheduler. -/
theorem threadSlotCopied_scheduler (st : SystemState) (tid : SeLe4n.ThreadId) (slot : SeLe4n.Slot)
    (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (rights : AccessRightSet) (data : UInt64) :
    (threadSlotCopied st tid slot srcCNode srcSlot rights data).scheduler = st.scheduler := by
  rcases threadSlotCopied_cases st tid slot srcCNode srcSlot rights data with ⟨-, e⟩ | ⟨cap, -, e⟩ <;>
    rw [e] <;>
    simp [threadSlotCleared, storeTcbWith_scheduler, SystemState.updateTcb_scheduler]

/-- **A thread slot's copy writes no saved register**: the thread's own slot
cells and every derivation link, nothing else. -/
theorem threadSlotCopied_savedRegsKeptExcept {W : SeLe4n.ThreadId → Prop} {st : SystemState}
    {tid : SeLe4n.ThreadId} {t : TCB} (hInv : st.objects.invExt) (hT : st.getTcb? tid = some t)
    (slot : SeLe4n.Slot) (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (rights : AccessRightSet) (data : UInt64) :
    savedRegsKeptExcept W st (threadSlotCopied st tid slot srcCNode srcSlot rights data) := by
  obtain ⟨hO, t', hT', hw⟩ := threadSlotCopied_frame hInv hT slot srcCNode srcSlot rights data
  refine savedRegsKeptExcept.of_slotsTcb fun k => ?_
  by_cases hk : k = tid.toObjId
  · subst hk
    refine .inr (.inr ⟨t, t', (SystemState.getTcb?_eq_some_iff _ _ _).mp hT,
      (SystemState.getTcb?_eq_some_iff _ _ _).mp hT', ?_⟩)
    have := TCB.proj_eq_of_withoutLinks_eq TCB.registerContext hw
    revert this
    split <;> exact id
  · rcases hO k hk with e | ⟨_, _, ha, hb, _⟩ | ⟨x, y, ha, hb, hw'⟩
    · exact .inl e
    · exact .inr (.inl ⟨fun x hx => (by rw [ha] at hx; cases hx), fun x hx => (by rw [hb] at hx; cases hx)⟩)
    · exact .inr (.inr ⟨x, y, ha, hb, TCB.proj_eq_of_withoutLinks_eq TCB.registerContext hw'⟩)

/-- WS-ZA ZA6.25: **a thread slot set writes the saved registers only of a
thread its retire removes**, which no core holds (`retireFinalObject_savedRegs`);
the slot set keeps the scheduler and the machine. -/
theorem threadSlotSet_savedRegs {e ec : CoreId} {st : SystemState} {tid : SeLe4n.ThreadId}
    {t : TCB} (hInv : st.objects.invExt) (hT : st.getTcb? tid = some t) (slot : SeLe4n.Slot)
    (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (rights : AccessRightSet) (data : UInt64) (u : SeLe4n.ThreadId) :
    (threadSlotSet ec st tid slot srcCNode srcSlot rights data).savedRegs u = st.savedRegs u ∨
      offCoreFree e st u := by
  unfold threadSlotSet
  have hI := (threadSlotCopied_tcb hInv hT slot srcCNode srcSlot rights data).2
  have k := threadSlotCopied_savedRegsKeptExcept (W := fun _ => False) hInv hT slot srcCNode srcSlot
    rights data u id
  rcases retireFinalObject_savedRegs e ec (slotRetireTarget st tid.toObjId slot)
      (recorderFor st (slotRetireTarget st tid.toObjId slot) tid.toObjId slot) _ hI u with r | r
  · exact .inl (r.trans k)
  · refine .inr fun d hd => ?_
    have := r d hd
    rwa [threadSlotCopied_scheduler, threadSlotCopied_machine] at this

/-- A thread slot set keeps the scheduler and the machine. -/
theorem threadSlotSet_scheduler_machine (ec : CoreId) (st : SystemState) (tid : SeLe4n.ThreadId)
    (slot : SeLe4n.Slot) (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (rights : AccessRightSet) (data : UInt64) :
    (threadSlotSet ec st tid slot srcCNode srcSlot rights data).scheduler = st.scheduler ∧
      (threadSlotSet ec st tid slot srcCNode srcSlot rights data).machine = st.machine := by
  unfold threadSlotSet
  obtain ⟨-, hs, hm⟩ := retireFinalObject_fields ec (slotRetireTarget st tid.toObjId slot)
    (recorderFor st (slotRetireTarget st tid.toObjId slot) tid.toObjId slot)
    (threadSlotCopied st tid slot srcCNode srcSlot rights data)
  exact ⟨hs.trans (threadSlotCopied_scheduler _ _ _ _ _ _ _),
    hm.trans (threadSlotCopied_machine _ _ _ _ _ _ _)⟩

/-- A buffer-address write changes no thread's saved registers. -/
theorem savedRegs_updateTcb_ipcBuffer {st : SystemState} (hInv : st.objects.invExt)
    (tid : SeLe4n.ThreadId) (addr : SeLe4n.VAddr) (u : SeLe4n.ThreadId) :
    (st.updateTcb tid (fun t => { t with ipcBuffer := addr })).savedRegs u = st.savedRegs u := by
  by_cases h : u = tid
  · subst h
    unfold SystemState.savedRegs
    rw [SystemState.updateTcb_getTcb?_self _ _ _ hInv]
    cases st.getTcb? u <;> rfl
  · exact savedRegs_updateTcb_ne hInv h

/-- WS-SX SX6.6: **a buffer change writes the saved registers of no thread
another core holds**: the buffer slot's set writes only a thread its retire
removes (`threadSlotSet_savedRegs`), the address write none, and neither moves
the scheduler or the machine. -/
theorem setIPCBufferOp_savedRegsKeptOffCore {e ec : CoreId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {callerTid : SeLe4n.ThreadId} {bufferCap? : Option SeLe4n.CPtr}
    {addr : SeLe4n.VAddr} (hInv : st.objects.invExt)
    (h : Architecture.IpcBufferValidation.setIPCBufferOp ec st vtid callerTid bufferCap? addr
      = .ok st') : savedRegsKeptOffCore e st st' := by
  obtain ⟨c, s, t, hT, -, rfl⟩ := Architecture.IpcBufferValidation.setIPCBufferOp_ok_perform h
  intro d hd u hu
  obtain ⟨hs, hm⟩ := threadSlotSet_scheduler_machine ec st vtid.val TCB.ipcBufferSlot
    (Architecture.IpcBufferValidation.ipcBufferSourceCNode vtid.val c addr)
    (Architecture.IpcBufferValidation.ipcBufferSourceSlot s addr)
    Architecture.IpcBufferValidation.ipcBufferSlotRights 0
  have hI1 := (threadSlotCopied_tcb hInv hT TCB.ipcBufferSlot
    (Architecture.IpcBufferValidation.ipcBufferSourceCNode vtid.val c addr)
    (Architecture.IpcBufferValidation.ipcBufferSourceSlot s addr)
    Architecture.IpcBufferValidation.ipcBufferSlotRights 0).2
  have hI2 := (retireFinalObject_frame ec (slotRetireTarget st vtid.val.toObjId TCB.ipcBufferSlot)
    (recorderFor st (slotRetireTarget st vtid.val.toObjId TCB.ipcBufferSlot) vtid.val.toObjId
      TCB.ipcBufferSlot) _ hI1).1
  unfold Architecture.IpcBufferValidation.setIPCBufferPerform at hu ⊢
  rw [SystemState.updateTcb_scheduler, SystemState.updateTcb_machine, hs, hm] at hu
  rw [savedRegs_updateTcb_ipcBuffer (by unfold threadSlotSet; exact hI2)]
  rcases threadSlotSet_savedRegs (e := e) (ec := ec) hInv hT TCB.ipcBufferSlot
      (Architecture.IpcBufferValidation.ipcBufferSourceCNode vtid.val c addr)
      (Architecture.IpcBufferValidation.ipcBufferSourceSlot s addr)
      Architecture.IpcBufferValidation.ipcBufferSlotRights 0 u with r | r
  · exact r
  · exfalso
    rcases hu with x | x
    · exact (r d hd).1 x
    · exact (r d hd).2 x

/-- WS-ZA ZA6.25: **a space change writes the saved registers only of threads no
core holds after it**: each slot set writes only a thread its retire removes,
and neither moves the scheduler or the machine. -/
theorem copyThreadSpaces_savedRegs {e ec : CoreId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr} (hInv : st.objects.invExt)
    (h : copyThreadSpaces ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') (u : SeLe4n.ThreadId) :
    st'.savedRegs u = st.savedRegs u ∨ offCoreFree e st' u := by
  obtain ⟨tcb, t1, t2, hT, -, -, -, hT1, hI1, hT2, hI2, rfl⟩ := copyThreadSpaces_ok_steps hInv h
  obtain ⟨hs1, hm1⟩ := threadSlotSet_scheduler_machine ec st vtid.val TCB.cspaceRootSlot
    cnSrc.cnode cnSrc.slot TCB.cspaceRootRights cnData
  obtain ⟨hs2, hm2⟩ := threadSlotSet_scheduler_machine ec
    (threadSlotSet ec st vtid.val TCB.cspaceRootSlot cnSrc.cnode cnSrc.slot TCB.cspaceRootRights cnData)
    vtid.val TCB.vspaceRootSlot vrSrc.cnode vrSrc.slot TCB.vspaceRootRights 0
  obtain ⟨hs3, hm3⟩ := threadSlotSet_scheduler_machine ec
    (threadSlotSet ec (threadSlotSet ec st vtid.val TCB.cspaceRootSlot cnSrc.cnode cnSrc.slot
      TCB.cspaceRootRights cnData) vtid.val TCB.vspaceRootSlot vrSrc.cnode vrSrc.slot
      TCB.vspaceRootRights 0)
    vtid.val TCB.faultHandlerSlot fhSrc.cnode fhSrc.slot TCB.faultHandlerRights 0
  rcases threadSlotSet_savedRegs (e := e) (ec := ec) hI2 hT2 TCB.faultHandlerSlot fhSrc.cnode
      fhSrc.slot TCB.faultHandlerRights 0 u with r3 | r3
  · rcases threadSlotSet_savedRegs (e := e) (ec := ec) hI1 hT1 TCB.vspaceRootSlot vrSrc.cnode
        vrSrc.slot TCB.vspaceRootRights 0 u with r2 | r2
    · rcases threadSlotSet_savedRegs (e := e) (ec := ec) hInv hT TCB.cspaceRootSlot cnSrc.cnode
          cnSrc.slot TCB.cspaceRootRights cnData u with r1 | r1
      · exact .inl (r3.trans (r2.trans r1))
      · right; unfold offCoreFree at r1 ⊢; rw [hs3, hm3, hs2, hm2, hs1, hm1]; exact r1
    · right; unfold offCoreFree at r2 ⊢; rw [hs3, hm3, hs2, hm2]; exact r2
  · right; unfold offCoreFree at r3 ⊢; rw [hs3, hm3]; exact r3

/-- WS-ZA ZA6.25: **the space change through the zombie delete writes the saved
registers of no thread another core holds**: the zombie passes are a delete
chain (`finaliseCensusChain`), and the plain space change writes only threads no
core holds after it (`copyThreadSpaces_savedRegs`). -/
theorem copyThreadSpacesZombie_savedRegsKeptOffCore {e ec : CoreId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr} (B : FinaliseCensusBase st)
    (hB : finalisingDeleteBundle st) (h : copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    savedRegsKeptOffCore e st st' := by
  rcases copyThreadSpacesZombie_cases h with h1 | ⟨n, s, hR, rfl | h2⟩
  · intro d hd t ht
    rcases copyThreadSpaces_savedRegs (e := e) B.objInv h1 t with w | w
    · exact w
    · exfalso
      rcases ht with x | x
      · exact (w d hd).1 x
      · exact (w d hd).2 x
  · exact (hR.chain.closed (finaliseCensusChain e st) (fun _ _ _ hQ hD => hQ.delete B hD)
      (fun d _ hQ => hQ.finalise B d) (.start hB)).2.2
  · have Q := hR.chain.closed (finaliseCensusChain e st) (fun _ _ _ hQ hD => hQ.delete B hD)
      (fun d _ hQ => hQ.finalise B d) (.start hB)
    have C := (copyThreadSpaces_stepCovers e ec s st' vtid cnSrc vrSrc cnData fhSrc Q.1.2.1.2.1
      Q.1.2.1.1 Q.1.2.2 h2).1
    exact savedRegsKeptOffCore_extend Q.2.2 C (stepCovers_trans Q.1.1 C)
      (fun t => (copyThreadSpaces_savedRegs (e := e) Q.1.2.1.2.1 h2 t).imp_right .inr)

/-- WS-ZA ZA6.32: **`seL4_IRQControl_Get` keeps every saved context**: the
line's state writes no object, then a capability insert and its derivation
edge. -/
theorem irqControlGet_savedRegsKept {control dst : CSpaceAddr} {line : Nat}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : irqControlGet control dst line st = .ok ((), st')) : savedRegsKept st st' := by
  obtain ⟨-, stI, hI, rfl⟩ := irqControlGet_ok h
  have h0 : (Architecture.setIrqLineSignal st line true).objects.invExt := hInv
  exact ((savedRegsKept.of_objects_eq rfl).trans (savedRegsKept.cspaceInsertSlot h0 hI)).trans
    (savedRegsKept.cdtAddChild stI control dst .mint
      (cspaceInsertSlot_preserves_objects_invExt _ _ _ _ h0 hI))

/-- WS-ZA ZA6.32: **`seL4_IRQHandler_SetNotification` writes the saved
registers of no thread another core holds**: the node slot's finalising delete
is a delete chain (`finaliseCensusChain`), and the copy after it keeps every
saved context; a thread another core holds at the end was held at the start,
so it has a context there that both steps keep. -/
theorem irqHandlerSetNotification_savedRegsKeptOffCore {e ec : CoreId} {line : Nat}
    {src : CSpaceAddr} {st st' : SystemState} (B : FinaliseCensusBase st)
    (hB : finalisingDeleteBundle st) (hD0 : st.currentDequeuedUnique)
    (hRT : st.residentsHaveTcbs) (hCK : currentKeptOffCore e st st')
    (hRK : residentKeptOffCore e st st')
    (h : irqHandlerSetNotification ec line src st = .ok ((), st')) :
    savedRegsKeptOffCore e st st' := by
  obtain ⟨-, st1, -, -, -, hZ, hC⟩ := irqHandlerSetNotification_ok hB.1.2.1 h
  have Q := cspaceDeleteSlotZombie_closed (finaliseCensusChain e st)
    (fun _ _ _ hQ hD => hQ.delete B hD) (fun d _ hQ => hQ.finalise B d) (.start hB) hZ
  have hInv1 : st1.objects.invExt := (cspaceDeleteSlotZombie_stepCovers e ec _ st st1 hB hZ).2
  have C : stepCovers e st1 st' :=
    ((cspaceCopy_keyFrame _ _ _ _ _ hInv1 hC).stepCoversInv
      (hRes := by rw [cspaceCopy_machine_eq hC])
      (hBank := banksKeptOffCore_of_eq (by rw [cspaceCopy_machine_eq hC]))).1
  have hK : savedRegsKept st1 st' := by
    obtain ⟨_, st2, -, -, hIns, -, rfl⟩ := cspaceCopy_ok_decompose hC
    have i2 := cspaceInsertSlot_preserves_objects_invExt _ _ _ _ hInv1 hIns
    exact ((savedRegsKept.cspaceInsertSlot hInv1 hIns).trans
      (savedRegsKept.cdtAddChild st2 src _ .copy i2)).trans
      (untypedSourceSetFull_of (P := savedRegsKept _) (.refl _) fun idx =>
        savedRegsKept.setCapFreeIndex _ src idx (cdtRecord_keyFrame st2 src _ .copy i2).2.2)
  intro d hd t ht
  have hT : (st.getTcb? t).isSome := by
    rcases ht with x | x
    · obtain ⟨y, hy, -⟩ := hD0.currentActive d t (hCK d hd t x)
      rw [hy]; rfl
    · exact hRT d t (hRK d hd t x)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hT
  have hS : st.savedRegs t = some x.registerContext := by
    unfold SystemState.savedRegs; rw [hx]; rfl
  have e1 := Q.2.2 d hd t (ht.imp (C.currentKept d hd t) (C.residentKept d hd t))
  rw [hS] at e1 ⊢
  exact hK t _ e1

/-! ### Over the dispatch -/

/-- WS-SX SX53.2 part 3: **`seL4_ARM_ASIDPool_Assign` keeps every saved
context**: it rewrites one VSpace root, never a thread. -/
theorem asidPoolAssignFromCap_savedRegsKept {tid : SeLe4n.ThreadId} {pool : SeLe4n.ObjId}
    {root? : Option SeLe4n.CPtr} {st st' : SystemState} (hInv : st.objects.invExt)
    (h : asidPoolAssignFromCap tid pool root? st = .ok ((), st')) : savedRegsKept st st' := by
  obtain ⟨_, _, _, _, _, hA⟩ := asidPoolAssignFromCap_ok h
  exact savedRegsKept.of_addressSpaceOnlyWrite
    (Architecture.asidPoolAssign_addressSpaceOnlyWrite hInv hA).1

/-- WS-SX SX53.2 part 6: **`seL4_ARM_ASIDControl_MakePool` keeps every saved
context**: (part 8) its carve of the pool object is a retype window's, whose
every carve keeps them (`untypedRetypeObject_savedRegsKept`), and the table
write touches no thread. -/
theorem asidControlMakePoolFromCap_savedRegsKept {tid : SeLe4n.ThreadId}
    {untyped? root? : Option SeLe4n.CPtr}
    {args? : Except KernelError Architecture.SyscallArgDecode.AsidControlMakePoolArgs}
    {st st' : SystemState} (hInv : st.objects.invExt) (hReady : st.retypeReady)
    (h : asidControlMakePoolFromCap tid untyped? root? args? st = .ok ((), st')) :
    savedRegsKept st st' := by
  obtain ⟨_, _, _, parent, _, -, -, -, -, hA⟩ := asidControlMakePoolFromCap_ok h
  obtain ⟨s, k, oid, hS, rfl⟩ := Architecture.asidControlMakePool_chain hReady hA
  exact (hS.rel (P := fun s => s.objects.invExt) savedRegsKept.refl (fun h1 h2 => h1.trans h2)
    (fun hP hF hC => untypedRetypeObject_preserves_objects_invExt hP hF hC)
    (fun hP hF hC => untypedRetypeObject_savedRegsKept hP hF hC)
    (fun {s} _ _ => savedRegsKept.refl s) hInv).trans (savedRegsKept.of_objects_eq rfl)

/-- WS-ZA ZA6.25: **the capability-only dispatch writes the saved registers of
no thread another core holds**, every arm.  The final delete and revoke write
only threads free at the entry's start or released from every core
(`cspaceDeleteSlotZombie_savedRegsKeptOffCore`,
`cspaceRevokeCdtFinalising_savedRegsKeptOffCore`), and so does the space change
(`copyThreadSpacesZombie_savedRegsKeptOffCore`); the resume's fault retire
writes a thread no core runs or holds (`tcbResume_savedRegsKeptOffCore`); the
unbind, the Consumed invocation, the suspend and the priority arms write the
caller, a blocked victim or their scheduling point's outgoing thread, each free
at the entry's start (`*_savedRegsWrittenFree`, read through
`savedRegsWrittenFree.census`); the service query writes the caller alone; and
every other arm keeps every saved context (`savedRegsKept`,
`*_savedRegsKeptExcept`).  The coverage relation's frames are the step's
(`stepCovers.currentKept`, `stepCovers.residentKept`). -/
theorem dispatchCapabilityOnly_savedRegsKeptOffCore {decoded : SyscallDecodeResult}
    {cap : Capability} {tid : SeLe4n.ThreadId} {ec : CoreId} {k : Kernel Unit}
    {st st' : SystemState} (P : SyscallArmPremises st ec tid) (hRT : st.residentsHaveTcbs)
    (hN : st.currentNotResidentElsewhere) (hB : finalisingDeleteBundle st)
    (hBNR : st.blockedNotResident) (hYA : st.yieldLinksAgree) (hYN : st.yieldLinkedNotResident)
    (hK : dispatchCapabilityOnly decoded cap tid ec = some k) (h : k st = .ok ((), st'))
    (hCK : currentKeptOffCore ec st st') (hRK : residentKeptOffCore ec st st') :
    savedRegsKeptOffCore ec st st' := by
  have hInv := P.objInv
  have hU := currentsUnique_of_dequeuedUnique P.dequeued
  have B : FinaliseCensusBase st :=
    ⟨P.objInv, P.refined, P.toEntryPremises.blocked, hBNR, hYA, hYN⟩
  have hF : savedRegsKept st st' → savedRegsKeptOffCore ec st st' := fun hS =>
    savedRegsKeptOffCore_of_savedRegsKept hS P.dequeued hRT hCK hRK
  have hW : savedRegsWrittenFree ec st st st' → savedRegsKeptOffCore ec st st' := fun w =>
    w.census hCK hRK
  have hX : savedRegsKeptExcept (fun _ => False) st st' → savedRegsKeptOffCore ec st st' := fun x =>
    hW (.of_kept x (fun _ h => h.elim))
  have hSN : ∀ {line : Nat} {src : CSpaceAddr},
      irqHandlerSetNotification ec line src st = .ok ((), st') →
      savedRegsKeptOffCore ec st st' := fun h' =>
    irqHandlerSetNotification_savedRegsKeptOffCore B hB P.dequeued hRT hCK hRK h'
  clear hCK hRK
  unfold dispatchCapabilityOnly at hK
  cases hId : decoded.syscallId <;> rw [hId] at hK <;> simp only [Option.some.injEq,
    reduceCtorEq] at hK
  all_goals subst hK
  all_goals cases hT : cap.target <;> rw [hT] at h <;> dsimp only at h
  all_goals first | (cases h; done) | skip
  all_goals try unfold serviceEndpointArm at h
  all_goals try unfold tcbBindNotificationArm at h
  all_goals (repeat' split at h)
  all_goals first | (cases h; done) | skip
  all_goals try (dsimp only at h; repeat' split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | exact cspaceDeleteSlotZombie_savedRegsKeptOffCore B hB h
    | exact cspaceRevokeCdtFinalising_savedRegsKeptOffCore B hB h
    | exact hF (mintReplyCapWithCdt_savedRegsKept hInv h)
    | exact hF (untypedRetypeFromCap_savedRegsKept hInv P.ready h)
    | exact hF (vspaceMapOrRemapFromFrameCap_savedRegsKept hInv h)
    | exact hF (vspaceUnmapFrameCap_savedRegsKept hInv h)
    | exact hF (vspaceUnifyInstructionPage_savedRegsKept h)
    | exact hF (pageTableMap_savedRegsKept hInv h)
    | exact hF (asidPoolAssignFromCap_savedRegsKept hInv h)
    | exact hF (asidControlMakePoolFromCap_savedRegsKept hInv P.ready h)
    | exact hF (pageTableUnmap_savedRegsKept hInv h)
    | exact hF (irqHandlerAck_savedRegsKept h)
    | exact cspaceDeleteSlotZombie_savedRegsKeptOffCore B hB (irqHandlerClear_ok h).2
    | exact hF (irqControlGet_savedRegsKept hInv
        (irqControlGetFromCap_ok _ _ _ _ _ _ h).choose_spec.choose_spec.choose_spec.2.2.2)
    | exact hSN (irqHandlerSetNotificationFromCap_ok _ _ _ _ _ _ h).choose_spec.choose_spec.2
    | exact hF (revokeServiceByRecordedRegistration_savedRegsKept hInv h)
    | exact hX (schedControlConfigure_savedRegsKeptExcept hInv h)
    | exact hX (schedContextBind_savedRegsKeptExcept hInv h)
    | exact hF (savedRegsKept.of_unchangedOrNoTcb fun oid =>
        (schedContextBindNotification_slots hInv h oid).imp id (·.1))
    | exact hX (bindNotification_savedRegsKeptExcept hInv h)
    | exact hX (schedContextUnbindNotificationObject_savedRegsKeptExcept hInv h)
    | (cases h; rename_i hS
       first
        | (rw [lookupServiceByRecordedRegistration_preserves_state _ _ _ _ hS]
           exact writeCallReturnWord_savedRegsKeptOffCore _ hInv P.current hU hN)
        | exact hX (schedContextUnbindAllOnCore_savedRegsKeptExcept hInv hS)
        | exact hX (schedContextUnbindThreadObjectOnCore_savedRegsKeptExcept hInv hS)
        | exact hW (schedContextConsumedOnCore_savedRegsWrittenFree hInv hU hN hS)
        | exact hW (schedContextYieldToOnCore_savedRegsWrittenFree hInv hU hN hYA hYN hS)
        | exact hX (unbindNotification_savedRegsKeptExcept hInv hS)
        | exact hW (suspendThreadOnCore_savedRegsWrittenFree hInv hU hN P.toEntryPremises.blocked
            hBNR hS)
        | exact tcbRestart_savedRegsKeptOffCore hInv P.refined P.dequeued hU hN P.toEntryPremises.blocked
            hBNR hS
        | exact hW (setPriorityOnCore_savedRegsWrittenFree hInv hU hN hS)
        | exact hW (setMCPriorityOnCore_savedRegsWrittenFree hInv hU hN hS)
        | exact hX (setThreadCpuAffinityWithMigration_savedRegsKeptExcept hInv hS)
        | exact setIPCBufferOp_savedRegsKeptOffCore hInv hS
        | exact copyThreadSpacesZombie_savedRegsKeptOffCore B hB hS)
