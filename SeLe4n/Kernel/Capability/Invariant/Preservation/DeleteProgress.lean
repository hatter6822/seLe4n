-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Capability.Invariant.Preservation.ZombieTermination
import SeLe4n.Kernel.IPC.Invariant.DeleteReachability
import SeLe4n.Kernel.IPC.Invariant.FinalisedThreadsKept

/-!
# The delete loop's restarts end

WS-SX SX53.3 part 2.  A delete or a revocation the loop stops at a preemption
point (`deleteLoopK`, seL4's `preemptionPoint`) answers `.restarts`, its writes
committed, and its caller runs it again.  This module proves that the restarts
end, as l4v proves for `rec_del`: every stopped run leaves a state strictly lower
than the one it started from in a well-founded order (`deleteMeasureLt`), so no
thread can livelock in its own delete.

* The measure is lexicographic: first the slots holding a capability
  (`occupiedSlots`), then the threads not yet finalised (`unfinalisedThreads`).
* A unit that deletes a slot empties one occupied slot and fills none
  (`SlotsShrink`), so the first part falls.  A thread's finalisation writes no
  slot and keeps every finalised thread finalised (`finaliseThread_keepsFinalised`),
  and the loop goes down past the thread only once it is finalised, so the
  second part falls with the first unchanged.  The units that write nothing (an
  exhausted pass, a revoked child already gone) run only once a lower state has
  been reached (`deleteLoopK_progress`).
* So a stopped run, which has run at least one unit, leaves a lower state
  (`deleteLoop_stops_lower`, `zombieDeleteRun_stops_lower`,
  `cspaceRevokePerformAt_stops_lower`), and the order is well-founded
  (`deleteMeasureLt_wellFounded`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- §1  The store's keys, each once
-- ============================================================================

/-- **The store's keys are each listed once**: no two occupied entries of its
table share a key (`noDupKeys`). -/
theorem objectKeys_nodup {st : SystemState} (hInv : st.objects.invExt) :
    (objectKeys st).Nodup := by
  unfold objectKeys
  apply List.pairwise_filterMap.2
  apply List.pairwise_iff_getElem.2
  intro i j hi hj hij b hb b' hb' e
  subst e
  have hiC : i < st.objects.capacity := by
    rw [← st.objects.hSlotsLen]; simpa using hi
  have hjC : j < st.objects.capacity := by
    rw [← st.objects.hSlotsLen]; simpa using hj
  rw [Array.getElem_toList] at hb hb'
  cases hI : st.objects.slots[i] with
  | none => rw [hI] at hb; cases hb
  | some ei =>
    cases hJ : st.objects.slots[j] with
    | none => rw [hJ] at hb'; cases hb'
    | some ej =>
      rw [hI] at hb; rw [hJ] at hb'
      simp only [Option.map_some, Option.some.injEq] at hb hb'
      have := hInv.2.2.1 i j hiC hjC ei ej hI hJ (by rw [hb, hb']; exact beq_self_eq_true _)
      omega

-- ============================================================================
-- §2  The measure
-- ============================================================================

/-- **The slots holding a capability**, each once: every slot of every object
in the store below its slot count (`zombieObjectSlots`) that holds one. -/
noncomputable def occupiedSlots (st : SystemState) : List SlotRef :=
  (objectKeys st).flatMap fun x =>
    ((List.range (zombieObjectSlots st x)).filter fun k =>
      (st.slotCapAt ⟨x, SeLe4n.Slot.ofNat k⟩).isSome).map
        fun k => (⟨x, SeLe4n.Slot.ofNat k⟩ : SlotRef)

/-- A slot is listed exactly when it holds a capability. -/
theorem mem_occupiedSlots {st : SystemState} {r : SlotRef} :
    r ∈ occupiedSlots st ↔ st.slotCapAt r ≠ none := by
  unfold occupiedSlots
  constructor
  · intro h
    obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    have := (List.mem_filter.1 hk).2
    simpa [Option.isSome_iff_ne_none] using this
  · intro h
    obtain ⟨x, i⟩ := r
    have hB := zombieObjectSlots_bound st x i h
    have hO : ∃ o, st.getObject? x = some o := by
      unfold SystemState.slotCapAt at h
      cases hO : st.getObject? x with
      | none => rw [hO] at h; exact absurd rfl h
      | some o => exact ⟨o, rfl⟩
    obtain ⟨o, hO⟩ := hO
    refine List.mem_flatMap.2 ⟨x, mem_objectKeys hO, List.mem_map.2 ⟨i.toNat, ?_, rfl⟩⟩
    refine List.mem_filter.2 ⟨List.mem_range.2 hB, ?_⟩
    simpa [Option.isSome_iff_ne_none] using h

/-- Each slot holding a capability is listed once. -/
theorem occupiedSlots_nodup {st : SystemState} (hInv : st.objects.invExt) :
    (occupiedSlots st).Nodup := by
  unfold occupiedSlots
  refine List.pairwise_flatMap.2 ⟨fun x _ => ?_, ?_⟩
  · refine List.Pairwise.map _ (fun a b h e => h ?_) (List.nodup_range.filter _)
    have := congrArg (fun r : SlotRef => r.slot.toNat) e
    simpa [SeLe4n.Slot.ofNat, SeLe4n.Slot.toNat] using this
  · refine (objectKeys_nodup hInv).imp fun {a b} hab r hr r' hr' e => hab ?_
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨k', -, rfl⟩ := List.mem_map.1 hr'
    exact congrArg SlotRef.cnode e

/-- **The threads not yet finalised**: every thread in the store whose record is
not quiescent or which a core still holds (`zombieThreadFinalised`). -/
noncomputable def unfinalisedThreads (st : SystemState) : List SeLe4n.ObjId :=
  (objectKeys st).filter fun y =>
    match st.getObject? y with
    | some (.tcb t) => !zombieThreadFinalised st t
    | _ => false

/-- A key is listed exactly when a thread not yet finalised stands there. -/
theorem mem_unfinalisedThreads {st : SystemState} {y : SeLe4n.ObjId} :
    y ∈ unfinalisedThreads st ↔
      ∃ t, st.getObject? y = some (.tcb t) ∧ zombieThreadFinalised st t = false := by
  unfold unfinalisedThreads
  rw [List.mem_filter]
  constructor
  · rintro ⟨-, h⟩
    split at h
    · next t hO => exact ⟨t, hO, by simpa using h⟩
    · cases h
  · rintro ⟨t, hO, hF⟩
    refine ⟨mem_objectKeys hO, ?_⟩
    rw [hO]; simpa using hF

/-- Each thread not yet finalised is listed once. -/
theorem unfinalisedThreads_nodup {st : SystemState} (hInv : st.objects.invExt) :
    (unfinalisedThreads st).Nodup :=
  (objectKeys_nodup hInv).filter _

/-- WS-SX SX53.3 part 2: **the delete loop's measure falls from `a` to `b`**:
fewer slots hold a capability, or as many and fewer threads are not yet
finalised. -/
def deleteMeasureLt (a b : SystemState) : Prop :=
  (occupiedSlots b).length < (occupiedSlots a).length ∨
    ((occupiedSlots b).length = (occupiedSlots a).length ∧
      (unfinalisedThreads b).length < (unfinalisedThreads a).length)

/-- WS-SX SX53.3 part 2: **the delete loop's measure does not rise from `a` to
`b`.** -/
def deleteMeasureLe (a b : SystemState) : Prop :=
  (occupiedSlots b).length < (occupiedSlots a).length ∨
    ((occupiedSlots b).length = (occupiedSlots a).length ∧
      (unfinalisedThreads b).length ≤ (unfinalisedThreads a).length)

namespace deleteMeasureLe

theorem refl (a : SystemState) : deleteMeasureLe a a := .inr ⟨rfl, Nat.le_refl _⟩

theorem trans {a b c : SystemState} (h₁ : deleteMeasureLe a b) (h₂ : deleteMeasureLe b c) :
    deleteMeasureLe a c := by unfold deleteMeasureLe at *; omega

theorem trans_lt {a b c : SystemState} (h₁ : deleteMeasureLe a b) (h₂ : deleteMeasureLt b c) :
    deleteMeasureLt a c := by unfold deleteMeasureLe deleteMeasureLt at *; omega

end deleteMeasureLe

theorem deleteMeasureLt.le {a b : SystemState} (h : deleteMeasureLt a b) : deleteMeasureLe a b := by
  unfold deleteMeasureLe deleteMeasureLt at *; omega

theorem deleteMeasureLt.trans_le {a b c : SystemState} (h₁ : deleteMeasureLt a b)
    (h₂ : deleteMeasureLe b c) : deleteMeasureLt a c := by
  unfold deleteMeasureLe deleteMeasureLt at *; omega

/-- WS-SX SX53.3 part 2: **the delete loop's restarts end**: the order its
stopped runs descend in is well-founded, so a chain of restarts, each from the
state the last committed, is finite. -/
theorem deleteMeasureLt_wellFounded :
    WellFounded (fun b a : SystemState => deleteMeasureLt a b) := by
  have h := InvImage.wf (fun s : SystemState => ((occupiedSlots s).length,
    (unfinalisedThreads s).length)) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  refine Subrelation.wf (fun {b a} hab => ?_) h
  show Prod.Lex _ _ _ _
  rw [Prod.lex_def]
  exact hab

-- ============================================================================
-- §3  What each unit does to the measure
-- ============================================================================

/-- WS-SX SX53.3 part 2: **what every unit of the delete loop keeps**: the
capability invariants, and the reachable state with the bundle the delete
carries. -/
def deleteProgressCarrier (st : SystemState) : Prop :=
  capabilityInvariantBundle st ∧ reachableDeleteBundle st

theorem deleteProgressCarrier.invExt {st : SystemState} (h : deleteProgressCarrier st) :
    st.objects.invExt := h.2.2.1.2.1

/-- **Emptying an occupied slot and filling none lowers the slot count.** -/
theorem occupiedSlots_length_lt {st st' : SystemState} (hInv' : st'.objects.invExt)
    (hS : SlotsShrink st st') {r : SlotRef} (hr : st.slotCapAt r ≠ none)
    (hr' : st'.slotCapAt r = none) :
    (occupiedSlots st').length < (occupiedSlots st).length := by
  have hm := mem_occupiedSlots.2 hr
  have hle := nodup_length_le (occupiedSlots_nodup hInv') (k := (occupiedSlots st).erase r)
    fun a ha => by
      have ha' := mem_occupiedSlots.1 ha
      have hne : a ≠ r := fun e => ha' (e ▸ hr')
      exact (List.mem_erase_of_ne hne).2 (mem_occupiedSlots.2 (hS.occupied ha'))
  rw [List.length_erase_of_mem hm] at hle
  have := List.length_pos_of_mem hm
  omega

/-- **The same slots hold capabilities, so the slot count is the same.** -/
theorem occupiedSlots_length_eq {st st' : SystemState} (hInv : st.objects.invExt)
    (hInv' : st'.objects.invExt) (h : ∀ r, st'.slotCapAt r = st.slotCapAt r) :
    (occupiedSlots st').length = (occupiedSlots st).length := by
  have h1 := nodup_length_le (occupiedSlots_nodup hInv') (k := occupiedSlots st) fun a ha =>
    mem_occupiedSlots.2 (by rw [← h a]; exact mem_occupiedSlots.1 ha)
  have h2 := nodup_length_le (occupiedSlots_nodup hInv) (k := occupiedSlots st') fun a ha =>
    mem_occupiedSlots.2 (by rw [h a]; exact mem_occupiedSlots.1 ha)
  omega

/-- **Finalising a thread and unfinalising none lowers the thread count.** -/
theorem unfinalisedThreads_length_lt {st st' : SystemState} (hInv' : st'.objects.invExt)
    (hSub : ∀ y ∈ unfinalisedThreads st', y ∈ unfinalisedThreads st) {x : SeLe4n.ObjId}
    (hx : x ∈ unfinalisedThreads st) (hx' : x ∉ unfinalisedThreads st') :
    (unfinalisedThreads st').length < (unfinalisedThreads st).length := by
  have hle := nodup_length_le (unfinalisedThreads_nodup hInv')
    (k := (unfinalisedThreads st).erase x) fun a ha => by
      have hne : a ≠ x := fun e => hx' (e ▸ ha)
      exact (List.mem_erase_of_ne hne).2 (hSub a ha)
  rw [List.length_erase_of_mem hx] at hle
  have := List.length_pos_of_mem hx
  omega

/-- **A finalising delete of an occupied slot lowers the measure** and keeps
what every unit keeps: it empties its slot and fills none. -/
theorem cspaceDeleteSlotFinalising_lower {ec : Concurrency.CoreId} {c : CSpaceAddr}
    {st st' : SystemState} (hQ : deleteProgressCarrier st)
    (hD : cspaceDeleteSlotFinalising ec c st = .ok ((), st'))
    (hO : st.slotCapAt ⟨c.cnode, c.slot⟩ ≠ none) :
    deleteProgressCarrier st' ∧ deleteMeasureLt st st' := by
  obtain ⟨hB', h0, -⟩ := cspaceDeleteSlotFinalising_slots ec c hQ.1 hD
  have hR' := cspaceDeleteSlotFinalising_preserves_reachableDeleteBundle ec c st st' hQ.2 hD
  exact ⟨⟨hB', hR'⟩, .inl (occupiedSlots_length_lt hR'.2.1.2.1
    (cspaceDeleteSlotFinalising_shrink ec c hQ.1 hD) hO h0)⟩

/-- **One slot's delete in the loop, of an occupied slot, lowers the measure.** -/
theorem zombieDeleteSlot_lower (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) {st : SystemState} (hQ : deleteProgressCarrier st)
    (hO : st.slotCapAt ⟨cnode, slot⟩ ≠ none) :
    deleteProgressCarrier (zombieDeleteSlot ec cnode slot st) ∧
      deleteMeasureLt st (zombieDeleteSlot ec cnode slot st) := by
  have hA := cspaceDeleteFinalisingAdmitted_of_occupied (addr := ⟨cnode, slot⟩) hO
  unfold zombieDeleteSlot
  rw [if_pos hA]
  exact cspaceDeleteSlotFinalising_lower hQ (cspaceDeleteSlotFinalising_of_slotHolder hA) hO

/-- **A revoked child's plain delete, of an occupied slot, lowers the measure.** -/
theorem cspaceDeletePerformAt_lower (ec : Concurrency.CoreId) {cnode : SeLe4n.ObjId}
    {slot : SeLe4n.Slot} {st : SystemState} (hQ : deleteProgressCarrier st)
    (hA : cspaceDeleteAdmitted ⟨cnode, slot⟩ st = true) (hO : st.slotCapAt ⟨cnode, slot⟩ ≠ none) :
    deleteProgressCarrier (cspaceDeletePerformAt cnode slot st) ∧
      deleteMeasureLt st (cspaceDeletePerformAt cnode slot st) :=
  cspaceDeleteSlotFinalising_lower hQ (cspaceDeleteSlotFinalising_of_admitted (ec := ec) hA) hO

/-- **A slot of class `1`, read**: its final capability names a thread not yet
finalised. -/
theorem zombieSlotClass_eq_one {root : SeLe4n.ObjId} {rootSlot : SeLe4n.Slot}
    {st : SystemState} {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot}
    (h : zombieSlotClass st root rootSlot cnode slot = 1) :
    ∃ x t, slotRetireTarget st cnode slot = x.val + 1 ∧ st.getObject? x = some (.tcb t) ∧
      zombieThreadFinalised st t = false := by
  unfold zombieSlotClass at h
  dsimp only at h
  split at h
  · cases h
  · next hT =>
    refine ⟨SeLe4n.ObjId.ofNat (slotRetireTarget st cnode slot - 1), ?_⟩
    have ht : slotRetireTarget st cnode slot =
        (SeLe4n.ObjId.ofNat (slotRetireTarget st cnode slot - 1)).val + 1 := by
      simp only [SeLe4n.ObjId.ofNat]; omega
    revert h
    cases st.getObject? (SeLe4n.ObjId.ofNat (slotRetireTarget st cnode slot - 1)) with
    | none => intro h; cases h
    | some o =>
      dsimp only
      split
      · intro h; cases h
      · next hk =>
        cases o with
        | tcb t =>
          dsimp only
          split
          · intro h; omega
          · next hF => intro _; exact ⟨t, ht, rfl, by simpa using hF⟩
        | _ => intro h; dsimp only at h; omega

/-- **A slot of class at least `2` names no thread not yet finalised**: the
object at its retire target, when a thread, is finalised. -/
theorem zombieSlotClass_two_le_finalised {root : SeLe4n.ObjId} {rootSlot : SeLe4n.Slot}
    {st : SystemState} {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot} {x : SeLe4n.ObjId}
    {t : TCB} (h : 2 ≤ zombieSlotClass st root rootSlot cnode slot)
    (hT : slotRetireTarget st cnode slot = x.val + 1) (hO : st.getObject? x = some (.tcb t)) :
    zombieThreadFinalised st t = true := by
  unfold zombieSlotClass at h
  simp only [hT, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, objId_ofNat_val, hO] at h
  split at h
  · omega
  · split at h
    · next hF => exact hF
    · omega

/-- **The finalisation of a thread's slot target is the thread's**, or nothing
when the thread's table back-links are not clear. -/
theorem finaliseFinalObject_of_tcb {st : SystemState} {x : SeLe4n.ObjId} {t : TCB}
    (hO : st.getObject? x = some (.tcb t)) :
    finaliseFinalObject (x.val + 1) st = finaliseThread x st ∨
      finaliseFinalObject (x.val + 1) st = st := by
  have hTy : st.getObjectType? x = some .tcb := by
    unfold SystemState.getObjectType?
    unfold SystemState.getObject? at hO
    rw [hO]; rfl
  unfold finaliseFinalObject
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, objId_ofNat_val, hTy]
  split
  · exact .inl rfl
  · exact .inr rfl

/-- **A finalisation keeps every finalised thread finalised**: a thread not
finalised after it was a thread not finalised before (the finalisation keeps
each object's kind, `finaliseWriteAny`, keeps every quiescent thread quiescent
and lets no core take a new hold, `finaliseThread_keepsFinalised`). -/
theorem unfinalisedThreads_of_kept {st st1 : SystemState} (hW : finaliseWriteAny st st1)
    (hKept : quiescentThreadsKept st st1 ∧ threadHoldsShrink st st1) :
    ∀ y ∈ unfinalisedThreads st1, y ∈ unfinalisedThreads st := by
  intro y hy
  obtain ⟨t', hO', hF'⟩ := mem_unfinalisedThreads.1 hy
  have hPre : ∃ t0, st.getObject? y = some (.tcb t0) := by
    unfold SystemState.getObject? at hO' ⊢
    rcases hW y with e | ⟨pre, post, hp, hq, hty, -, -⟩
    · exact ⟨t', e ▸ hO'⟩
    · rw [hO'] at hq; cases hq
      cases pre <;> simp [KernelObject.objectType] at hty
      exact ⟨_, hp⟩
  obtain ⟨t0, hO0⟩ := hPre
  refine mem_unfinalisedThreads.2 ⟨t0, hO0, ?_⟩
  cases hF0 : zombieThreadFinalised st t0
  · rfl
  · exfalso
    unfold zombieThreadFinalised at hF0 hF'
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hF0
    have hG0 : st.getTcb? (SeLe4n.ThreadId.ofObjId y) = some t0 :=
      (SystemState.getTcb?_eq_some_iff _ _ _).2 hO0
    obtain ⟨t'', hG'', htid, hq''⟩ := hKept.1 _ t0 hG0 hF0.1
    have e : t'' = t' := by
      have := (SystemState.getTcb?_eq_some_iff _ _ _).1 hG''
      unfold SystemState.getObject? at hO'
      have e2 : st1.objects[y]? = some (.tcb t'') := this
      rw [e2] at hO'; cases hO'; rfl
    subst e
    have hH : threadHeldOnSomeCore st1 t''.tid = false := by
      cases hh : threadHeldOnSomeCore st1 t''.tid
      · rfl
      · have := hKept.2 _ hh; rw [htid, hF0.2] at this; cases this
    simp [hq'', hH] at hF'

/-- **The finalisation the loop runs at a slot of class `1`** keeps what every
unit keeps, writes no slot and does not raise the measure; when the slot's class
is at least `2` after it, the thread it names is finalised, so the measure has
fallen. -/
theorem finaliseFinalObject_lower {root : SeLe4n.ObjId} {rootSlot : SeLe4n.Slot}
    {st : SystemState} {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot}
    (hQ : deleteProgressCarrier st) (h1 : zombieSlotClass st root rootSlot cnode slot = 1) :
    deleteProgressCarrier (finaliseFinalObject (slotRetireTarget st cnode slot) st) ∧
      (∀ r, (finaliseFinalObject (slotRetireTarget st cnode slot) st).slotCapAt r =
        st.slotCapAt r) ∧
      deleteMeasureLe st (finaliseFinalObject (slotRetireTarget st cnode slot) st) ∧
      (2 ≤ zombieSlotClass (finaliseFinalObject (slotRetireTarget st cnode slot) st) root
          rootSlot cnode slot →
        deleteMeasureLt st (finaliseFinalObject (slotRetireTarget st cnode slot) st)) := by
  obtain ⟨x, t, hT, hO, hF⟩ := zombieSlotClass_eq_one h1
  obtain ⟨x0, -, hT0, hn0, -⟩ := zombieSlotClass_ne_zero hQ.1 (by rw [h1]; decide)
  have hx0 : x0 = x := by
    have : x0.val = x.val := by omega
    cases x0; cases x; cases this; rfl
  subst hx0
  obtain ⟨hB1, hE1⟩ := finaliseFinalObject_slots (slotRetireTarget st cnode slot) hQ.1
  have hR1 := finaliseFinalObject_preserves_reachableDeleteBundle
    (slotRetireTarget st cnode slot) st hQ.2
  have hW := (finaliseFinalObject_frame (slotRetireTarget st cnode slot) st hQ.invExt).write
  rw [hT] at hB1 hE1 hR1 hW ⊢
  have hKept : quiescentThreadsKept st (finaliseFinalObject (x0.val + 1) st) ∧
      threadHoldsShrink st (finaliseFinalObject (x0.val + 1) st) := by
    rcases finaliseFinalObject_of_tcb hO with e | e <;> rw [e]
    · exact finaliseThread_keepsFinalised x0 st hQ.2.1 hQ.2.2.1.2.2 hQ.2.2.2
    · exact ⟨.refl st, .refl st⟩
  generalize finaliseFinalObject (x0.val + 1) st = st1 at hB1 hE1 hR1 hW hKept ⊢
  have hInv1 : st1.objects.invExt := hR1.2.1.2.1
  have hSub := unfinalisedThreads_of_kept hW hKept
  have hL1 := occupiedSlots_length_eq hQ.invExt hInv1 hE1
  have hL2 := nodup_length_le (unfinalisedThreads_nodup hInv1) (k := unfinalisedThreads st) hSub
  refine ⟨⟨hB1, hR1⟩, hE1, .inr ⟨hL1, hL2⟩, fun h2 => .inr ⟨hL1, ?_⟩⟩
  refine unfinalisedThreads_length_lt hInv1 hSub (mem_unfinalisedThreads.2 ⟨t, hO, hF⟩) ?_
  intro hx
  obtain ⟨t1, hO1, hF1⟩ := mem_unfinalisedThreads.1 hx
  obtain ⟨x', -, hT', hn', -⟩ := zombieSlotClass_ne_zero (root := root) (rootSlot := rootSlot)
    (cnode := cnode) (slot := slot) hB1 (by omega)
  have hxx : x' = x0 := namesAt_unique ((SystemState.namesAt_of_eq (hE1 _)).1 hn') hn0
  subst hxx
  rw [zombieSlotClass_two_le_finalised h2 hT' hO1] at hF1
  cases hF1

/-- **A slot of nonzero class names an object with a slot left to empty**, so a
pass's fresh budget (`zombieObjectSlots`) is not `0`. -/
theorem zombieObjectSlots_pos_of_class {root : SeLe4n.ObjId} {rootSlot : SeLe4n.Slot}
    {st : SystemState} {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot}
    (hB : capabilityInvariantBundle st) (h : zombieSlotClass st root rootSlot cnode slot ≠ 0) :
    0 < zombieObjectSlots st (SeLe4n.ObjId.ofNat (slotRetireTarget st cnode slot - 1)) := by
  obtain ⟨x, o, hT, -, -, hO, hN, -⟩ := zombieSlotClass_ne_zero hB h
  rw [hT, Nat.add_sub_cancel, objId_ofNat_val]
  rcases zombieNextSlot_spec o (zombieSkip root rootSlot x) with ⟨h0, -⟩ | ⟨k, -, hs, -⟩
  · exact absurd h0 hN
  have := zombieObjectSlots_bound st x (SeLe4n.Slot.ofNat k)
    (by unfold SystemState.slotCapAt; rw [hO]; exact hs)
  omega

-- ============================================================================
-- §4  Every stopped run of the loop lowers the measure
-- ============================================================================

/-- WS-SX SX53.3 part 2: **every run of the delete loop that stops leaves a
state below the one it started from** (`s0`), on a state every unit's carrier
holds in.  The loop counts a unit after every write step and stops only after
one, so it is enough that each unit it counts has lowered the measure by the
time it is counted: a slot's delete empties an occupied slot (a pass stands only
on a slot of nonzero class, looks next only at a slot its object holds, and a
revoked child the source names is occupied); a finalisation that lets the pass
go down has finalised the thread its slot names; the units that write nothing
(a pass whose budget is spent, a revoked child already gone) come only after a
unit that has.  The run's invariant says so: the measure has not risen since
`s0`, and has fallen once a unit has run, once a pass's budget is spent, and
before a revocation's final delete of a slot already empty. -/
theorem deleteLoopK_progress (ec : Concurrency.CoreId) (src : SeLe4n.ObjId)
    (srcSlot : SeLe4n.Slot) (revoking : Bool) (s0 : SystemState) :
    ∀ (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot) (units ph depth budget : Nat)
      (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (cls : Nat) (st : SystemState),
      deleteProgressCarrier st → deleteMeasureLe s0 st →
      (1 ≤ units → deleteMeasureLt s0 st) →
      (ph = 1 → cls ≠ 0 ∧ cls = zombieSlotClass st zc zs cnode slot) →
      (ph = 1 → budget = 0 → deleteMeasureLt s0 st) →
      (revoking = true → ph ≠ 3 → deleteMeasureLt s0 st ∨ st.slotCapAt ⟨zc, zs⟩ ≠ none) →
      deleteLoopK (fun _ => True) (fun s => deleteMeasureLt s0 s) (fun _ => True) ec src srcSlot
        revoking zc zs units ph depth budget cnode slot cls st := by
  intro zc zs units ph depth budget cnode slot cls st hQ hLe hU1 h1 hB0 hR6
  by_cases hU : deleteWorkUnitLimit ≤ units
  · rw [deleteLoopK.eq_def, dif_pos hU]
    exact deletePreemptionExit_of (fun _ => trivial) (hU1 (by unfold deleteWorkUnitLimit at hU; omega))
  obtain hph | hph | hph | hph | hph : ph = 0 ∨ ph = 1 ∨ ph = 2 ∨ ph = 3 ∨ 4 ≤ ph := by omega
  · -- the slot's own final delete
    rw [hph, deleteLoopK.eq_def, dif_neg hU]
    try dsimp only
    split
    · next hO =>
      obtain ⟨hQ2, hLt2⟩ := zombieDeleteSlot_lower ec zc zs hQ (Option.isSome_iff_ne_none.1 hO)
      have hLt := hLe.trans_lt hLt2
      split
      · exact deletePreemptionExit_of (fun _ => trivial) hLt
      · exact deleteLoopK_progress ec src srcSlot revoking s0 _ _ _ 3 0 0 cnode slot 0 _ hQ2
          hLt.le (fun _ => hLt) (fun h => by cases h) (fun h => by cases h)
          (fun _ h => absurd rfl h)
    · next hO =>
      split
      · next hR =>
        try dsimp only
        split
        · trivial
        · have hLt : deleteMeasureLt s0 st := by
            rcases hR6 hR (by omega) with h | h
            · exact h
            · exact absurd (Option.isSome_iff_ne_none.2 h) hO
          split
          · exact deletePreemptionExit_of (fun _ => trivial) hLt
          · exact deleteLoopK_progress ec src srcSlot revoking s0 _ _ _ 3 0 0 cnode slot 0 st hQ
              hLt.le (fun _ => hLt) (fun h => by cases h) (fun h => by cases h)
              (fun _ h => absurd rfl h)
      · trivial
  · -- inside a pass
    rw [hph, deleteLoopK.eq_def, dif_neg hU]
    obtain ⟨hc, hcls⟩ := h1 hph
    have hOcc : st.slotCapAt ⟨cnode, slot⟩ ≠ none := slotCapAt_ne_none_of_class hQ.1 (hcls ▸ hc)
    try dsimp only
    split
    · split
      · obtain ⟨hQ2, hLt2⟩ := zombieDeleteSlot_lower ec cnode slot hQ hOcc
        have hLt := hLe.trans_lt hLt2
        try dsimp only
        split
        · exact deletePreemptionExit_of (fun _ => trivial) hLt
        · exact deleteLoopK_progress ec src srcSlot revoking s0 _ _ _ 2 0 0 _ _ 0 _ hQ2 hLt.le
            (fun _ => hLt) (fun h => by cases h) (fun h => by cases h) (fun _ _ => .inl hLt)
      · trivial
    · have hLt := hB0 hph rfl
      split
      · exact deletePreemptionExit_of (fun _ => trivial) hLt
      · exact deleteLoopK_progress ec src srcSlot revoking s0 _ _ _ 2 0 0 _ _ 0 st hQ hLt.le
          (fun _ => hLt) (fun h => by cases h) (fun h => by cases h) (fun _ _ => .inl hLt)
    · split
      · next h0 => exact absurd h0 hc
      · try dsimp only
        have hst1 : deleteProgressCarrier
              (if cls = 1 then finaliseFinalObject (slotRetireTarget st cnode slot) st else st) ∧
            (∀ r, (if cls = 1 then finaliseFinalObject (slotRetireTarget st cnode slot) st
              else st).slotCapAt r = st.slotCapAt r) ∧
            deleteMeasureLe st
              (if cls = 1 then finaliseFinalObject (slotRetireTarget st cnode slot) st else st) ∧
            (cls = 1 → 2 ≤ zombieSlotClass
              (if cls = 1 then finaliseFinalObject (slotRetireTarget st cnode slot) st else st)
              zc zs cnode slot → deleteMeasureLt st
              (if cls = 1 then finaliseFinalObject (slotRetireTarget st cnode slot) st else st)) := by
          split
          · next h1' =>
            obtain ⟨a, b, c, d⟩ := finaliseFinalObject_lower (root := zc) (rootSlot := zs) hQ
              (hcls.symm.trans h1')
            exact ⟨a, b, c, fun _ => d⟩
          · next h1' => exact ⟨hQ, fun _ => rfl, .refl st, fun h => absurd h h1'⟩
        have hc1 : (if cls = 1 then zombieSlotClass
              (if cls = 1 then finaliseFinalObject (slotRetireTarget st cnode slot) st else st)
              zc zs cnode slot else cls) =
            zombieSlotClass
              (if cls = 1 then finaliseFinalObject (slotRetireTarget st cnode slot) st else st)
              zc zs cnode slot := by
          split
          · rfl
          · exact hcls
        rw [hc1]
        generalize (if cls = 1 then finaliseFinalObject (slotRetireTarget st cnode slot) st
          else st) = st1 at hst1 ⊢
        obtain ⟨hQ1, hE1, hLe1, hFin⟩ := hst1
        have hLe01 := hLe.trans hLe1
        split
        · split
          · have hO1 : st1.slotCapAt ⟨cnode, slot⟩ ≠ none := by rw [hE1]; exact hOcc
            obtain ⟨hQ2, hLt2⟩ := zombieDeleteSlot_lower ec cnode slot hQ1 hO1
            have hLt := hLe01.trans_lt hLt2
            split
            · exact deletePreemptionExit_of (fun _ => trivial) hLt
            · exact deleteLoopK_progress ec src srcSlot revoking s0 _ _ _ 2 0 0 _ _ 0 _ hQ2
                hLt.le (fun _ => hLt) (fun h => by cases h) (fun h => by cases h)
                (fun _ _ => .inl hLt)
          · trivial
        · next hlt =>
          split
          · split
            · trivial
            · have hO2 := slotCapAt_ne_none_of_next (root := zc) (rootSlot := zs) hQ1.1 hlt
              obtain ⟨hQ2, hLt2⟩ := zombieDeleteSlot_lower ec _ _ hQ1 hO2
              have hLt := hLe01.trans_lt hLt2
              split
              · exact deletePreemptionExit_of (fun _ => trivial) hLt
              · split
                · exact deleteLoopK_progress ec src srcSlot revoking s0 _ _ _ 2 0 0 _ _ 0 _ hQ2
                    hLt.le (fun _ => hLt) (fun h => by cases h) (fun h => by cases h)
                    (fun _ _ => .inl hLt)
                · next hc2 =>
                  exact deleteLoopK_progress ec src srcSlot revoking s0 _ _ _ 1 _ _ _ _ _ _ hQ2
                    hLt.le (fun _ => hLt) (fun _ => ⟨hc2, rfl⟩) (fun _ _ => hLt)
                    (fun _ _ => .inl hLt)
          · next hj =>
            have hPos := zombieObjectSlots_pos_of_class (root := zc) (rootSlot := zs) hQ1.1 hj
            split
            · next hcls1 =>
              have hLt := hLe.trans_lt (hFin hcls1 (by omega))
              split
              · exact deletePreemptionExit_of (fun _ => trivial) hLt
              · exact deleteLoopK_progress ec src srcSlot revoking s0 _ _ _ 1 _ _ _ _ _ _ hQ1
                  hLt.le (fun _ => hLt) (fun _ => ⟨hj, rfl⟩) (fun _ h => by omega)
                  (fun _ _ => .inl hLt)
            · exact deleteLoopK_progress ec src srcSlot revoking s0 _ _ _ 1 _ _ _ _ _ _ hQ1 hLe01
                (fun h => (hU1 h).trans_le hLe1) (fun _ => ⟨hj, rfl⟩) (fun _ h => by omega)
                (fun hr _ => (hR6 hr (by omega)).imp (fun h => h.trans_le hLe1)
                  (fun h => by rw [hE1]; exact h))
  · -- a pass's head
    rw [hph, deleteLoopK.eq_def, dif_neg hU]
    try dsimp only
    split
    · exact deleteLoopK_progress ec src srcSlot revoking s0 _ _ _ 0 0 0 _ _ 0 st hQ hLe hU1
        (fun h => by cases h) (fun h => by cases h) (fun hr _ => hR6 hr (by omega))
    · next hc =>
      have hPos := zombieObjectSlots_pos_of_class (root := zc) (rootSlot := zs) hQ.1 hc
      exact deleteLoopK_progress ec src srcSlot revoking s0 _ _ _ 1 _ _ _ _ _ st hQ hLe hU1
        (fun _ => ⟨hc, rfl⟩) (fun _ h => by omega) (fun hr _ => hR6 hr (by omega))
  · -- the revocation's head
    rw [hph, deleteLoopK.eq_def, dif_neg hU]
    try dsimp only
    split
    · split
      · trivial
      · next hfc =>
        split
        · next hD =>
          have hO := slotCapAt_ne_none_of_firstChild hQ.1 ⟨hfc, rfl, rfl⟩
          obtain ⟨hQ2, hLt2⟩ := cspaceDeletePerformAt_lower ec hQ hD hO
          have hLt := hLe.trans_lt hLt2
          split
          · exact deletePreemptionExit_of (fun _ => trivial) hLt
          · exact deleteLoopK_progress ec src srcSlot revoking s0 _ _ _ 3 0 0 cnode slot 0 _ hQ2
              hLt.le (fun _ => hLt) (fun h => by cases h) (fun h => by cases h)
              (fun _ h => absurd rfl h)
        · exact deleteLoopK_progress ec src srcSlot revoking s0 _ _ _ 2 0 0 _ _ 0 st hQ hLe hU1
            (fun h => by cases h) (fun h => by cases h)
            (fun _ _ => .inr (slotCapAt_ne_none_of_firstChild hQ.1 ⟨hfc, rfl, rfl⟩))
    · trivial
  · -- past the phases: the slot's own final delete, as at phase `0`
    rw [show ph = (ph - 4) + 4 by omega, deleteLoopK_phase_past]
    exact deleteLoopK_progress ec src srcSlot revoking s0 _ _ _ 0 depth budget cnode slot cls st
      hQ hLe hU1 (fun h => by cases h) (fun h => by cases h) (fun hr _ => hR6 hr (by omega))
  termination_by _ _ units ph depth budget =>
    (deleteWorkUnitLimit - units, deletePhaseRank ph, depth, budget)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; simp [deletePhaseRank]; done)
      | (apply Prod.Lex.right; apply Prod.Lex.left; unfold deletePhaseRank; split <;> split <;> omega)
      | (subst_vars; apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega)

/-- WS-SX SX53.3 part 2: **a run of the delete loop that stops leaves a lower
state**: from a revocation's head (phase `3`) or a delete's pass head (phase
`2`), with no unit counted yet, on a state every unit's carrier holds in. -/
theorem deleteLoop_stops_lower (ec : Concurrency.CoreId) (src : SeLe4n.ObjId)
    (srcSlot : SeLe4n.Slot) (revoking : Bool) (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot)
    (ph : Nat) (hph : ph = 2 ∨ ph = 3) (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot)
    {st : SystemState} (hQ : deleteProgressCarrier st)
    (hR : revoking = true → ph = 2 → st.slotCapAt ⟨zc, zs⟩ ≠ none)
    (hS : deleteLoopStops ec src srcSlot revoking zc zs 0 ph 0 0 cnode slot 0 st = true) :
    deleteMeasureLt st (deleteLoop ec src srcSlot revoking zc zs 0 ph 0 0 cnode slot 0 st) := by
  have hK := deleteLoopK_progress ec src srcSlot revoking st zc zs 0 ph 0 0 cnode slot 0 st hQ
    (.refl st) (fun h => absurd h (by decide)) (fun h => by omega) (fun h => by omega)
    (fun hr h3 => .inr (hR hr (by omega)))
  rw [deleteLoopK_eq, if_pos hS] at hK
  exact hK

/-- WS-SX SX53.3 part 2: **a zombie delete that stops leaves a lower state**, on
a state every unit's carrier holds in. -/
theorem zombieDeleteRun_stops_lower (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) {st : SystemState} (hQ : deleteProgressCarrier st)
    (hS : zombieDeleteStops ec cnode slot st = true) :
    deleteMeasureLt st (zombieDeleteRun ec cnode slot st) := by
  unfold zombieDeleteStops zombieDeleteRunK at hS
  unfold zombieDeleteRun
  split at hS
  · cases hS
  · next hA =>
    rw [if_neg hA]
    exact deleteLoop_stops_lower ec cnode slot false cnode slot 2 (.inl rfl) cnode slot hQ
      (fun h => by cases h) hS

/-- WS-SX SX53.3 part 2: **a revocation that stops leaves a lower state**, on a
state every unit's carrier holds in. -/
theorem cspaceRevokePerformAt_stops_lower (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) {st : SystemState} (hQ : deleteProgressCarrier st)
    (hS : deleteLoopStops ec cnode slot true cnode slot 0 3 0 0 cnode slot 0 st = true) :
    deleteMeasureLt st (cspaceRevokePerformAt ec cnode slot st) :=
  deleteLoop_stops_lower ec cnode slot true cnode slot 3 (.inr rfl) cnode slot hQ
    (fun _ h => by cases h) hS

/-- WS-SX SX53.3 part 2: **a zombie delete's arm answers `preempted` only with
a lower state**: the state it commits for the restart is below the one it was
handed, so the restarts of a delete end (`deleteMeasureLt_wellFounded`). -/
theorem zombieDeleteRunR_preempted_lower (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) {st s' : SystemState} (hQ : deleteProgressCarrier st)
    (h : zombieDeleteRunR ec cnode slot st = .error (.preempted, s')) :
    deleteMeasureLt st s' := by
  unfold zombieDeleteRunR at h
  rw [zombieDeleteRunK_eq] at h
  split at h
  · next hS =>
    simp only [deleteRunPreempted, Except.error.injEq, Prod.mk.injEq, true_and] at h
    exact h ▸ zombieDeleteRun_stops_lower ec cnode slot hQ hS
  · split at h
    · simp [deleteRunStuck] at h
    · simp [deleteRunDone] at h

/-- WS-SX SX53.3 part 2: **a revocation's arm answers `preempted` only with a
lower state**, so the restarts of a revocation end. -/
theorem cspaceRevokeRunR_preempted_lower (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) {st s' : SystemState} (hQ : deleteProgressCarrier st)
    (h : cspaceRevokeRunR ec cnode slot st = .error (.preempted, s')) :
    deleteMeasureLt st s' := by
  rw [cspaceRevokeRunR_eq] at h
  split at h
  · next hS =>
    simp only [deleteRunPreempted, Except.error.injEq, Prod.mk.injEq, true_and] at h
    exact h ▸ cspaceRevokePerformAt_stops_lower ec cnode slot hQ hS
  · split at h
    · simp [deleteRunStuck] at h
    · simp [deleteRunDone] at h

end SeLe4n.Kernel
