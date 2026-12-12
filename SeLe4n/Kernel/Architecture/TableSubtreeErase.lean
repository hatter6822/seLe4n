-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.State

/-!
# The addresses beneath a table, erased in place

**WS-SX SX42.1.**  seL4's `performPageTableInvocationUnmap` takes a table out
of its address space and clears it while mappings still pass through it.  An
address space here keeps its translations and their epochs in two Robin Hood
tables keyed by the virtual address (`VSpaceRoot.mappings`,
`VSpaceRoot.mappingEpochs`), so the translations the table carried leave the
root as the entries whose level-`level` index is the table's
(`PageTableSlot.indexOf`).

`eraseBeneath` erases them one by one: it finds the first slot holding such an
address (`slotBeneathFrom`, a slot index, so nothing is built), erases that
address, and starts over, until no slot holds one.  An erase shifts later
entries back, so each search starts again from the first slot.  Each erase
removes one entry, so the table's size is enough fuel
(`eraseBeneath_get?_beneath`).  Erased in place, an exclusively owned table
allocates nothing.
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model
open SeLe4n.Kernel.RobinHood

/-- **An address the table installed at `(level, index)` translates**: its
level-`level` index is `index`. -/
@[inline] def addressBeneath (level index : Nat) (vaddr : SeLe4n.VAddr) : Bool :=
  PageTableSlot.indexOf level vaddr == index

/-- The first slot of `slots`, from `i` on, holding an address beneath the table
at `(level, index)`; `slots.size` when none does. -/
def slotBeneathFrom {β : Type} (slots : Array (Option (RHEntry SeLe4n.VAddr β)))
    (level index i : Nat) : Nat :=
  if h : i < slots.size then
    match slots[i] with
    | some e => if addressBeneath level index e.key then i
      else slotBeneathFrom slots level index (i + 1)
    | none => slotBeneathFrom slots level index (i + 1)
  else slots.size
  termination_by slots.size - i

/-- A slot the search answers holds an address beneath the table. -/
theorem slotBeneathFrom_found {β : Type} (slots : Array (Option (RHEntry SeLe4n.VAddr β)))
    (level index i : Nat) (h : slotBeneathFrom slots level index i < slots.size) :
    ∃ e, slots[slotBeneathFrom slots level index i]'h = some e ∧
      addressBeneath level index e.key = true := by
  induction i using slotBeneathFrom.induct slots level index with
  | case1 i hi e hs hB =>
    have hEq : slotBeneathFrom slots level index i = i := by
      rw [slotBeneathFrom]; simp [hi, hs, hB]
    simp only [hEq]
    exact ⟨e, by simp [hs], hB⟩
  | case2 i hi e hs hB ih =>
    have hEq : slotBeneathFrom slots level index i = slotBeneathFrom slots level index (i + 1) := by
      rw [slotBeneathFrom]; simp [hi, hs, hB]
    simp only [hEq] at h ⊢
    exact ih h
  | case3 i hi hs ih =>
    have hEq : slotBeneathFrom slots level index i = slotBeneathFrom slots level index (i + 1) := by
      rw [slotBeneathFrom]; simp [hi, hs]
    simp only [hEq] at h ⊢
    exact ih h
  | case4 i hi =>
    have hEq : slotBeneathFrom slots level index i = slots.size := by
      rw [slotBeneathFrom]; simp [hi]
    rw [hEq] at h; exact absurd h (Nat.lt_irrefl _)

/-- A search that finds nothing from `i` on leaves no slot from `i` on holding
an address beneath the table. -/
theorem slotBeneathFrom_none {β : Type} (slots : Array (Option (RHEntry SeLe4n.VAddr β)))
    (level index i : Nat) (h : ¬ slotBeneathFrom slots level index i < slots.size) :
    ∀ (k : Nat) (hk : k < slots.size) (e : RHEntry SeLe4n.VAddr β), i ≤ k →
      slots[k]'hk = some e → addressBeneath level index e.key = false := by
  induction i using slotBeneathFrom.induct slots level index with
  | case1 i hi e hs hB =>
    have hEq : slotBeneathFrom slots level index i = i := by
      rw [slotBeneathFrom]; simp [hi, hs, hB]
    rw [hEq] at h; exact absurd hi h
  | case2 i hi e hs hB ih =>
    have hEq : slotBeneathFrom slots level index i = slotBeneathFrom slots level index (i + 1) := by
      rw [slotBeneathFrom]; simp [hi, hs, hB]
    rw [hEq] at h
    intro k hk e' hik hk'
    rcases Nat.lt_or_eq_of_le hik with hlt | rfl
    · exact ih h k hk e' hlt hk'
    · rw [hs] at hk'; cases hk'; simpa using hB
  | case3 i hi hs ih =>
    have hEq : slotBeneathFrom slots level index i = slotBeneathFrom slots level index (i + 1) := by
      rw [slotBeneathFrom]; simp [hi, hs]
    rw [hEq] at h
    intro k hk e' hik hk'
    rcases Nat.lt_or_eq_of_le hik with hlt | rfl
    · exact ih h k hk e' hlt hk'
    · rw [hs] at hk'; cases hk'
  | case4 i hi =>
    intro k hk _ hik _
    exact absurd (Nat.lt_of_le_of_lt hik hk) hi

/-- **Erase every address beneath the table at `(level, index)`**, one per turn
of the fuel: the first slot holding one is found (`slotBeneathFrom`), its
address erased, and the search starts over. -/
def eraseBeneath {β : Type} (level index : Nat) :
    Nat → RHTable SeLe4n.VAddr β → RHTable SeLe4n.VAddr β
  | 0, t => t
  | n + 1, t =>
    if h : slotBeneathFrom t.slots level index 0 < t.slots.size then
      match t.slots[slotBeneathFrom t.slots level index 0] with
      | some e => eraseBeneath level index n (t.erase e.key)
      | none => t
    else t

/-- A key a table resolves sits in an occupied slot, so the table is not empty. -/
theorem size_pos_of_get? {β : Type} (t : RHTable SeLe4n.VAddr β) {k : SeLe4n.VAddr} {v : β}
    (hExt : t.invExt) (hG : t.get? k = some v) : 0 < t.size := by
  obtain ⟨p, hp, e, hs, -, -⟩ := t.get_some_slot_entry k v hG
  rw [hExt.1.sizeCount]
  unfold countOccupied
  refine List.countP_pos_iff.mpr ⟨some e, ?_, rfl⟩
  rw [← hs]
  exact Array.getElem_mem_toList _

/-- Erasing a key the table resolves removes exactly one entry. -/
theorem erase_size_succ_of_get? {β : Type} (t : RHTable SeLe4n.VAddr β) {k : SeLe4n.VAddr}
    {v : β} (hExt : t.invExt) (hG : t.get? k = some v) : (t.erase k).size + 1 = t.size := by
  have hE := t.get_after_erase_eq k hExt
  have hPos := size_pos_of_get? t hExt hG
  unfold RHTable.erase at hE ⊢
  dsimp only at hE ⊢
  split
  · next hF => simp only [hF] at hE; rw [hE] at hG; cases hG
  · dsimp only; omega

theorem eraseBeneath_invExtK {β : Type} (level index : Nat) :
    ∀ (n : Nat) (t : RHTable SeLe4n.VAddr β), t.invExtK → (eraseBeneath level index n t).invExtK
  | 0, _, h => h
  | n + 1, t, h => by
    unfold eraseBeneath
    split
    · split
      · exact eraseBeneath_invExtK level index n _ (t.erase_preserves_invExtK _ h)
      · exact h
    · exact h

/-- **An address not beneath the table keeps its entry.** -/
theorem eraseBeneath_get?_of_not {β : Type} (level index : Nat) {k : SeLe4n.VAddr}
    (hk : addressBeneath level index k = false) :
    ∀ (n : Nat) (t : RHTable SeLe4n.VAddr β), t.invExtK →
      (eraseBeneath level index n t).get? k = t.get? k
  | 0, _, _ => rfl
  | n + 1, t, h => by
    unfold eraseBeneath
    split
    · next hj =>
      split
      · next e hs =>
        obtain ⟨e', hs', hB⟩ := slotBeneathFrom_found t.slots level index 0 hj
        rw [hs] at hs'; cases hs'
        have hNe : ¬(e.key == k) = true := by
          intro hq; rw [eq_of_beq hq] at hB; rw [hB] at hk; cases hk
        rw [eraseBeneath_get?_of_not level index hk n _ (t.erase_preserves_invExtK _ h)]
        exact t.get_after_erase_ne e.key k hNe h.1 h.2.1
      · rfl
    · rfl

/-- **Every entry the erase leaves was the table's.** -/
theorem eraseBeneath_get?_sub {β : Type} (level index : Nat) {k : SeLe4n.VAddr} {v : β} :
    ∀ (n : Nat) (t : RHTable SeLe4n.VAddr β), t.invExtK →
      (eraseBeneath level index n t).get? k = some v → t.get? k = some v
  | 0, _, _, hv => hv
  | n + 1, t, h, hv => by
    unfold eraseBeneath at hv
    split at hv
    · split at hv
      · next e _ =>
        have h' := eraseBeneath_get?_sub level index n _ (t.erase_preserves_invExtK _ h) hv
        by_cases hq : (e.key == k) = true
        · rw [eq_of_beq hq, t.get_after_erase_eq k h.1] at h'; cases h'
        · rw [t.get_after_erase_ne e.key k hq h.1 h.2.1] at h'; exact h'
      · exact hv
    · exact hv

/-- **With the table's size as fuel, no address beneath the table survives.** -/
theorem eraseBeneath_get?_beneath {β : Type} (level index : Nat) {k : SeLe4n.VAddr}
    (hk : addressBeneath level index k = true) :
    ∀ (n : Nat) (t : RHTable SeLe4n.VAddr β), t.invExtK → t.size ≤ n →
      (eraseBeneath level index n t).get? k = none
  | 0, t, h, hn => by
    show t.get? k = none
    cases hG : t.get? k with
    | none => rfl
    | some v => have := size_pos_of_get? t h.1 hG; omega
  | n + 1, t, h, hn => by
    unfold eraseBeneath
    split
    · next hj =>
      split
      · next e hs =>
        obtain ⟨e', hs', hB⟩ := slotBeneathFrom_found t.slots level index 0 hj
        rw [hs] at hs'; cases hs'
        have hjc : slotBeneathFrom t.slots level index 0 < t.capacity := t.hSlotsLen ▸ hj
        have hG := t.slot_entry_implies_get _ hjc e hs h.1
        have hSz := erase_size_succ_of_get? t h.1 hG
        exact eraseBeneath_get?_beneath level index hk n _ (t.erase_preserves_invExtK _ h)
          (by omega)
      · next hs =>
        obtain ⟨e', hs', -⟩ := slotBeneathFrom_found t.slots level index 0 hj
        rw [hs] at hs'; cases hs'
    · next hj =>
      cases hG : t.get? k with
      | none => rfl
      | some v =>
        obtain ⟨p, hp, e, hs, hq, -⟩ := t.get_some_slot_entry k v hG
        have hF := slotBeneathFrom_none t.slots level index 0 hj p (t.hSlotsLen ▸ hp) e
          (Nat.zero_le _) hs
        rw [eq_of_beq hq, hk] at hF; cases hF

end SeLe4n.Kernel.Architecture
