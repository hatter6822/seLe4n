-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Model.TableEntries

/-!
# Reading a table's entries at boot

WS-SX SX53.3 part 3.4: the boot reads a configured address space's top-level
entries twice — its object check refuses a root with a valid entry
(`TableEntries.allInvalid`), and its idle-slot check reads the object each
entry names (`Platform.Boot.topEntriesNameIdleSlotBelow`).  Each reads the 512
entries in place, one entry a turn, with no allocation.

The kernel cannot evaluate an entry array (`TableEntries.fresh` builds 8 KiB
byte by byte), so a proof about a concrete root reads its fresh entries through
`fresh_allInvalid` instead of evaluating them.
-/

namespace SeLe4n.Model.TableEntries

open SeLe4n.Kernel.Architecture (le64At)

/-- **Every entry below `n` is invalid**: both of its words zero. -/
def invalidBelow (t : TableEntries) : Nat → Bool
  | 0 => true
  | n + 1 => le64At t.bytes (entryOffset n) == 0 && le64At t.bytes (entryOffset n + 8) == 0 &&
      t.invalidBelow n

/-- **Every entry is invalid**: the 512 entries' words all zero. -/
def allInvalid (t : TableEntries) : Bool := t.invalidBelow 512

theorem invalidBelow_iff (t : TableEntries) (n : Nat) :
    t.invalidBelow n = true ↔ ∀ j, j < n → t.entryIs j 0 0 := by
  induction n with
  | zero => simp [invalidBelow]
  | succ n ih =>
    simp only [invalidBelow, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨⟨hd, he⟩, hr⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hr j hj
      · exact ⟨hd, he⟩
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun j hj => h j (Nat.lt_succ_of_lt hj)⟩

/-- Entry `j` reads as entry `j % 512`. -/
theorem entryIs_mod_iff (t : TableEntries) (j : Nat) (d e : UInt64) :
    t.entryIs (j % 512) d e ↔ t.entryIs j d e := by
  unfold entryIs entryOffset; rw [Nat.mod_mod]

/-- **An array the check admits has every entry invalid.** -/
theorem allInvalid_iff (t : TableEntries) : t.allInvalid = true ↔ ∀ j, t.entryIs j 0 0 := by
  unfold allInvalid
  rw [invalidBelow_iff]
  exact ⟨fun h j => (entryIs_mod_iff t j 0 0).1 (h _ (Nat.mod_lt _ (by decide))), fun h j _ => h j⟩

/-- **A fresh array passes the check**, read through `fresh_entryIs`, never
evaluated. -/
theorem fresh_allInvalid (u : Unit) : (fresh u).allInvalid = true :=
  (allInvalid_iff _).2 (fresh_entryIs u)

end SeLe4n.Model.TableEntries
