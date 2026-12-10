-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

/-!
# Ghost sets and ghost maps

The proof-only sets and maps the theorems read: the ones the state carries
inside `Erased` (the object index set, the lifecycle's object-type map) and a
CNode's slot map, read from its slot array (`CNode.slots`).  Each is a plain
function: a set answers membership, a map answers a lookup, and a write is the
function rewritten at one key.  No well-formedness predicate rides along, so no
proof carries one.  Every operation is `noncomputable`, so none of them is ever
run, and none puts a constant in the kernel image.
-/

namespace SeLe4n

/-- **A ghost set**: membership, as a function. -/
def GhostSet (α : Type) : Type := α → Bool

/-- **A ghost map**: the lookup, as a function. -/
def GhostMap (α β : Type) : Type := α → Option β

namespace GhostSet

variable {α : Type}

/-- The set with no member. -/
noncomputable def empty : GhostSet α := fun _ => false

noncomputable instance : Inhabited (GhostSet α) := ⟨empty⟩
noncomputable instance : EmptyCollection (GhostSet α) := ⟨empty⟩

/-- Membership. -/
noncomputable def contains (s : GhostSet α) (a : α) : Bool := s a

@[simp] theorem contains_empty (a : α) : (empty : GhostSet α).contains a = false := rfl

@[simp] theorem contains_default (a : α) : (default : GhostSet α).contains a = false := rfl

variable [DecidableEq α]

/-- `s` with `a` added. -/
noncomputable def insert (s : GhostSet α) (a : α) : GhostSet α :=
  fun x => if x = a then true else s x

/-- `s` with `a` removed. -/
noncomputable def erase (s : GhostSet α) (a : α) : GhostSet α :=
  fun x => if x = a then false else s x

/-- The members of a list. -/
noncomputable def ofList (l : List α) : GhostSet α := fun x => decide (x ∈ l)

@[simp] theorem contains_insert_self (s : GhostSet α) (a : α) :
    (s.insert a).contains a = true := by
  simp [insert, contains]

theorem contains_insert_ne (s : GhostSet α) {a b : α} (h : a ≠ b) :
    (s.insert a).contains b = s.contains b := by
  simp [insert, contains, Ne.symm h]

@[simp] theorem contains_erase_self (s : GhostSet α) (a : α) :
    (s.erase a).contains a = false := by
  simp [erase, contains]

theorem contains_erase_ne (s : GhostSet α) {a b : α} (h : a ≠ b) :
    (s.erase a).contains b = s.contains b := by
  simp [erase, contains, Ne.symm h]

@[simp] theorem contains_ofList (l : List α) (a : α) :
    (ofList l).contains a = decide (a ∈ l) := rfl

end GhostSet

namespace GhostMap

variable {α β : Type}

/-- The map with no entry. -/
noncomputable def empty : GhostMap α β := fun _ => none

noncomputable instance : Inhabited (GhostMap α β) := ⟨empty⟩
noncomputable instance : EmptyCollection (GhostMap α β) := ⟨empty⟩

/-- The lookup. -/
noncomputable def get? (m : GhostMap α β) (a : α) : Option β := m a

noncomputable instance : GetElem? (GhostMap α β) α β (fun m a => (m a).isSome) where
  getElem m a h := (m a).get h
  getElem? m a := m a

@[simp] theorem getElem?_eq_get? (m : GhostMap α β) (a : α) : m[a]? = m.get? a := rfl

@[simp] theorem get?_empty (a : α) : (empty : GhostMap α β).get? a = none := rfl

@[simp] theorem get?_emptyCollection (a : α) : ({} : GhostMap α β).get? a = none := rfl

@[simp] theorem get?_default (a : α) : (default : GhostMap α β).get? a = none := rfl

/-- `m` keeping only the entries `f` keeps. -/
noncomputable def filter (m : GhostMap α β) (f : α → β → Bool) : GhostMap α β :=
  fun x => (m x).filter (f x)

theorem get?_filter (m : GhostMap α β) (f : α → β → Bool) (a : α) :
    (m.filter f).get? a = (m.get? a).filter (f a) := rfl

variable [DecidableEq α]

/-- `m` with `a` bound to `b`. -/
noncomputable def insert (m : GhostMap α β) (a : α) (b : β) : GhostMap α β :=
  fun x => if x = a then some b else m x

/-- `m` with `a` unbound. -/
noncomputable def erase (m : GhostMap α β) (a : α) : GhostMap α β :=
  fun x => if x = a then none else m x

@[simp] theorem get?_insert_self (m : GhostMap α β) (a : α) (b : β) :
    (m.insert a b).get? a = some b := by
  simp [insert, get?]

theorem get?_insert_ne (m : GhostMap α β) {a c : α} (b : β) (h : a ≠ c) :
    (m.insert a b).get? c = m.get? c := by
  simp [insert, get?, Ne.symm h]

@[simp] theorem get?_erase_self (m : GhostMap α β) (a : α) :
    (m.erase a).get? a = none := by
  simp [erase, get?]

theorem get?_erase_ne (m : GhostMap α β) {a c : α} (h : a ≠ c) :
    (m.erase a).get? c = m.get? c := by
  simp [erase, get?, Ne.symm h]

end GhostMap

end SeLe4n
