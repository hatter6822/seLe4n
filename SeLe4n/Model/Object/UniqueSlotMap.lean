-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Prelude
import SeLe4n.Kernel.RobinHood

/-! # `UniqueSlotMap V` — structural smart-constructor wrapper around `RHTable Slot V`

WS-RC R4.A (DEEP-MODEL-01): wrapper structure carrying the `invExtK`
extended invariant (no-duplicate-keys + `size < capacity` + `4 ≤ capacity`)
at construction time. Every smart constructor in this namespace
discharges the obligation via the corresponding
`RHTable._preserves_invExtK` lemma, so the structural property cannot be
regressed by future refactors without breaking elaboration.

The wrapper is **parametric over the value type** `V` so it can live in
`SeLe4n.Prelude`-import-only territory and be referenced from
`SeLe4n.Model.Object.Types` (which defines `Capability`) without an
import cycle. The kernel-facing specialisation is
`UniqueSlotMap Capability` — used as the type of `CNode.slots`.

## Operational vs. proof-side API

* Operational sites (kernel transitions) use `empty`, `insert`, `erase`,
  `filter`, and `ofListWF` (boot/initial state). The smart constructors
  discharge `invExtK` inline.
* Proof sites (preservation theorems) destructure `.table` to recover the
  underlying `RHTable` for pattern-matching tactics, or rely on the
  `CoeHead` coercion for dot-notation forwarding.
-/

namespace SeLe4n

open SeLe4n.Kernel.RobinHood

/-- WS-RC R4.A: wrapper around `RHTable Slot V` carrying `invExtK`
    invariantly. -/
structure UniqueSlotMap (V : Type) where
  table : RHTable SeLe4n.Slot V
  hWF   : table.invExtK

namespace UniqueSlotMap

variable {V : Type}

/-! ## Smart constructors -/

/-- The empty slot map at capacity 16 (the default kernel CNode capacity).
    `invExtK` is discharged via `RHTable.empty_invExtK`. -/
@[inline] def empty : UniqueSlotMap V :=
  ⟨RHTable.empty 16, RHTable.empty_invExtK 16 (by omega)⟩

/-- Insert preserves `invExtK` via `RHTable.insert_preserves_invExtK`. -/
@[inline] def insert (u : UniqueSlotMap V) (s : SeLe4n.Slot) (c : V) :
    UniqueSlotMap V :=
  ⟨u.table.insert s c, u.table.insert_preserves_invExtK s c u.hWF⟩

/-- Erase preserves `invExtK` via `RHTable.erase_preserves_invExtK`. -/
@[inline] def erase (u : UniqueSlotMap V) (s : SeLe4n.Slot) : UniqueSlotMap V :=
  ⟨u.table.erase s, u.table.erase_preserves_invExtK s u.hWF⟩

/-- Filter preserves `invExtK` via `RHTable.filter_preserves_invExtK`. -/
@[inline] def filter (u : UniqueSlotMap V)
    (f : SeLe4n.Slot → V → Bool) : UniqueSlotMap V :=
  ⟨u.table.filter f, u.table.filter_preserves_invExtK f u.hWF⟩

/-- Build a `UniqueSlotMap` from a list of (slot, value) pairs by folding
    `insert`. Duplicates in the input list are resolved last-wins
    (matching the underlying `RHTable.insert` semantics). `invExtK` is
    preserved at every fold step via `insert_preserves_invExtK`. -/
@[inline] def ofListWF (xs : List (SeLe4n.Slot × V)) : UniqueSlotMap V :=
  xs.foldl (fun acc kv => acc.insert kv.1 kv.2) empty

/-! ## Read-only accessors

These exist as explicit `@[inline]` wrappers so dot-notation lookup finds
them in the `UniqueSlotMap` namespace before falling back through `CoeHead`
to the underlying `RHTable` namespace. Keeps elaboration fast on the
hot read-only paths. -/

@[inline] def get? (u : UniqueSlotMap V) (s : SeLe4n.Slot) : Option V :=
  u.table.get? s

@[inline] def size (u : UniqueSlotMap V) : Nat := u.table.size

@[inline] def fold {β : Type} (u : UniqueSlotMap V) (init : β)
    (f : β → SeLe4n.Slot → V → β) : β :=
  u.table.fold init f

@[inline] def toList (u : UniqueSlotMap V) :
    List (SeLe4n.Slot × V) := u.table.toList

/-! ## Instances -/

instance : CoeHead (UniqueSlotMap V) (RHTable SeLe4n.Slot V) where
  coe := UniqueSlotMap.table

instance [Repr V] : Repr (UniqueSlotMap V) where
  reprPrec u n := reprPrec u.table n

instance : Inhabited (UniqueSlotMap V) := ⟨empty⟩

/-- `cn.slots[s]?` notation: Lean resolves this via `GetElem?` (the `?`
    variant returning `Option`). The total-access `[s]` variant requires an
    `Inhabited V` witness for a default fallback; callers should prefer
    `[s]?` (the `Option`-returning form) which is total without Inhabited. -/
instance [Inhabited V] : GetElem? (UniqueSlotMap V) SeLe4n.Slot V (fun _ _ => True) where
  getElem  u s _ := (u.table.get? s).getD default
  getElem? u s   := u.table.get? s

/-! ## Forwarding `@[simp]` lemmas -/

@[simp] theorem table_empty : (empty : UniqueSlotMap V).table = RHTable.empty 16 := rfl

@[simp] theorem table_insert (u : UniqueSlotMap V) (s : SeLe4n.Slot) (c : V) :
    (u.insert s c).table = u.table.insert s c := rfl

@[simp] theorem table_erase (u : UniqueSlotMap V) (s : SeLe4n.Slot) :
    (u.erase s).table = u.table.erase s := rfl

@[simp] theorem table_filter (u : UniqueSlotMap V)
    (f : SeLe4n.Slot → V → Bool) :
    (u.filter f).table = u.table.filter f := rfl

/-! ## Lookup lemmas

WS-ZA ZA5.3: what a lookup answers after each smart constructor, stated over
`get?` so a CNode's slot array can be shown to agree with its map. -/

theorem get?_empty (s : SeLe4n.Slot) : (empty : UniqueSlotMap V).get? s = none :=
  RHTable.getElem?_empty _ _ s

theorem get?_insert (u : UniqueSlotMap V) (k s : SeLe4n.Slot) (c : V) :
    (u.insert k c).get? s = if k = s then some c else u.get? s := by
  by_cases h : k = s
  · subst h; simp only [if_true]
    exact RHTable.get_after_insert_eq _ _ _ u.hWF.1
  · simp only [h, if_false]
    exact RHTable.get_after_insert_ne _ _ _ _ (by simpa using h) u.hWF.1

theorem get?_erase (u : UniqueSlotMap V) (k s : SeLe4n.Slot) :
    (u.erase k).get? s = if k = s then none else u.get? s := by
  by_cases h : k = s
  · subst h; simp only [if_true]
    exact RHTable.get_after_erase_eq _ _ u.hWF.1
  · simp only [h, if_false]
    exact RHTable.getElem?_erase_ne_K _ _ _ (by simpa using h) u.hWF

/-- An erase of a slot the map does not hold leaves the map as it was. -/
theorem erase_of_get?_eq_none (u : UniqueSlotMap V) (s : SeLe4n.Slot)
    (h : u.get? s = none) : u.erase s = u := by
  cases u with
  | mk t hWF =>
    simp only [erase, mk.injEq]
    exact RHTable.erase_of_get?_eq_none t s h

theorem get?_filter (u : UniqueSlotMap V) (f : SeLe4n.Slot → V → Bool)
    (s : SeLe4n.Slot) :
    (u.filter f).get? s = (u.get? s).filter (f s) := by
  show (u.table.filter f).get? s = (u.table.get? s).filter (f s)
  cases h : (u.table.filter f).get? s with
  | none =>
    cases h' : u.table.get? s with
    | none => rfl
    | some v =>
      by_cases hf : f s v = true
      · have := (RHTable.filter_getElem?_iff u.table f s v u.hWF.1).2 ⟨h', hf⟩
        rw [h] at this; cases this
      · simp [Option.filter, hf]
  | some v =>
    have ⟨h1, h2⟩ := (RHTable.filter_getElem?_iff u.table f s v u.hWF.1).1 h
    simp [h1, Option.filter, h2]

/-- A map built from a literal list whose slots all lie below `2 ^ rw` holds
nothing at or past `2 ^ rw`. -/
theorem get?_ofListWF_of_bounded (rw : Nat) (xs : List (SeLe4n.Slot × V))
    (h : xs.all (fun p => decide (p.1.toNat < 2 ^ rw)) = true) :
    ∀ s : SeLe4n.Slot, 2 ^ rw ≤ s.toNat → (ofListWF xs).get? s = none := by
  intro s hs
  unfold ofListWF
  suffices ∀ acc : UniqueSlotMap V, acc.get? s = none →
      (xs.foldl (fun acc kv => acc.insert kv.1 kv.2) acc).get? s = none from
    this _ (get?_empty s)
  induction xs with
  | nil => intro acc hAcc; simpa using hAcc
  | cons x xs ih =>
    intro acc hAcc
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.foldl_cons]
    apply ih h.2
    have hNe : x.1 ≠ s := by intro e; subst e; omega
    rw [get?_insert]; simp [hNe, hAcc]

/-! ## Witness theorems for the WS-RC R4.A discharge index -/

/-- WS-RC R4.A / DEEP-MODEL-01: every `UniqueSlotMap` has unique keys
    structurally; the witness theorem codifies the discharge-index closure. -/
theorem keys_unique (u : UniqueSlotMap V) : u.table.invExtK := u.hWF

end UniqueSlotMap
end SeLe4n

namespace SeLe4n.Kernel

-- Cross-reference: docs/audits/AUDIT_v0.30.11_WORKSTREAM_PLAN.md §8.3 (Track A)

end SeLe4n.Kernel
