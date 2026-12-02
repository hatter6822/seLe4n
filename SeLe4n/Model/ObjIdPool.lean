-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Prelude

/-!
# A label's object-id range and its free ids

WS-SX SX53.1 (D87, revising D82): a retype no longer takes its new object's id
from the caller.  Each label owns a fixed, contiguous range of object ids,
configured at boot, and a retype draws the next free id of the range its
untyped lies in.  The free ids are a stack in an array whose size the boot
fixes (`ObjIdPool.free`), so drawing one is a pop — constant time, no
allocation — and the window of `count` objects a retype makes draws the top
`count` entries (`ObjIdPool.peek`).

Two facts are carried in the type, so no state invariant is needed for them:
every free id lies inside the range (`inRange`), and the free ids are distinct
(`nodup`).  The second is what lets a window's carves name distinct objects
(`ObjIdPool.peek_injective`).  That a free id names no object is a fact about
the state, not the pool, and is stated over the object table.
-/

namespace SeLe4n.Model

/-- **A label's object-id range `[base, base + size)` and its free ids**, a
stack whose top is the array's last entry. -/
structure ObjIdPool where
  base : Nat
  size : Nat
  free : Array SeLe4n.ObjId
  inRange : ∀ x ∈ free.toList, base ≤ x.toNat ∧ x.toNat < base + size
  nodup : free.toList.Nodup

namespace ObjIdPool

/-- The range holds `id`. -/
@[inline] def holds (p : ObjIdPool) (id : SeLe4n.ObjId) : Bool :=
  decide (p.base ≤ id.toNat) && decide (id.toNat < p.base + p.size)

/-- The number of free ids. -/
@[inline] def available (p : ObjIdPool) : Nat := p.free.size

/-- **The `i`-th id a window draws**: the stack's entry `i` below its top, or
`none` past the bottom. -/
@[inline] def peek (p : ObjIdPool) (i : Nat) : Option SeLe4n.ObjId :=
  if i < p.free.size then p.free[p.free.size - 1 - i]? else none

/-- **Draw the top id**: the pool without it.  `Array.pop` keeps the array's
storage, so a uniquely held pool is popped in place. -/
@[inline] def pop (p : ObjIdPool) : ObjIdPool where
  base := p.base
  size := p.size
  free := p.free.pop
  inRange x hx := p.inRange x (by
    rw [Array.toList_pop] at hx; exact (List.dropLast_sublist _).subset hx)
  nodup := by
    rw [Array.toList_pop]
    exact List.Nodup.sublist (List.dropLast_sublist _) p.nodup

/-- Draw the top `n` ids. -/
def popN (p : ObjIdPool) : Nat → ObjIdPool
  | 0 => p
  | n + 1 => (p.pop).popN n

/-- The pool of an empty range. -/
def empty (base : Nat) : ObjIdPool where
  base := base
  size := 0
  free := #[]
  inRange x hx := by simp at hx
  nodup := List.nodup_nil

/-- The ids of `[base, base + size)` that `present` does not hold, highest
first, so the stack's top is the lowest. -/
def rangeFreeIds (base size : Nat) (present : SeLe4n.ObjId → Bool) : List SeLe4n.ObjId :=
  (((List.range size).reverse.map fun i => SeLe4n.ObjId.ofNat (base + i)).filter
    fun x => !present x)

theorem rangeFreeIds_inRange {base size : Nat} {present : SeLe4n.ObjId → Bool}
    {x : SeLe4n.ObjId} (h : x ∈ rangeFreeIds base size present) :
    base ≤ x.toNat ∧ x.toNat < base + size := by
  simp only [rangeFreeIds, List.mem_filter, List.mem_map, List.mem_reverse,
    List.mem_range] at h
  obtain ⟨⟨i, hi, rfl⟩, _⟩ := h
  simp only [SeLe4n.ObjId.toNat, SeLe4n.ObjId.ofNat]
  omega

theorem rangeFreeIds_nodup (base size : Nat) (present : SeLe4n.ObjId → Bool) :
    (rangeFreeIds base size present).Nodup := by
  unfold rangeFreeIds
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_map, List.pairwise_reverse]
  refine (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp ?_
  intro a b hab h
  have := congrArg SeLe4n.ObjId.toNat h
  simp only [SeLe4n.ObjId.toNat, SeLe4n.ObjId.ofNat] at this
  omega

/-- **The boot's pool of the range `[base, base + size)`**: every id of it the
boot's objects (`present`) do not hold, free, the lowest on top. -/
def ofRange (base size : Nat) (present : SeLe4n.ObjId → Bool) : ObjIdPool where
  base := base
  size := size
  free := (rangeFreeIds base size present).toArray
  inRange x hx := rangeFreeIds_inRange (by simpa using hx)
  nodup := by simpa using rangeFreeIds_nodup base size present

@[simp] theorem pop_base (p : ObjIdPool) : p.pop.base = p.base := rfl
@[simp] theorem pop_size (p : ObjIdPool) : p.pop.size = p.size := rfl
@[simp] theorem pop_free (p : ObjIdPool) : p.pop.free = p.free.pop := rfl

theorem available_pop (p : ObjIdPool) : p.pop.available = p.available - 1 := by
  simp [available]

/-- A drawn id is one of the free ids. -/
theorem peek_mem {p : ObjIdPool} {i : Nat} {x : SeLe4n.ObjId} (h : p.peek i = some x) :
    x ∈ p.free.toList := by
  unfold peek at h
  split at h
  · rw [Array.getElem?_eq_getElem (by omega)] at h
    cases h
    exact Array.mem_toList_iff.mpr (Array.getElem_mem _)
  · cases h

/-- A drawn id lies inside the range. -/
theorem peek_inRange {p : ObjIdPool} {i : Nat} {x : SeLe4n.ObjId} (h : p.peek i = some x) :
    p.base ≤ x.toNat ∧ x.toNat < p.base + p.size :=
  p.inRange x (peek_mem h)

private theorem peek_injective_aux {p : ObjIdPool} {i j : Nat} {x : SeLe4n.ObjId}
    (hI : i < p.free.size) (hJ : j < p.free.size)
    (hi : p.free[p.free.size - 1 - i]? = some x) (hj : p.free[p.free.size - 1 - j]? = some x) :
    i = j := by
  rw [Array.getElem?_eq_getElem (by omega)] at hi hj
  have hEq : p.free[p.free.size - 1 - i] = p.free[p.free.size - 1 - j] :=
    (Option.some.inj hi).trans (Option.some.inj hj).symm
  have hN := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp p.nodup)
  rw [← Array.getElem_toList, ← Array.getElem_toList] at hEq
  rcases Nat.lt_trichotomy i j with hlt | heq | hlt
  · exact absurd hEq.symm (hN (p.free.size - 1 - j) (p.free.size - 1 - i)
      (by simp; omega) (by simp; omega) (by omega))
  · exact heq
  · exact absurd hEq (hN (p.free.size - 1 - i) (p.free.size - 1 - j)
      (by simp; omega) (by simp; omega) (by omega))

/-- **A window's draws are distinct**: two positions drawing one id are one
position, because the free ids are distinct (`nodup`). -/
theorem peek_injective {p : ObjIdPool} {i j : Nat} {x : SeLe4n.ObjId}
    (hi : p.peek i = some x) (hj : p.peek j = some x) : i = j := by
  unfold peek at hi hj
  by_cases hI : i < p.free.size
  · by_cases hJ : j < p.free.size
    · rw [if_pos hI] at hi
      rw [if_pos hJ] at hj
      exact peek_injective_aux hI hJ hi hj
    · rw [if_neg hJ] at hj; cases hj
  · rw [if_neg hI] at hi; cases hi

/-- Popping moves every draw up one position. -/
theorem peek_pop (p : ObjIdPool) (i : Nat) : p.pop.peek i = p.peek (i + 1) := by
  unfold peek
  simp only [pop_free, Array.size_pop]
  by_cases h : i + 1 < p.free.size
  · rw [if_pos (by omega), if_pos h, Array.getElem?_pop]
    rw [if_pos (by omega)]
    congr 1; omega
  · rw [if_neg (by omega), if_neg h]

/-- Drawing `n` ids moves every draw up `n` positions. -/
theorem peek_popN (p : ObjIdPool) (n i : Nat) : (p.popN n).peek i = p.peek (n + i) := by
  induction n generalizing p with
  | zero => simp [popN]
  | succ n ih => rw [popN, ih, peek_pop]; congr 1; omega

@[simp] theorem popN_base (p : ObjIdPool) (n : Nat) : (p.popN n).base = p.base := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [popN, ih, pop_base]

@[simp] theorem popN_size (p : ObjIdPool) (n : Nat) : (p.popN n).size = p.size := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [popN, ih, pop_size]

end ObjIdPool

-- ============================================================================
-- The pools of every range
-- ============================================================================

/-- **The pool whose range holds `id`**, by its index: the first such, and the
boot checks that the ranges are disjoint, so the only one. -/
@[inline] def poolIndexOf? (pools : Array ObjIdPool) (id : SeLe4n.ObjId) : Option Nat :=
  pools.findIdx? (·.holds id)

/-- **The id object `i` of a window carved out of the untyped `untypedId`
draws**: entry `i` below the top of the pool whose range holds the untyped's
id, or `none` when no range holds it or the pool has fewer than `i + 1` free
ids. -/
def drawnObjId? (pools : Array ObjIdPool) (untypedId : SeLe4n.ObjId) (i : Nat) :
    Option SeLe4n.ObjId :=
  match poolIndexOf? pools untypedId with
  | none => none
  | some k => match pools[k]? with
    | none => none
    | some p => p.peek i

/-- **The pools once a window of `n` objects carved out of `untypedId` has
drawn its ids**: that pool popped `n` times, every other as it was.
`Array.modify` takes the pool out of the array before it pops it, so a
uniquely held array is updated in place. -/
def drawObjIds (pools : Array ObjIdPool) (untypedId : SeLe4n.ObjId) (n : Nat) :
    Array ObjIdPool :=
  match poolIndexOf? pools untypedId with
  | none => pools
  | some k => pools.modify k (·.popN n)

/-- **A window's drawn ids are distinct**: two positions drawing one id are one
position. -/
theorem drawnObjId?_injective {pools : Array ObjIdPool} {untypedId x : SeLe4n.ObjId}
    {i j : Nat} (hi : drawnObjId? pools untypedId i = some x)
    (hj : drawnObjId? pools untypedId j = some x) : i = j := by
  unfold drawnObjId? at hi hj
  split at hi
  · cases hi
  · rename_i k _
    split at hi
    · cases hi
    · rename_i p hp
      simp only [*] at hj
      exact ObjIdPool.peek_injective hi hj

/-- **How many ids a window carved out of `untypedId` can draw**: the free ids
of the pool whose range holds the untyped's id, `0` when no range holds it. -/
def drawableObjIds (pools : Array ObjIdPool) (untypedId : SeLe4n.ObjId) : Nat :=
  match poolIndexOf? pools untypedId with
  | none => 0
  | some k => match pools[k]? with
    | none => 0
    | some p => p.available

/-- **The id object `i` of a window carved out of `untypedId` takes**: its draw
(`drawnObjId?`), read only below `drawableObjIds`, where it is always some id
(`drawnObjId?_eq_windowObjId`). -/
@[inline] def windowObjId (pools : Array ObjIdPool) (untypedId : SeLe4n.ObjId) (i : Nat) :
    SeLe4n.ObjId :=
  (drawnObjId? pools untypedId i).getD SeLe4n.ObjId.sentinel

/-- Below `drawableObjIds`, a window's draw is some id: `windowObjId`'s. -/
theorem drawnObjId?_eq_windowObjId {pools : Array ObjIdPool} {untypedId : SeLe4n.ObjId}
    {i : Nat} (h : i < drawableObjIds pools untypedId) :
    drawnObjId? pools untypedId i = some (windowObjId pools untypedId i) := by
  unfold windowObjId
  unfold drawableObjIds at h
  unfold drawnObjId?
  split
  · rename_i hk; rw [hk] at h; exact absurd h (Nat.not_lt_zero _)
  · rename_i k hk
    rw [hk] at h
    simp only at h ⊢
    split
    · rename_i hp; rw [hp] at h; exact absurd h (Nat.not_lt_zero _)
    · rename_i p hp
      rw [hp] at h
      simp only [ObjIdPool.available] at h
      unfold ObjIdPool.peek
      rw [if_pos h, Array.getElem?_eq_getElem (by omega)]
      rfl

/-- **A window's ids are distinct** below `drawableObjIds`. -/
theorem windowObjId_injective {pools : Array ObjIdPool} {untypedId : SeLe4n.ObjId}
    {i j : Nat} (hi : i < drawableObjIds pools untypedId) (hj : j < drawableObjIds pools untypedId)
    (h : windowObjId pools untypedId i = windowObjId pools untypedId j) : i = j :=
  drawnObjId?_injective (drawnObjId?_eq_windowObjId hi)
    ((drawnObjId?_eq_windowObjId hj).trans (congrArg some h.symm))

end SeLe4n.Model
