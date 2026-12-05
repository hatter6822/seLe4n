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

WS-SX SX53.2 part 6 (D88): a pool also carries its label's slots of the ASID
pool table, `[asidSlotBase, asidSlotBase + asidSlotCount)`, which the boot fills
from the configured slot ranges (`PlatformConfig.asidSlotRanges`, index-aligned
with the id ranges).  `ARM_ASIDControl_MakePool` makes its pool in the first
free slot of the range of the pool whose id range holds the untyped, so one
owner says which label a range of slots belongs to, the same owner that says
which label a range of ids belongs to.  A pool of a label with no slot range
has a count of `0`, and that label makes no pool.

Two facts are carried in the type, so no state invariant is needed for them:
every free id lies inside the range (`inRange`), and the free ids are distinct
(`nodup`).  The second is what lets a window's carves name distinct objects
(`ObjIdPool.peek_injective`).  That a free id names no object is a fact about
the state, not the pool, and is stated over the object table.
-/

namespace SeLe4n.Model

/-- **A label's object-id range `[base, base + size)` and its free ids**, a
stack whose top is the array's last entry, with a byte per id of the range
(`member`) that is `1` exactly when the id is free, so a returned id is checked
for membership in constant time (`ObjIdPool.push`). -/
structure ObjIdPool where
  base : Nat
  size : Nat
  free : Array SeLe4n.ObjId
  member : ByteArray
  inRange : ∀ x ∈ free.toList, base ≤ x.toNat ∧ x.toNat < base + size
  nodup : free.toList.Nodup
  memberSize : member.data.size = size
  memberAgrees : ∀ x : SeLe4n.ObjId, base ≤ x.toNat → x.toNat < base + size →
    (member.data[x.toNat - base]? = some 1 ↔ x ∈ free.toList)
  /-- The first slot of the ASID pool table this range's label owns (D88). -/
  asidSlotBase : Nat
  /-- How many slots of the ASID pool table this range's label owns, from
  `asidSlotBase`: `0` for a label with no slot range. -/
  asidSlotCount : Nat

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

/-- Two ids of one range at one offset are one id. -/
theorem eq_of_offset_eq {b : Nat} {x y : SeLe4n.ObjId} (hx : b ≤ x.toNat) (hy : b ≤ y.toNat)
    (h : x.toNat - b = y.toNat - b) : x = y := by
  have : x.toNat = y.toNat := by omega
  cases x; cases y
  simp only [SeLe4n.ObjId.toNat] at this
  subst this; rfl

/-- A distinct list's last entry is not among the entries before it. -/
theorem mem_dropLast_iff {l : List SeLe4n.ObjId} (hne : l ≠ []) (hnd : l.Nodup)
    {x : SeLe4n.ObjId} : x ∈ l.dropLast ↔ x ∈ l ∧ x ≠ l.getLast hne := by
  have hl := List.dropLast_concat_getLast hne
  have hnd' : (l.dropLast ++ [l.getLast hne]).Nodup := by rw [hl]; exact hnd
  obtain ⟨-, -, hd⟩ := List.nodup_append.mp hnd'
  constructor
  · intro hx
    exact ⟨(List.dropLast_sublist _).subset hx, hd x hx _ (List.mem_singleton_self _)⟩
  · rintro ⟨hx, hne'⟩
    rw [← hl] at hx
    rcases List.mem_append.mp hx with h | h
    · exact h
    · exact absurd (List.mem_singleton.mp h) hne'

/-- The top of a non-empty stack is its list's last entry. -/
theorem back!_eq_getLast {a : Array SeLe4n.ObjId} (hne : a.toList ≠ []) :
    a.back! = a.toList.getLast hne := by
  have hs : 0 < a.size := by
    rcases a with ⟨l⟩; cases l with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  rw [List.getLast_eq_getElem, Array.back!, Array.getElem!_eq_getD, Array.getD,
    dif_pos (by omega)]
  simp

/-- **Draw the top id**: the pool without it, its byte cleared.  `Array.pop`
keeps the array's storage and `ByteArray.set!` writes in place, so a uniquely
held pool is popped in place. -/
@[inline] def pop (p : ObjIdPool) : ObjIdPool where
  base := p.base
  size := p.size
  asidSlotBase := p.asidSlotBase
  asidSlotCount := p.asidSlotCount
  free := p.free.pop
  member := p.member.set! (p.free.back!.toNat - p.base) 0
  inRange x hx := p.inRange x (by
    rw [Array.toList_pop] at hx; exact (List.dropLast_sublist _).subset hx)
  nodup := by
    rw [Array.toList_pop]
    exact List.Nodup.sublist (List.dropLast_sublist _) p.nodup
  memberSize := by
    rcases p with ⟨_, _, _, ⟨d⟩, _, _, hS, _⟩
    simp only [ByteArray.set!, Array.set!, Array.size_setIfInBounds]; exact hS
  memberAgrees x h1 h2 := by
    rw [Array.toList_pop]
    have hData : (p.member.set! (p.free.back!.toNat - p.base) 0).data =
        p.member.data.setIfInBounds (p.free.back!.toNat - p.base) 0 := by
      rcases p with ⟨_, _, _, ⟨d⟩, _, _, _, _⟩; rfl
    rw [hData, Array.getElem?_setIfInBounds]
    by_cases hl : p.free.toList = []
    · rw [hl]
      have := p.memberAgrees x h1 h2
      rw [hl] at this
      split
      · split <;> simp
      · simpa using this
    · have hTop := p.inRange _ (List.getLast_mem hl)
      rw [mem_dropLast_iff hl p.nodup, back!_eq_getLast hl]
      split
      · next hj =>
        have hx : x = p.free.toList.getLast hl := eq_of_offset_eq h1 hTop.1 hj.symm
        split <;> simp [hx]
      · next hj =>
        have hx : x ≠ p.free.toList.getLast hl := fun e => hj (by rw [e])
        rw [p.memberAgrees x h1 h2]
        exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩

@[simp] theorem pop_base (p : ObjIdPool) : p.pop.base = p.base := rfl
@[simp] theorem pop_size (p : ObjIdPool) : p.pop.size = p.size := rfl
@[simp] theorem pop_free (p : ObjIdPool) : p.pop.free = p.free.pop := rfl
@[simp] theorem pop_asidSlotBase (p : ObjIdPool) : p.pop.asidSlotBase = p.asidSlotBase := rfl
@[simp] theorem pop_asidSlotCount (p : ObjIdPool) : p.pop.asidSlotCount = p.asidSlotCount := rfl

/-- **`pop` as compiled**: the top read before the stack is popped, so the pop
is the stack's last reader and `Array.pop` shrinks it in place (read after,
the top would keep the stack shared across the pop, which then copies it). -/
@[inline] def popCode (p : ObjIdPool) : ObjIdPool :=
  let top := p.free.back!
  { base := p.base
    size := p.size
    asidSlotBase := p.asidSlotBase
    asidSlotCount := p.asidSlotCount
    free := p.free.pop
    member := p.member.set! (top.toNat - p.base) 0
    inRange := p.pop.inRange
    nodup := p.pop.nodup
    memberSize := p.pop.memberSize
    memberAgrees := p.pop.memberAgrees }

@[csimp] theorem pop_eq_code : @pop = @popCode := rfl

/-- **`x` can be returned to the pool**: its range holds it and its byte says it
is not free.  Out of line, so the push's fields are read from the pool only
once it is handed over, and its stack and bytes are written in place. -/
@[noinline] def pushable (p : ObjIdPool) (x : SeLe4n.ObjId) : Bool :=
  decide (p.base ≤ x.toNat ∧ x.toNat < p.base + p.size ∧ p.member.get! (x.toNat - p.base) ≠ 1)

/-- **Return `x` to the pool**: pushed onto the stack with its byte set, when
the range holds it and it is not already free (its byte, read in constant
time); the pool as it was otherwise.  `Array.push` within the stack's storage
and `ByteArray.set!` write in place.  Out of line, so the pool it is handed
is its own parameter, taken out of the pools array (`Array.modify`), as
`popN` is. -/
@[noinline] def push (p : ObjIdPool) (x : SeLe4n.ObjId) : ObjIdPool :=
  if hp : p.pushable x then
    have h := of_decide_eq_true hp
    { base := p.base
      size := p.size
      asidSlotBase := p.asidSlotBase
      asidSlotCount := p.asidSlotCount
      free := p.free.push x
      member := p.member.set! (x.toNat - p.base) 1
      inRange y hy := by
        rw [Array.toList_push] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact p.inRange y hy
        · rw [List.mem_singleton.mp hy]; exact ⟨h.1, h.2.1⟩
      nodup := by
        rw [Array.toList_push]
        refine List.nodup_append.mpr ⟨p.nodup, by simp, ?_⟩
        intro a ha b hb e
        rw [List.mem_singleton.mp hb] at e
        rw [e] at ha
        have hIn : x.toNat - p.base < p.member.data.size := by rw [p.memberSize]; omega
        apply h.2.2
        have := (p.memberAgrees x h.1 h.2.1).mpr ha
        rw [Array.getElem?_eq_getElem hIn] at this
        rcases p with ⟨_, _, _, ⟨d⟩, _, _, _, _⟩
        simp only [ByteArray.get!, Array.getElem!_eq_getD, Array.getD, dif_pos hIn]
        exact Option.some.inj this
      memberSize := by
        rcases p with ⟨_, _, _, ⟨d⟩, _, _, hS, _⟩
        simp only [ByteArray.set!, Array.set!, Array.size_setIfInBounds]; exact hS
      memberAgrees y h1 h2 := by
        have hData : (p.member.set! (x.toNat - p.base) 1).data =
            p.member.data.setIfInBounds (x.toNat - p.base) 1 := by
          rcases p with ⟨_, _, _, ⟨d⟩, _, _, _, _⟩; rfl
        rw [hData, Array.getElem?_setIfInBounds, Array.toList_push, List.mem_append,
          List.mem_singleton]
        split
        · next hj =>
          have hy : y = x := eq_of_offset_eq h1 h.1 hj.symm
          have hIn : x.toNat - p.base < p.member.data.size := by rw [p.memberSize]; omega
          rw [if_pos hIn]
          simp [hy]
        · next hj =>
          have hy : y ≠ x := fun e => hj (by rw [e])
          rw [p.memberAgrees y h1 h2]
          simp [hy] }
  else p

/-- Draw the top `n` ids. -/
def popN (p : ObjIdPool) : Nat → ObjIdPool
  | 0 => p
  | n + 1 => (p.pop).popN n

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

/-- **The byte per id of `[base, base + size)`**: `1` for an id `present` does
not hold, `0` for one it does. -/
def rangeMember (base size : Nat) (present : SeLe4n.ObjId → Bool) : ByteArray :=
  ⟨((List.range size).map fun i =>
    if present (SeLe4n.ObjId.ofNat (base + i)) then (0 : UInt8) else 1).toArray⟩

theorem rangeMember_agrees {base size : Nat} {present : SeLe4n.ObjId → Bool}
    {x : SeLe4n.ObjId} (h1 : base ≤ x.toNat) (h2 : x.toNat < base + size) :
    (rangeMember base size present).data[x.toNat - base]? = some 1 ↔
      x ∈ rangeFreeIds base size present := by
  have hx : SeLe4n.ObjId.ofNat (base + (x.toNat - base)) = x := by
    cases x; simp only [SeLe4n.ObjId.ofNat, SeLe4n.ObjId.toNat] at *; congr 1; omega
  simp only [rangeMember, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_range (show x.toNat - base < size by omega), Option.map_some, hx,
    rangeFreeIds, List.mem_filter, List.mem_map, List.mem_reverse, List.mem_range]
  constructor
  · intro h
    refine ⟨⟨x.toNat - base, by omega, hx⟩, ?_⟩
    cases hp : present x <;> simp_all
  · rintro ⟨-, hp⟩
    cases hq : present x <;> simp_all

/-- **The pool of the range `[base, base + size)`**, its stack and its bytes
handed in, each equal to the range's ids that `present` does not hold
(`rangeFreeIds`, `rangeMember`): what lets a builder compute them in loops. -/
def ofRangeWith (base size : Nat) (asidSlots : Nat × Nat) (present : SeLe4n.ObjId → Bool)
    (free : Array SeLe4n.ObjId) (member : ByteArray)
    (hF : free = (rangeFreeIds base size present).toArray)
    (hM : member = rangeMember base size present) : ObjIdPool where
  base := base
  size := size
  asidSlotBase := asidSlots.1
  asidSlotCount := asidSlots.2
  free := free
  member := member
  inRange x hx := rangeFreeIds_inRange (by subst hF; simpa using hx)
  nodup := by subst hF; simpa using rangeFreeIds_nodup base size present
  memberSize := by subst hM; simp [rangeMember]
  memberAgrees x h1 h2 := by
    subst hF hM; rw [rangeMember_agrees h1 h2, List.toList_toArray]

/-- **The boot's pool of the range `[base, base + size)`**: every id of it the
boot's objects (`present`) do not hold, free, the lowest on top; its label's
ASID pool-table slots `asidSlots` (base and count). -/
def ofRange (base size : Nat) (asidSlots : Nat × Nat) (present : SeLe4n.ObjId → Bool) :
    ObjIdPool :=
  ofRangeWith base size asidSlots present _ _ rfl rfl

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

/-- **A drawn id is free.** -/
theorem peek_mem {p : ObjIdPool} {i : Nat} {x : SeLe4n.ObjId} (h : p.peek i = some x) :
    x ∈ p.free.toList := by
  unfold peek at h
  split at h
  · rw [Array.getElem?_eq_getElem (by omega)] at h
    rw [← Option.some.inj h]; exact Array.getElem_mem_toList _
  · cases h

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

@[simp] theorem popN_base (p : ObjIdPool) : ∀ n, (p.popN n).base = p.base
  | 0 => rfl
  | n + 1 => popN_base p.pop n

@[simp] theorem popN_size (p : ObjIdPool) : ∀ n, (p.popN n).size = p.size
  | 0 => rfl
  | n + 1 => popN_size p.pop n

@[simp] theorem popN_asidSlotBase (p : ObjIdPool) :
    ∀ n, (p.popN n).asidSlotBase = p.asidSlotBase
  | 0 => rfl
  | n + 1 => popN_asidSlotBase p.pop n

@[simp] theorem popN_asidSlotCount (p : ObjIdPool) :
    ∀ n, (p.popN n).asidSlotCount = p.asidSlotCount
  | 0 => rfl
  | n + 1 => popN_asidSlotCount p.pop n

/-- **`n` draws keep the stack's bottom**: the free ids below its top `n`. -/
theorem popN_free_toList (p : ObjIdPool) :
    ∀ n, (p.popN n).free.toList = p.free.toList.take (p.free.size - n)
  | 0 => by show p.free.toList = _; rw [← Array.length_toList, Nat.sub_zero, List.take_length]
  | n + 1 => by
    show (p.pop.popN n).free.toList = _
    rw [popN_free_toList p.pop n, pop_free, Array.toList_pop, List.dropLast_eq_take,
      List.take_take, Array.size_pop, Array.length_toList]
    congr 1; omega

/-- An id still free after `n` draws was free before them. -/
theorem mem_popN_free {p : ObjIdPool} {n : Nat} {x : SeLe4n.ObjId}
    (h : x ∈ (p.popN n).free.toList) : x ∈ p.free.toList := by
  rw [popN_free_toList] at h; exact List.mem_of_mem_take h

/-- **A drawn id is no longer free**: the `i`-th id below the top, `i < n`, is
not among the free ids `n` draws leave, because the free ids are distinct. -/
theorem peek_not_mem_popN {p : ObjIdPool} {n i : Nat} {x : SeLe4n.ObjId} (hi : i < n)
    (hx : p.peek i = some x) : x ∉ (p.popN n).free.toList := by
  rw [popN_free_toList]
  intro hm
  unfold peek at hx
  split at hx
  · next hI =>
    rw [Array.getElem?_eq_getElem (by omega)] at hx
    obtain ⟨j, hj, e⟩ := List.mem_take_iff_getElem.mp hm
    have hj' : j < p.free.size - n := by simp at hj; omega
    have hE : p.free.toList[j]'(by simp; omega) =
        p.free.toList[p.free.size - 1 - i]'(by simp; omega) := by
      rw [e, Array.getElem_toList]; exact (Option.some.inj hx).symm
    have hN := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp p.nodup)
    exact hN j (p.free.size - 1 - i) (by simp; omega) (by simp; omega) (by omega) hE
  · cases hx

@[simp] theorem push_base (p : ObjIdPool) (x : SeLe4n.ObjId) : (p.push x).base = p.base := by
  unfold push; split <;> rfl

@[simp] theorem push_size (p : ObjIdPool) (x : SeLe4n.ObjId) : (p.push x).size = p.size := by
  unfold push; split <;> rfl

@[simp] theorem push_asidSlotBase (p : ObjIdPool) (x : SeLe4n.ObjId) :
    (p.push x).asidSlotBase = p.asidSlotBase := by
  unfold push; split <;> rfl

@[simp] theorem push_asidSlotCount (p : ObjIdPool) (x : SeLe4n.ObjId) :
    (p.push x).asidSlotCount = p.asidSlotCount := by
  unfold push; split <;> rfl

/-- An id free after a return was free before it, or is the returned id. -/
theorem mem_push_free {p : ObjIdPool} {x y : SeLe4n.ObjId} (h : y ∈ (p.push x).free.toList) :
    y ∈ p.free.toList ∨ y = x := by
  unfold push at h
  split at h
  · simpa only [Array.toList_push, List.mem_append, List.mem_singleton] using h
  · exact Or.inl h

end ObjIdPool

-- ============================================================================
-- The pools of every range
-- ============================================================================

/-- **The pool whose range holds `id`**, by its index: the first such, and the
boot checks that the ranges are disjoint, so the only one. -/
@[inline] def poolIndexOf? (pools : Array ObjIdPool) (id : SeLe4n.ObjId) : Option Nat :=
  pools.findIdx? (·.holds id)

/-- **`poolIndexOf?` as compiled, as a word**: an explicit walk over the
indices from `i`, at most `fuel` of them, answering the first index whose range
holds `id`, or `pools.size` for none.  `Array.findIdx?`'s predicate captures
`id`, so it allocates a closure on every call, and an `Option` answer allocates
its `some`; this loop reads each pool's range in place and allocates nothing
(`poolIndexOf?_eq_word`). -/
def poolIndexWord (pools : Array ObjIdPool) (id : SeLe4n.ObjId) : Nat → Nat → Nat
  | 0, _ => pools.size
  | fuel + 1, i =>
    if h : i < pools.size then
      if pools[i].holds id then i else poolIndexWord pools id fuel (i + 1)
    else pools.size

theorem poolIndexWord_eq (l : List ObjIdPool) (id : SeLe4n.ObjId) :
    ∀ fuel i, fuel + i = l.length →
      (if poolIndexWord l.toArray id fuel i < l.length
        then some (poolIndexWord l.toArray id fuel i) else none) =
        ((l.drop i).findIdx? (·.holds id)).map (· + i)
  | 0, i, h => by simp [poolIndexWord, show i = l.length by omega]
  | fuel + 1, i, h => by
    have hi : i < l.length := by omega
    unfold poolIndexWord
    rw [dif_pos (by simpa using hi), List.drop_eq_getElem_cons hi, List.findIdx?_cons]
    simp only [List.getElem_toArray]
    split
    · simp
    · rw [poolIndexWord_eq l id fuel (i + 1) (by omega), Option.map_map]
      congr 1; funext j; simp only [Function.comp_apply]; omega

/-- **`poolIndexOf?` is the word walk**: the index it answers, when below the
pools' count. -/
theorem poolIndexOf?_eq_word (pools : Array ObjIdPool) (id : SeLe4n.ObjId) :
    poolIndexOf? pools id =
      if poolIndexWord pools id pools.size 0 < pools.size
        then some (poolIndexWord pools id pools.size 0) else none := by
  rcases pools with ⟨l⟩
  have h := poolIndexWord_eq l id l.length 0 (by simp)
  rw [show (⟨l⟩ : Array ObjIdPool) = l.toArray from rfl, List.size_toArray, h]
  simp [poolIndexOf?]

/-- **`poolIndexOf?` as compiled**: the word walk, its answer wrapped, so
every body that still reads `poolIndexOf?` runs the closure-free walk
(`poolIndexOf?_eq_code`); the kernel's draws and returns read the word itself
(`windowObjIdCode` and its siblings below). -/
@[inline] def poolIndexOfCode (pools : Array ObjIdPool) (id : SeLe4n.ObjId) : Option Nat :=
  let w := poolIndexWord pools id pools.size 0
  if w < pools.size then some w else none

@[csimp] theorem poolIndexOf?_eq_code : @poolIndexOf? = @poolIndexOfCode := by
  funext pools id; exact poolIndexOf?_eq_word pools id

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

/-- **The pools once the deleted object `x`'s id is returned**: pushed onto
the pool whose range holds it, when it is not already free there
(`ObjIdPool.push`, a constant-time membership read), every other pool as it
was.  `Array.modify` updates a uniquely held array in place. -/
def returnObjId (pools : Array ObjIdPool) (x : SeLe4n.ObjId) : Array ObjIdPool :=
  match poolIndexOf? pools x with
  | none => pools
  | some k => pools.modify k (·.push x)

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
def windowObjId (pools : Array ObjIdPool) (untypedId : SeLe4n.ObjId) (i : Nat) :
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

-- ============================================================================
-- The compiled forms: closure-free and `Option`-free
-- ============================================================================

/-- **`windowObjId` as compiled**: the word walk's pool, its entry `i` below
the top read in place, the sentinel past either end (`windowObjId_eq_code`). -/
@[inline] def windowObjIdCode (pools : Array ObjIdPool) (untypedId : SeLe4n.ObjId)
    (i : Nat) : SeLe4n.ObjId :=
  let k := poolIndexWord pools untypedId pools.size 0
  if hk : k < pools.size then
    let p := pools[k]
    if hi : i < p.free.size then p.free[p.free.size - 1 - i] else SeLe4n.ObjId.sentinel
  else SeLe4n.ObjId.sentinel

@[csimp] theorem windowObjId_eq_code : @windowObjId = @windowObjIdCode := by
  funext pools u i
  unfold windowObjId windowObjIdCode drawnObjId?
  rw [poolIndexOf?_eq_word]
  by_cases hk : poolIndexWord pools u pools.size 0 < pools.size
  · simp only [if_pos hk, dif_pos hk, Array.getElem?_eq_getElem hk, ObjIdPool.peek]
    by_cases hi : i < pools[poolIndexWord pools u pools.size 0].free.size
    · rw [if_pos hi, dif_pos hi, Array.getElem?_eq_getElem (by omega)]; rfl
    · rw [if_neg hi, dif_neg hi]; rfl
  · simp only [if_neg hk, dif_neg hk]; rfl

/-- **`drawableObjIds` as compiled.** -/
@[inline] def drawableObjIdsCode (pools : Array ObjIdPool) (untypedId : SeLe4n.ObjId) : Nat :=
  let k := poolIndexWord pools untypedId pools.size 0
  if hk : k < pools.size then pools[k].free.size else 0

@[csimp] theorem drawableObjIds_eq_code : @drawableObjIds = @drawableObjIdsCode := by
  funext pools u
  unfold drawableObjIds drawableObjIdsCode
  rw [poolIndexOf?_eq_word]
  by_cases hk : poolIndexWord pools u pools.size 0 < pools.size
  · simp only [if_pos hk, dif_pos hk, Array.getElem?_eq_getElem hk]; rfl
  · simp only [if_neg hk, dif_neg hk]

/-- **`drawObjIds` as compiled.** -/
@[noinline] def drawObjIdsCode (pools : Array ObjIdPool) (untypedId : SeLe4n.ObjId) (n : Nat) :
    Array ObjIdPool :=
  let k := poolIndexWord pools untypedId pools.size 0
  if k < pools.size then pools.modify k (·.popN n) else pools

@[csimp] theorem drawObjIds_eq_code : @drawObjIds = @drawObjIdsCode := by
  funext pools u n
  unfold drawObjIds drawObjIdsCode
  rw [poolIndexOf?_eq_word]
  by_cases hk : poolIndexWord pools u pools.size 0 < pools.size
  · simp only [if_pos hk]
  · simp only [if_neg hk]

/-- **`returnObjId` as compiled.** -/
@[noinline] def returnObjIdCode (pools : Array ObjIdPool) (x : SeLe4n.ObjId) : Array ObjIdPool :=
  let k := poolIndexWord pools x pools.size 0
  if k < pools.size then pools.modify k (·.push x) else pools

@[csimp] theorem returnObjId_eq_code : @returnObjId = @returnObjIdCode := by
  funext pools x
  unfold returnObjId returnObjIdCode
  rw [poolIndexOf?_eq_word]
  by_cases hk : poolIndexWord pools x pools.size 0 < pools.size
  · simp only [if_pos hk]
  · simp only [if_neg hk]

-- ============================================================================
-- What a draw and a return change of the pools
-- ============================================================================

/-- **The pools after a draw, pool by pool**: the untyped's pool drawn `n`
times, every other as it was. -/
theorem drawObjIds_getElem? (pools : Array ObjIdPool) (untypedId : SeLe4n.ObjId) (n k : Nat) :
    (drawObjIds pools untypedId n)[k]? =
      (pools[k]?).map fun p => if poolIndexOf? pools untypedId = some k then p.popN n else p := by
  unfold drawObjIds
  split
  · next h => simp [h]
  · next k' h =>
    rw [Array.getElem?_modify, h]
    by_cases e : k' = k
    · subst e; simp
    · simp [e]

/-- **The pools after a return, pool by pool**: the pool whose range holds
`x` with `x` pushed, every other as it was. -/
theorem returnObjId_getElem? (pools : Array ObjIdPool) (x : SeLe4n.ObjId) (k : Nat) :
    (returnObjId pools x)[k]? =
      (pools[k]?).map fun p => if poolIndexOf? pools x = some k then p.push x else p := by
  unfold returnObjId
  split
  · next h => simp [h]
  · next k' h =>
    rw [Array.getElem?_modify, h]
    by_cases e : k' = k
    · subst e; simp
    · simp [e]

/-- **A pool's range**, `(base, size)`, and its label's ASID pool-table slots,
`(asidSlotBase, asidSlotCount)`: what a draw and a return never move. -/
@[inline] def ObjIdPool.extent (p : ObjIdPool) : Nat × Nat × Nat × Nat :=
  (p.base, p.size, p.asidSlotBase, p.asidSlotCount)

/-- **A draw keeps every pool's range.** -/
theorem drawObjIds_extent (pools : Array ObjIdPool) (untypedId : SeLe4n.ObjId) (n k : Nat) :
    ((drawObjIds pools untypedId n)[k]?).map ObjIdPool.extent = (pools[k]?).map ObjIdPool.extent := by
  rw [drawObjIds_getElem?, Option.map_map]
  congr 1; funext p; simp only [Function.comp_apply, ObjIdPool.extent]; split <;> simp

/-- **A return keeps every pool's range.** -/
theorem returnObjId_extent (pools : Array ObjIdPool) (x : SeLe4n.ObjId) (k : Nat) :
    ((returnObjId pools x)[k]?).map ObjIdPool.extent = (pools[k]?).map ObjIdPool.extent := by
  rw [returnObjId_getElem?, Option.map_map]
  congr 1; funext p; simp only [Function.comp_apply, ObjIdPool.extent]; split <;> simp

-- ============================================================================
-- How many ids the pools hold free
-- ============================================================================

/-- **WS-SX SX53.1 part 3 (D87): how many ids the pools hold free**, all ranges
together: the objects a retype can still add. -/
def idPoolsFreeCount (pools : Array ObjIdPool) : Nat :=
  (pools.toList.map fun p => p.free.size).sum

/-- A sum over a list with one entry rewritten moves by that entry's change. -/
theorem sum_map_modify {α : Type} (g : α → Nat) (f : α → α) :
    ∀ (l : List α) (k : Nat) (p : α), l[k]? = some p →
      ((l.modify k f).map g).sum + g p = (l.map g).sum + g (f p)
  | [], _, _, h => by simp at h
  | a :: l, 0, p, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.modify_zero_cons, List.map_cons, List.sum_cons]
    omega
  | a :: l, k + 1, p, h => by
    simp only [List.getElem?_cons_succ] at h
    have := sum_map_modify g f l k p h
    simp only [List.modify_succ_cons, List.map_cons, List.sum_cons]
    omega

/-- Popping `n` ids leaves `n` fewer free, or none. -/
theorem ObjIdPool.popN_free_size (p : ObjIdPool) (n : Nat) :
    (p.popN n).free.size = p.free.size - n := by
  rw [← Array.length_toList, ObjIdPool.popN_free_toList, List.length_take,
    Array.length_toList]
  omega

/-- A return frees at most the one id it returns. -/
theorem ObjIdPool.push_free_size_le (p : ObjIdPool) (x : SeLe4n.ObjId) :
    (p.push x).free.size ≤ p.free.size + 1 := by
  unfold ObjIdPool.push
  split
  · simp
  · omega

/-- **A window's draw takes exactly its ids out of the pools**: below
`drawableObjIds`, the pools hold `n` fewer free ids. -/
theorem drawObjIds_freeCount {pools : Array ObjIdPool} {untypedId : SeLe4n.ObjId} {n : Nat}
    (h : n ≤ drawableObjIds pools untypedId) :
    idPoolsFreeCount (drawObjIds pools untypedId n) + n = idPoolsFreeCount pools := by
  unfold drawableObjIds at h
  unfold drawObjIds idPoolsFreeCount
  split
  · next hk => rw [hk] at h; simp only [Nat.le_zero] at h; subst h; rfl
  · next k hk =>
    rw [hk] at h
    simp only at h
    rw [Array.toList_modify]
    cases hp : pools[k]? with
    | none =>
      rw [hp] at h; simp only [Nat.le_zero] at h; subst h
      rw [List.modify_eq_self (by
        have := Array.getElem?_eq_none_iff.mp hp; simpa using this)]
      rfl
    | some p =>
      rw [hp] at h
      simp only [ObjIdPool.available] at h
      have hl : pools.toList[k]? = some p := by simpa using hp
      have := sum_map_modify (fun q : ObjIdPool => q.free.size) (·.popN n) pools.toList k p hl
      simp only [ObjIdPool.popN_free_size] at this
      omega

/-- **A return frees at most the id it returns.** -/
theorem returnObjId_freeCount_le (pools : Array ObjIdPool) (x : SeLe4n.ObjId) :
    idPoolsFreeCount (returnObjId pools x) ≤ idPoolsFreeCount pools + 1 := by
  unfold returnObjId idPoolsFreeCount
  split
  · omega
  · next k _ =>
    rw [Array.toList_modify]
    cases hp : pools.toList[k]? with
    | none =>
      rw [List.modify_eq_self (by simpa using List.getElem?_eq_none_iff.mp hp)]
      omega
    | some p =>
      have := sum_map_modify (fun q : ObjIdPool => q.free.size) (·.push x) pools.toList k p hp
      have := ObjIdPool.push_free_size_le p x
      simp only at *
      omega

end SeLe4n.Model
