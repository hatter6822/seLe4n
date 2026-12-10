-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Service.Interface

/-!
# The interface registry

WS-SX SX53.3 part 3.7.4.2: the registry of interface specifications is an
array sorted by interface id, at most `maxInterfaces` entries, filled at boot
(`PlatformConfig.initialInterfaces`, checked against the bound by the boot).
A lookup is a binary search over the array: at most `log₂ 64 + 1 = 7` probes,
each one load, with no hash, no probe sequence and no resize.  The caller of
a service register names the interface by its id (the ABI's word), so the
array is keyed by that id rather than by a dense registration index.

The specification of a lookup is the first entry with the id
(`InterfaceRegistry.get?`, a `List.find?`); the compiled lookup is the binary
search (`InterfaceRegistry.search`), joined to it by `@[csimp]`
(`get?_eq_search`), which holds because the registry carries its ascending
order.  A presence check (`contains`) reads the search's index and builds
nothing.
-/

namespace SeLe4n.Model

/-- **The most interfaces the registry holds**, checked by the boot against
`PlatformConfig.initialInterfaces`.  A proof-only name: the compiled checks
(`insert`, `registerInterface`, `Boot.bootInterfacesWellFormed`) compare with
the literal, which `maxInterfaces_eq` ties to it, so the kernel image holds no
constant for it. -/
noncomputable def maxInterfaces : Nat := 64

/-- The literal the compiled checks compare with is the bound. -/
theorem maxInterfaces_eq : maxInterfaces = 64 := rfl

/-- The entries' ids strictly ascend, so no id is held twice. -/
abbrev IdsAscending (l : List InterfaceSpec) : Prop :=
  l.Pairwise (fun a b => a.ifaceId.val < b.ifaceId.val)

/-- **The interface registry**: the specifications, sorted by id, at most
`maxInterfaces` of them. -/
structure InterfaceRegistry where
  entries : Array InterfaceSpec
  ascending : IdsAscending entries.toList
  bounded : entries.size ≤ maxInterfaces

namespace InterfaceRegistry

/-- The registry with no interface.  Proof-only, as its notation `{}` is: the
compiled empty registry is the state's field default (`SystemState`), so the
kernel image holds no constant for it. -/
noncomputable def empty : InterfaceRegistry := ⟨#[], List.Pairwise.nil, Nat.zero_le _⟩

noncomputable instance : EmptyCollection InterfaceRegistry := ⟨empty⟩

/-- **The specification registered under `k`**: the first entry with that id.
The specification; the compiled lookup is the binary search (`search`,
`get?_eq_search`). -/
@[inline] def get? (r : InterfaceRegistry) (k : SeLe4n.InterfaceId) : Option InterfaceSpec :=
  r.entries.toList.find? (fun e => e.ifaceId.val == k.val)

@[simp] theorem get?_empty (k : SeLe4n.InterfaceId) : (empty : InterfaceRegistry).get? k = none := rfl

@[simp] theorem get?_emptyCollection (k : SeLe4n.InterfaceId) :
    ({} : InterfaceRegistry).get? k = none := rfl

/-- **The binary search** over `a[lo, hi)` for the id `k`: the index of the entry
holding it, or `a.size` when none in the window does. -/
def searchIndex (a : Array InterfaceSpec) (k : Nat) (lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if hm : mid < a.size then
      let v := a[mid].ifaceId.val
      if v = k then mid
      else if v < k then searchIndex a k (mid + 1) hi
      else searchIndex a k lo mid
    else a.size
  else a.size
  termination_by hi - lo
  decreasing_by all_goals omega

/-- The compiled lookup: the search's entry, `none` on a miss. -/
@[inline] def search (r : InterfaceRegistry) (k : SeLe4n.InterfaceId) : Option InterfaceSpec :=
  let i := searchIndex r.entries k.val 0 r.entries.size
  if h : i < r.entries.size then some r.entries[i] else none

/-- **Whether `k` is registered**, read off the search's index: no entry and
no `Option` is built. -/
@[inline] def contains (r : InterfaceRegistry) (k : SeLe4n.InterfaceId) : Bool :=
  decide (searchIndex r.entries k.val 0 r.entries.size < r.entries.size)

/-- Ascending ids, read by index. -/
theorem id_lt_of_lt {a : Array InterfaceSpec} (hA : IdsAscending a.toList) {i j : Nat}
    (hi : i < a.size) (hj : j < a.size) (hij : i < j) :
    a[i].ifaceId.val < a[j].ifaceId.val := by
  have := (List.pairwise_iff_getElem.mp hA) i j (by simpa using hi) (by simpa using hj) hij
  simpa using this

/-- **What the search answers**: an index holding `k`, or `a.size` when no entry
holds it, provided every entry below `lo` is below `k` and every entry from
`hi` is above it. -/
theorem searchIndex_spec {a : Array InterfaceSpec} (hA : IdsAscending a.toList) (k : Nat) :
    ∀ (lo hi : Nat), hi ≤ a.size →
      (∀ i (h : i < a.size), i < lo → a[i].ifaceId.val < k) →
      (∀ i (h : i < a.size), hi ≤ i → k < a[i].ifaceId.val) →
      (∀ i (h : i < a.size), searchIndex a k lo hi = i → a[i].ifaceId.val = k) ∧
      (a.size ≤ searchIndex a k lo hi → ∀ i (h : i < a.size), a[i].ifaceId.val ≠ k) := by
  intro lo hi hHi hBelow hAbove
  rw [searchIndex]
  by_cases hlt : lo < hi
  · rw [if_pos hlt]
    simp only
    have hm : (lo + hi) / 2 < a.size := by omega
    rw [dif_pos hm]
    by_cases he : a[(lo + hi) / 2].ifaceId.val = k
    · rw [if_pos he]
      exact ⟨fun i _ e => by subst e; exact he, fun h => absurd h (by omega)⟩
    · rw [if_neg he]
      by_cases hl : a[(lo + hi) / 2].ifaceId.val < k
      · rw [if_pos hl]
        refine searchIndex_spec hA k ((lo + hi) / 2 + 1) hi hHi (fun i h hi' => ?_) hAbove
        by_cases hie : i = (lo + hi) / 2
        · subst hie; exact hl
        · exact Nat.lt_trans (id_lt_of_lt hA h hm (by omega)) hl
      · rw [if_neg hl]
        refine searchIndex_spec hA k lo ((lo + hi) / 2) (by omega) hBelow (fun i h hi' => ?_)
        by_cases hie : i = (lo + hi) / 2
        · subst hie; omega
        · exact Nat.lt_of_lt_of_le (by omega) (Nat.le_of_lt (id_lt_of_lt hA hm h (by omega)))
  · rw [if_neg hlt]
    refine ⟨fun i h e => absurd (e ▸ h) (Nat.lt_irrefl _), fun _ i h => ?_⟩
    by_cases hi : i < lo
    · exact Nat.ne_of_lt (hBelow i h hi)
    · exact Nat.ne_of_gt (hAbove i h (by omega))
  termination_by lo hi => hi - lo
  decreasing_by all_goals omega

/-- The search over the whole array. -/
theorem searchIndex_full (r : InterfaceRegistry) (k : Nat) :
    (∀ i (h : i < r.entries.size), searchIndex r.entries k 0 r.entries.size = i →
      r.entries[i].ifaceId.val = k) ∧
    (r.entries.size ≤ searchIndex r.entries k 0 r.entries.size →
      ∀ i (h : i < r.entries.size), r.entries[i].ifaceId.val ≠ k) :=
  searchIndex_spec r.ascending k 0 _ (Nat.le_refl _) (fun _ _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h h' => absurd h (by omega))

/-- An index holding `k` is the first entry with `k`. -/
theorem get?_of_index (r : InterfaceRegistry) (k : SeLe4n.InterfaceId) (i : Nat)
    (h : i < r.entries.size) (hk : r.entries[i].ifaceId.val = k.val) :
    r.get? k = some r.entries[i] := by
  unfold get?
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp [hk], i, by simpa using h, by simp, fun j hj => ?_⟩
  have hjs : j < r.entries.size := Nat.lt_trans hj h
  have := id_lt_of_lt r.ascending hjs h hj
  simp only [Array.getElem_toList, Bool.not_eq_eq_eq_not, Bool.not_true,
    beq_eq_false_iff_ne, ne_eq]
  omega

/-- No entry holds `k`: no specification is registered under it. -/
theorem get?_of_none (r : InterfaceRegistry) (k : SeLe4n.InterfaceId)
    (h : ∀ i (h : i < r.entries.size), r.entries[i].ifaceId.val ≠ k.val) : r.get? k = none := by
  unfold get?
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  simp only [Array.length_toList] at hi
  simpa [beq_iff_eq] using h i hi

/-- **The compiled lookup is the specification's.** -/
@[csimp] theorem get?_eq_search : @get? = @search := by
  funext r k
  unfold search
  obtain ⟨hHit, hMiss⟩ := searchIndex_full r k.val
  dsimp only
  split
  · next h => exact get?_of_index r k _ h (hHit _ h rfl)
  · next h => exact get?_of_none r k (hMiss (Nat.le_of_not_lt h))

/-- **The presence check is the lookup's.** -/
theorem contains_eq_isSome (r : InterfaceRegistry) (k : SeLe4n.InterfaceId) :
    r.contains k = (r.get? k).isSome := by
  rw [get?_eq_search]
  unfold contains search
  dsimp only
  split <;> simp_all

/-- The lookup notation the proofs read.  Proof-only: compiled code asks
`get?` (compiled as `search`) or `contains`, so the kernel image holds no
constant for the instance. -/
noncomputable instance : GetElem? InterfaceRegistry SeLe4n.InterfaceId InterfaceSpec
    (fun r k => (r.get? k).isSome) where
  getElem r k h := (r.get? k).get h
  getElem? r k := r.get? k
  getElem! r k := (r.get? k).getD default

@[simp] theorem getElem?_eq_get? (r : InterfaceRegistry) (k : SeLe4n.InterfaceId) :
    r[k]? = r.get? k := rfl

/-- The presence check, stated over the lookup notation the proofs read. -/
theorem contains_eq_getElem?_isSome (r : InterfaceRegistry) (k : SeLe4n.InterfaceId) :
    r.contains k = r[k]?.isSome := by
  rw [getElem?_eq_get?, contains_eq_isSome]

/-! ## Registration (boot and builders only) -/

/-- `s` placed in its id's order: before the first entry with a larger id,
over an entry with its own id. -/
def insertAscending (s : InterfaceSpec) : List InterfaceSpec → List InterfaceSpec
  | [] => [s]
  | e :: l =>
    if s.ifaceId.val < e.ifaceId.val then s :: e :: l
    else if s.ifaceId.val = e.ifaceId.val then s :: l
    else e :: insertAscending s l

theorem mem_insertAscending {s x : InterfaceSpec} {l : List InterfaceSpec}
    (h : x ∈ insertAscending s l) : x = s ∨ x ∈ l := by
  induction l with
  | nil => simp [insertAscending] at h; exact Or.inl h
  | cons e l ih =>
    unfold insertAscending at h
    split at h
    · simp only [List.mem_cons] at h; rcases h with h | h | h <;> simp_all
    · split at h
      · simp only [List.mem_cons] at h; rcases h with h | h <;> simp_all
      · simp only [List.mem_cons] at h
        rcases h with h | h
        · exact Or.inr (by simp [h])
        · rcases ih h with h' | h' <;> simp_all

theorem insertAscending_ascending (s : InterfaceSpec) :
    ∀ {l : List InterfaceSpec}, IdsAscending l → IdsAscending (insertAscending s l)
  | [], _ => List.pairwise_singleton _ _
  | e :: l, h => by
    have ⟨hel, hl⟩ := List.pairwise_cons.mp h
    unfold insertAscending
    split
    · next hlt =>
      exact List.Pairwise.cons (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hlt
        · exact Nat.lt_trans hlt (hel x hx)) h
    · split
      · next _ heq => exact List.Pairwise.cons (fun x hx => heq ▸ hel x hx) hl
      · next hge hne =>
        refine List.Pairwise.cons (fun x hx => ?_) (insertAscending_ascending s hl)
        rcases mem_insertAscending hx with rfl | hx
        · omega
        · exact hel x hx

theorem find?_insertAscending (s : InterfaceSpec) (k : SeLe4n.InterfaceId) :
    ∀ {l : List InterfaceSpec}, IdsAscending l →
      (insertAscending s l).find? (fun e => e.ifaceId.val == k.val) =
        if s.ifaceId.val = k.val then some s else l.find? (fun e => e.ifaceId.val == k.val)
  | [], _ => by unfold insertAscending; by_cases h : s.ifaceId.val = k.val <;> simp [h]
  | e :: l, h => by
    have hl := (List.pairwise_cons.mp h).2
    unfold insertAscending
    split
    · by_cases hs : s.ifaceId.val = k.val <;> simp [hs]
    · split
      · next _ heq =>
        by_cases hs : s.ifaceId.val = k.val
        · simp [hs]
        · have he : ¬ e.ifaceId.val = k.val := fun h' => hs (heq.trans h')
          simp [hs, he]
      · next hge hne =>
        rw [List.find?_cons, find?_insertAscending s k hl]
        by_cases he : e.ifaceId.val = k.val
        · have hs : ¬ s.ifaceId.val = k.val := by omega
          have hb : (e.ifaceId.val == k.val) = true := by simpa using he
          simp [hb, hs]
        · have hb : (e.ifaceId.val == k.val) = false := by simpa using he
          by_cases hs : s.ifaceId.val = k.val <;> simp [hb, hs]

theorem length_insertAscending_le (s : InterfaceSpec) :
    ∀ l : List InterfaceSpec, (insertAscending s l).length ≤ l.length + 1
  | [] => by simp [insertAscending]
  | e :: l => by
    unfold insertAscending
    split
    · simp
    · split
      · simp
      · simpa using length_insertAscending_le s l

theorem length_insertAscending_of_mem (s : InterfaceSpec) :
    ∀ {l : List InterfaceSpec}, IdsAscending l →
      (l.find? (fun e => e.ifaceId.val == s.ifaceId.val)).isSome →
      (insertAscending s l).length = l.length
  | [], _, h => by simp at h
  | e :: l, hA, h => by
    have ⟨hel, hl⟩ := List.pairwise_cons.mp hA
    unfold insertAscending
    split
    · next hlt =>
      exfalso
      have hb : (e.ifaceId.val == s.ifaceId.val) = false := by simp; omega
      rw [List.find?_cons, hb] at h
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
      have hxm := List.mem_of_find?_eq_some hx
      have hxk := List.find?_some hx
      have := hel x hxm
      simp at hxk; omega
    · split
      · simp
      · next hge hne =>
        have hb : (e.ifaceId.val == s.ifaceId.val) = false := by simp; omega
        rw [List.find?_cons, hb] at h
        simpa using length_insertAscending_of_mem s hl h

/-- **Register `s`**: placed in its id's order, over the entry already holding
its id; a registry with `maxInterfaces` interfaces and none under `s`'s id is
left as it was (the boot checks the bound first,
`Boot.bootInterfacesWellFormed`). -/
def insert (r : InterfaceRegistry) (s : InterfaceSpec) : InterfaceRegistry :=
  if h : (insertAscending s r.entries.toList).length ≤ 64 then
    ⟨(insertAscending s r.entries.toList).toArray,
      by simpa using insertAscending_ascending s r.ascending,
      by rw [maxInterfaces_eq]; simpa using h⟩
  else r

/-- A registry with room takes `s`. -/
theorem insert_room (r : InterfaceRegistry) (s : InterfaceSpec)
    (h : r.entries.size < maxInterfaces ∨ (r.get? s.ifaceId).isSome) :
    (insertAscending s r.entries.toList).length ≤ maxInterfaces := by
  rcases h with h | h
  · have := length_insertAscending_le s r.entries.toList
    simp only [Array.length_toList] at this; omega
  · rw [length_insertAscending_of_mem s r.ascending h]
    simpa using r.bounded

/-- **A lookup after a registration with room.** -/
theorem get?_insert (r : InterfaceRegistry) (s : InterfaceSpec) (k : SeLe4n.InterfaceId)
    (h : r.entries.size < maxInterfaces ∨ (r.get? s.ifaceId).isSome) :
    (r.insert s).get? k = if s.ifaceId = k then some s else r.get? k := by
  unfold insert
  rw [dif_pos (show _ ≤ 64 from insert_room r s h)]
  unfold get?
  rw [List.toList_toArray, find?_insertAscending s k r.ascending]
  have : (s.ifaceId.val = k.val) ↔ s.ifaceId = k := by
    cases s.ifaceId; cases k; simp
  by_cases hk : s.ifaceId = k
  · rw [if_pos (this.mpr hk), if_pos hk]
  · rw [if_neg (fun e => hk (this.mp e)), if_neg hk]

/-- A registration keeps the bound and holds at most one more interface. -/
theorem size_insert_le (r : InterfaceRegistry) (s : InterfaceSpec) :
    (r.insert s).entries.size ≤ r.entries.size + 1 := by
  unfold insert
  split
  · have := length_insertAscending_le s r.entries.toList
    simpa using this
  · omega

/-- **Registering a list of interfaces with distinct ids, where they fit,
loses none**: each is found under its own id, and every other id reads as
before.  The boot registers its configured interfaces this way, after checking
their count and their ids (`Boot.bootInterfacesWellFormed`). -/
theorem get?_foldl_insert (l : List InterfaceSpec) (r : InterfaceRegistry)
    (hDistinct : l.Pairwise (fun a b => a.ifaceId ≠ b.ifaceId))
    (hFit : r.entries.size + l.length ≤ maxInterfaces) (k : SeLe4n.InterfaceId) :
    (l.foldl (fun r s => r.insert s) r).get? k =
      (l.find? (fun s => s.ifaceId == k)).or (r.get? k) := by
  induction l generalizing r with
  | nil => simp
  | cons s l ih =>
    rw [List.pairwise_cons] at hDistinct
    simp only [List.foldl_cons, List.length_cons] at hFit ⊢
    have hSize := size_insert_le r s
    rw [ih (r.insert s) hDistinct.2 (by omega),
      get?_insert r s k (Or.inl (by omega)), List.find?_cons]
    by_cases hk : s.ifaceId = k
    · have hNone : l.find? (fun s => s.ifaceId == k) = none := by
        rw [List.find?_eq_none]
        intro x hx hEq
        exact hDistinct.1 x hx (hk.trans (eq_of_beq hEq).symm)
      simp [hk, hNone]
    · have hb : (s.ifaceId == k) = false := by simpa using hk
      simp [hk, hb]

end InterfaceRegistry

end SeLe4n.Model
