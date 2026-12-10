-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/
import SeLe4n.Prelude

/-!
# Binary search over an array sorted by a key word

WS-SX SX53.3 part 3.7.4.6: the one binary search of the model.  An array whose
entries' key words strictly ascend is searched for the first entry whose word
is at least a given word (`lowerBoundIndex`): a lookup reads that entry and
compares its word, an insertion places a new entry there.  The interface
registry (`InterfaceRegistry.search`) and the frozen maps (`FrozenMap.get?`,
`FrozenMap.insert`) both search through it, so the two sorted stores share one
compiled search.

The key word is read through `key`, an argument rather than a class, so a
caller passes the projection it stores (`InterfaceSpec`'s id, a frozen map's
`word`) and no instance is compiled.
-/

namespace SeLe4n

/-- The entries' key words strictly ascend, so no word is held twice. -/
abbrev KeyWordsAscending {α : Type} (key : α → Nat) (l : List α) : Prop :=
  l.Pairwise (fun a b => key a < key b)

/-- **The first index in `a[lo, hi)` whose key word is at least `k`**, or `hi`
when every word in the window is below `k`. -/
def lowerBoundIndex {α : Type} (a : Array α) (key : α → Nat) (k : Nat) (lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if hm : mid < a.size then
      if key a[mid] < k then lowerBoundIndex a key k (mid + 1) hi
      else lowerBoundIndex a key k lo mid
    else hi
  else lo
  termination_by hi - lo
  decreasing_by all_goals omega

/-- Ascending words, read by index. -/
theorem keyWord_lt_of_lt {α : Type} {key : α → Nat} {a : Array α}
    (hA : KeyWordsAscending key a.toList) {i j : Nat}
    (hi : i < a.size) (hj : j < a.size) (hij : i < j) : key a[i] < key a[j] := by
  have := (List.pairwise_iff_getElem.mp hA) i j (by simpa using hi) (by simpa using hj) hij
  simpa using this

/-- **What the search answers** over a window `[lo, hi)` inside the array whose
words below `lo` are under `k` and whose words from `hi` are at least `k`: an
index in the window, every word before it under `k`, every word from it on at
least `k`. -/
theorem lowerBoundIndex_spec {α : Type} {key : α → Nat} {a : Array α}
    (hA : KeyWordsAscending key a.toList) (k : Nat) :
    ∀ (lo hi : Nat), lo ≤ hi → hi ≤ a.size →
      (∀ i (h : i < a.size), i < lo → key a[i] < k) →
      (∀ i (h : i < a.size), hi ≤ i → k ≤ key a[i]) →
      lowerBoundIndex a key k lo hi ≤ a.size ∧
      (∀ i (h : i < a.size), i < lowerBoundIndex a key k lo hi → key a[i] < k) ∧
      (∀ i (h : i < a.size), lowerBoundIndex a key k lo hi ≤ i → k ≤ key a[i]) := by
  intro lo hi hLe hHi hBelow hAbove
  rw [lowerBoundIndex]
  by_cases hlt : lo < hi
  · rw [if_pos hlt]
    simp only
    have hm : (lo + hi) / 2 < a.size := by omega
    rw [dif_pos hm]
    by_cases hl : key a[(lo + hi) / 2] < k
    · rw [if_pos hl]
      refine lowerBoundIndex_spec hA k ((lo + hi) / 2 + 1) hi (by omega) hHi
        (fun i h hi' => ?_) hAbove
      by_cases hie : i = (lo + hi) / 2
      · subst hie; exact hl
      · by_cases hil : i < lo
        · exact hBelow i h hil
        · exact Nat.lt_trans (keyWord_lt_of_lt hA h hm (by omega)) hl
    · rw [if_neg hl]
      refine lowerBoundIndex_spec hA k lo ((lo + hi) / 2) (by omega) (by omega) hBelow
        (fun i h hi' => ?_)
      by_cases hie : i = (lo + hi) / 2
      · subst hie; omega
      · by_cases hih : hi ≤ i
        · exact hAbove i h hih
        · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) (keyWord_lt_of_lt hA hm h (by omega)))
  · rw [if_neg hlt]
    have hEq : lo = hi := by omega
    subst hEq
    exact ⟨hHi, hBelow, hAbove⟩
  termination_by lo hi => hi - lo
  decreasing_by all_goals omega

/-- The search over the whole array. -/
theorem lowerBoundIndex_full {α : Type} {key : α → Nat} {a : Array α}
    (hA : KeyWordsAscending key a.toList) (k : Nat) :
    lowerBoundIndex a key k 0 a.size ≤ a.size ∧
    (∀ i (h : i < a.size), i < lowerBoundIndex a key k 0 a.size → key a[i] < k) ∧
    (∀ i (h : i < a.size), lowerBoundIndex a key k 0 a.size ≤ i → k ≤ key a[i]) :=
  lowerBoundIndex_spec hA k 0 a.size (Nat.zero_le _) (Nat.le_refl _)
    (fun _ _ h => absurd h (Nat.not_lt_zero _)) (fun _ h h' => absurd h (by omega))

/-- **A hit**: the entry the search lands on holds word `k` exactly when some
entry does, and then it is that entry. -/
theorem lowerBoundIndex_hit {α : Type} {key : α → Nat} {a : Array α}
    (hA : KeyWordsAscending key a.toList) (k : Nat) (i : Nat) (hi : i < a.size)
    (hk : key a[i] = k) : lowerBoundIndex a key k 0 a.size = i := by
  obtain ⟨_, hBelow, hAbove⟩ := lowerBoundIndex_full hA k
  rcases Nat.lt_trichotomy (lowerBoundIndex a key k 0 a.size) i with h | h | h
  · have hj : lowerBoundIndex a key k 0 a.size < a.size := Nat.lt_trans h hi
    have h1 := keyWord_lt_of_lt hA hj hi h
    have h2 := hAbove _ hj (Nat.le_refl _)
    omega
  · exact h
  · have := hBelow i hi h; omega

/-- **A miss**: when the entry the search lands on does not hold `k` (or it
lands past the end), no entry holds `k`. -/
theorem lowerBoundIndex_miss {α : Type} {key : α → Nat} {a : Array α}
    (hA : KeyWordsAscending key a.toList) (k : Nat)
    (hMiss : ∀ (h : lowerBoundIndex a key k 0 a.size < a.size),
      key a[lowerBoundIndex a key k 0 a.size] ≠ k) :
    ∀ i (h : i < a.size), key a[i] ≠ k := by
  intro i hi hk
  have e := lowerBoundIndex_hit hA k i hi hk
  exact hMiss (e ▸ hi) (by simp only [e]; exact hk)

/-- The array an insertion at index `i` builds, read as a list: the entries
before `i`, the new one, then the rest. -/
theorem toList_insertAt {α : Type} (a : Array α) (x : α) (i : Nat) :
    ((a.extract 0 i).push x ++ a.extract i a.size).toList =
      a.toList.take i ++ x :: a.toList.drop i := by
  simp [Array.toList_extract, List.extract]
  exact List.take_of_length_le (by simp)

/-- **An insertion at the lower bound keeps the words ascending**: every word
before `i` is below the new one and every word from `i` on is above it. -/
theorem keyWordsAscending_insertAt {α : Type} {key : α → Nat} {a : Array α}
    (hA : KeyWordsAscending key a.toList) (x : α) (i : Nat)
    (hlo : ∀ j (h : j < a.size), j < i → key a[j] < key x)
    (hhi : ∀ j (h : j < a.size), i ≤ j → key x < key a[j]) :
    KeyWordsAscending key ((a.extract 0 i).push x ++ a.extract i a.size).toList := by
  rw [toList_insertAt]
  have hT : ∀ y ∈ a.toList.take i, key y < key x := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hy
    simp only [Array.getElem_toList]
    exact hlo j (by simp at hj; omega) (by simp at hj; omega)
  have hD : ∀ y ∈ a.toList.drop i, key x < key y := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 hy
    simp only [Array.getElem_toList]
    exact hhi (i + j) (by simp at hj; omega) (by omega)
  refine List.pairwise_append.2 ⟨hA.sublist (List.take_sublist _ _),
    List.pairwise_cons.2 ⟨hD, hA.sublist (List.drop_sublist _ _)⟩, ?_⟩
  intro y hy z hz
  rcases List.mem_cons.1 hz with rfl | hz
  · exact hT y hy
  · exact Nat.lt_trans (hT y hy) (hD z hz)

end SeLe4n
