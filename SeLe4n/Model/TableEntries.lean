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
# A translation table's entries

WS-SX SX53.3 part 3.1 (D101): each translation table, and an address space's
top level, holds its own 512 entries, as a seL4 page table holds its PTEs.  The
entries are one unboxed byte array, 16 bytes an entry: the descriptor word the
walker reads, then a second word, the mapping epoch at a page's entry or the
object of the table at a table's entry, so the walk needs no map from physical
addresses to objects.  One array rather than two: an array past the heap's
largest small class is served as a run of whole pages, so the two words
interleaved take three pages where two arrays would take four.

An array is built only where a table or an address space is (`TableEntries.fresh`,
which the compiler neither inlines nor hoists), so no two objects share one and
a write to one is in place.
-/

namespace SeLe4n.Model

/-- **A table's entries**: `bytes` holds 512 entries of two little-endian
words each. -/
structure TableEntries where
  bytes : ByteArray
  size_eq : bytes.size = 8192

namespace TableEntries

instance : DecidableEq TableEntries := fun a b =>
  if h : a.bytes = b.bytes then isTrue (by cases a; cases b; cases h; rfl)
  else isFalse (fun e => h (e ▸ rfl))

/-- Shown as its byte count.  Inline and built from no literal, so the derived
`Repr` of the objects holding the entries compiles it in place and the linked
image keeps no constant of its own for it. -/
@[inline] instance : Repr TableEntries := ⟨fun t n => reprPrec t.bytes.size n⟩

/-- `b` with `k` zero bytes pushed after it. -/
def zeroFill (b : ByteArray) : Nat → ByteArray
  | 0 => b
  | k + 1 => zeroFill (b.push 0) k

theorem zeroFill_data (b : ByteArray) (k : Nat) :
    (zeroFill b k).data = b.data ++ Array.replicate k 0 := by
  induction k generalizing b with
  | zero => simp [zeroFill]
  | succ k ih =>
    rw [zeroFill, ih, ByteArray.data_push, Array.push_eq_append, Array.append_assoc]
    congr 1
    rw [← Array.replicate_succ']

theorem zeroFill_empty_size (k : Nat) : (zeroFill (ByteArray.emptyWithCapacity k) k).size = k := by
  show (zeroFill _ k).data.size = k
  rw [zeroFill_data]; simp [ByteArray.emptyWithCapacity]; rfl

/-- **`n` zero bytes in an array built where it is called**, with room for all
of them, so no push grows it.  The size is an argument, so the empty array is
not a constant the compiler could hoist and share. -/
@[noinline, never_extract] def zeroBytes (n : Nat) : ByteArray :=
  zeroFill (ByteArray.emptyWithCapacity n) n

/-- **A table's entries, all invalid**: a fresh array of zero bytes, built
where it is called.  `never_extract` keeps each call where it is written and
two calls apart, so every table and address space gets its own array. -/
@[noinline, never_extract] def fresh (_ : Unit) : TableEntries :=
  ⟨zeroBytes 8192, zeroFill_empty_size 8192⟩

theorem fresh_bytes (u : Unit) : (fresh u).bytes = ⟨Array.replicate 8192 0⟩ := by
  cases h : (fresh u).bytes with
  | mk d =>
    have := zeroFill_data (ByteArray.emptyWithCapacity 8192) 8192
    simp only [fresh, zeroBytes] at h
    rw [h] at this; simp [ByteArray.emptyWithCapacity] at this; rw [this]; simp; rfl

/-- Any two fresh arrays are equal: each call builds its own cells, but the
specification cannot tell them apart. -/
theorem fresh_eq (u v : Unit) : fresh u = fresh v := rfl

theorem bytes_set_get (b : ByteArray) (i : Nat) : b.set! i (b.get! i) = b := by
  cases b with
  | mk d =>
    show ByteArray.mk (d.set! i d[i]!) = ByteArray.mk d
    congr 1
    by_cases h : i < d.size
    · simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, h]
    · simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, h]

/-- The identity: entries whose array is copied when shared. -/
noncomputable def unshare (t : TableEntries) : TableEntries := t

/-- `unshare` as compiled: one byte written back over itself, which copies the
array when it is shared and writes it in place when it is not. -/
def unshareImpl (t : TableEntries) : TableEntries :=
  ⟨t.bytes.set! 0 (t.bytes.get! 0), by rw [bytes_set_get]; exact t.size_eq⟩

@[csimp] theorem unshare_eq_impl : @unshare = @unshareImpl := by
  funext t; cases t; simp only [unshare, unshareImpl, bytes_set_get]

/-! ## Entries written and read -/

theorem size_set! (b : ByteArray) (i : Nat) (v : UInt8) : (b.set! i v).size = b.size := by
  cases b; simp [ByteArray.set!, ByteArray.size]

theorem get!_set!_self (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) :
    (b.set! i v).get! i = v := by
  cases b with
  | mk d =>
    simp only [ByteArray.size] at h
    simp [ByteArray.set!, ByteArray.get!, h]

theorem get!_set!_ne (b : ByteArray) (i j : Nat) (v : UInt8) (h : i ≠ j) :
    (b.set! i v).get! j = b.get! j := by
  cases b with
  | mk d =>
    simp only [ByteArray.set!, ByteArray.get!]
    rw [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getElem!_eq_getD,
      Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne h]

/-- Byte `k` of `w`, the lowest first: the byte a little-endian store of `w`
puts `k` bytes past its address. -/
@[inline] def wordByte (w : UInt64) (k : Nat) : UInt8 := (w >>> (8 * k).toUInt64).toUInt8

theorem wordByte_zero (k : Nat) : wordByte 0 k = 0 := by
  unfold wordByte; simp

/-- `b` with the little-endian bytes of `w` written from offset `o`, each in
place when `b` is not shared. -/
@[inline] def writeWord (b : ByteArray) (o : Nat) (w : UInt64) : ByteArray :=
  ((((((((b.set! o (wordByte w 0)).set! (o + 1) (wordByte w 1)).set! (o + 2) (wordByte w 2)).set!
    (o + 3) (wordByte w 3)).set! (o + 4) (wordByte w 4)).set! (o + 5) (wordByte w 5)).set!
    (o + 6) (wordByte w 6)).set! (o + 7) (wordByte w 7))

theorem size_writeWord (b : ByteArray) (o : Nat) (w : UInt64) :
    (writeWord b o w).size = b.size := by
  simp only [writeWord, size_set!]

theorem get!_writeWord_out (b : ByteArray) (o i : Nat) (w : UInt64) (h : i < o ∨ o + 8 ≤ i) :
    (writeWord b o w).get! i = b.get! i := by
  simp (disch := omega) only [writeWord, get!_set!_ne]

theorem get!_writeWord_in (b : ByteArray) (o k : Nat) (w : UInt64) (hk : k < 8)
    (hs : o + 8 ≤ b.size) : (writeWord b o w).get! (o + k) = wordByte w k := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp (disch := first | omega | (simp only [size_set!]; omega)) only
      [writeWord, get!_set!_ne, get!_set!_self, Nat.add_zero]

/-- The byte offset of entry `j`'s first word: 16 bytes an entry, the index
taken modulo the 512 entries. -/
@[inline] def entryOffset (j : Nat) : Nat := 16 * (j % 512)

theorem entryOffset_bound (j : Nat) : entryOffset j + 16 ≤ 8192 := by
  unfold entryOffset; omega

/-- **Entry `j` holds the words `d` and `e`**: its descriptor word and its
second word, as their little-endian bytes. -/
def entryIs (t : TableEntries) (j : Nat) (d e : UInt64) : Prop :=
  ∀ k < 8, t.bytes.get! (entryOffset j + k) = wordByte d k ∧
    t.bytes.get! (entryOffset j + 8 + k) = wordByte e k

instance (t : TableEntries) (j : Nat) (d e : UInt64) : Decidable (t.entryIs j d e) :=
  inferInstanceAs (Decidable (∀ k < 8, _ ∧ _))

/-- **Entry `j` written with the words `d` and `e`**, its sixteen bytes set in
place when the array is not shared. -/
@[inline] def writeEntry (t : TableEntries) (j : Nat) (d e : UInt64) : TableEntries :=
  ⟨writeWord (writeWord t.bytes (entryOffset j) d) (entryOffset j + 8) e,
    by rw [size_writeWord, size_writeWord]; exact t.size_eq⟩

theorem writeEntry_entryIs_self (t : TableEntries) (j : Nat) (d e : UInt64) :
    (t.writeEntry j d e).entryIs j d e := by
  have hb := entryOffset_bound j
  have hs := t.size_eq
  intro k hk
  refine ⟨?_, ?_⟩
  · show (writeWord (writeWord t.bytes _ d) _ e).get! _ = _
    rw [get!_writeWord_out _ _ _ _ (by omega), get!_writeWord_in _ _ _ _ hk (by omega)]
  · show (writeWord (writeWord t.bytes _ d) _ e).get! _ = _
    rw [get!_writeWord_in _ _ _ _ hk (by rw [size_writeWord]; omega)]

theorem writeEntry_get!_out (t : TableEntries) (j i : Nat) (d e : UInt64)
    (h : i < entryOffset j ∨ entryOffset j + 16 ≤ i) :
    (t.writeEntry j d e).bytes.get! i = t.bytes.get! i := by
  show (writeWord (writeWord t.bytes _ d) _ e).get! _ = _
  rw [get!_writeWord_out _ _ _ _ (by omega), get!_writeWord_out _ _ _ _ (by omega)]

theorem entryOffset_disjoint {j j' : Nat} (h : j % 512 ≠ j' % 512) (k : Nat) (hk : k < 16) :
    entryOffset j' + k < entryOffset j ∨ entryOffset j + 16 ≤ entryOffset j' + k := by
  unfold entryOffset; omega

/-- **A write leaves every other entry as it was.** -/
theorem entryIs_writeEntry_ne (t : TableEntries) {j j' : Nat} (d e d' e' : UInt64)
    (h : j % 512 ≠ j' % 512) :
    (t.writeEntry j d e).entryIs j' d' e' ↔ t.entryIs j' d' e' := by
  unfold entryIs
  constructor
  · intro hw k hk
    have h1 := writeEntry_get!_out t j (entryOffset j' + k) d e
      (entryOffset_disjoint h k (by omega))
    have h2 := writeEntry_get!_out t j (entryOffset j' + 8 + k) d e
      (by have := entryOffset_disjoint h (8 + k) (by omega); omega)
    have hk' := hw k hk
    rw [h1, h2] at hk'
    exact hk'
  · intro hw k hk
    have h1 := writeEntry_get!_out t j (entryOffset j' + k) d e
      (entryOffset_disjoint h k (by omega))
    have h2 := writeEntry_get!_out t j (entryOffset j' + 8 + k) d e
      (by have := entryOffset_disjoint h (8 + k) (by omega); omega)
    rw [h1, h2]
    exact hw k hk

/-- **Every entry of a fresh array is invalid**: both words zero. -/
theorem fresh_entryIs (u : Unit) (j : Nat) : (fresh u).entryIs j 0 0 := by
  have hb := entryOffset_bound j
  have hr : ∀ i, i < 8192 → (fresh u).bytes.get! i = 0 := by
    intro i hi
    rw [fresh_bytes]
    simp only [ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_replicate, if_pos hi]
    rfl
  intro k hk
  rw [wordByte_zero, hr _ (by omega), hr _ (by omega)]
  exact ⟨rfl, rfl⟩

end TableEntries

end SeLe4n.Model
