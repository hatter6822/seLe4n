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

end TableEntries

end SeLe4n.Model
