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
# The ASID pool table and its pools' binding arrays

seL4's AArch64 ASID resolution is two-level: `armKSASIDTable` maps an ASID's
high bits to an ASID pool, a 4 KiB kernel object, and the pool's array maps
its low bits to the address space assigned there (`findMapForASID`).
`AsidPoolTable` is that table: slot `k` holds `0` until a pool is made there,
and then the word naming the pool object (`asidEntryWord`, the object's id
plus one), so the table holds no boxed value and a slot is written in place.

A pool's binding array (`AsidPoolEntries`) lives in its object
(`AsidPool`, `KernelObject.asidPool`): one word per low-ASID entry, `0` for an
empty entry and `oid + 1` for an entry naming the root at `oid`.  The lookup
reads the table's word, then the pool object it names, then the entry
(`SystemState.asidLookup`).  An array is built only through
`AsidPoolTable.freshPool`, so no two pools share one.  `ASID.invalid` names no
entry: it is never bound (seL4's `asidInvalid`).
-/

namespace SeLe4n.Model

/-- **A pool's binding array**: one word per low-ASID entry. -/
abbrev AsidPoolEntries := Vector Nat asidPoolSize

/-- **The kernel's ASID pool table**, seL4's `armKSASIDTable`: slot `k` holds
the word naming the pool object made there, or `0`. -/
abbrev AsidPoolTable := Vector Nat asidPoolCount

/-- **The word an entry naming the root at `oid` holds**: `oid + 1`, so `0` is
free to mean an empty entry. -/
@[inline] def asidEntryWord (oid : SeLe4n.ObjId) : Nat := oid.toNat + 1

/-- **The root an entry's word names**, `none` for the empty word `0`. -/
@[inline] def asidEntryRoot? (w : Nat) : Option SeLe4n.ObjId :=
  if w = 0 then none else some (SeLe4n.ObjId.ofNat (w - 1))

@[simp] theorem asidEntryRoot?_word (oid : SeLe4n.ObjId) :
    asidEntryRoot? (asidEntryWord oid) = some oid := by
  simp [asidEntryRoot?, asidEntryWord, SeLe4n.ObjId.ofNat, SeLe4n.ObjId.toNat]

@[simp] theorem asidEntryRoot?_zero : asidEntryRoot? 0 = none := rfl

/-- **An ASID's entry in its pool**, its low bits (seL4's
`asid & mask asidLowBits`). -/
@[inline] def _root_.SeLe4n.ASID.entryIndex (a : SeLe4n.ASID) : Nat := a.val % asidPoolSize

theorem _root_.SeLe4n.ASID.entryIndex_lt (a : SeLe4n.ASID) : a.entryIndex < asidPoolSize :=
  Nat.mod_lt _ (by decide)

/-- Two ASIDs with the same pool slot and the same entry are the same ASID. -/
theorem _root_.SeLe4n.ASID.eq_of_slot_entry {a b : SeLe4n.ASID} (hS : a.poolSlot = b.poolSlot)
    (hE : a.entryIndex = b.entryIndex) : a = b := by
  have ha := Nat.div_add_mod a.val asidPoolSize
  have hb := Nat.div_add_mod b.val asidPoolSize
  unfold SeLe4n.ASID.poolSlot at hS
  unfold SeLe4n.ASID.entryIndex at hE
  cases a; cases b
  simp only [SeLe4n.ASID.mk.injEq]
  dsimp only at ha hb hS hE
  rw [← ha, ← hb, hS, hE]


namespace AsidPoolTable

/-- **A pool's binding array, built where it is called, never a module
constant**: every entry empty.  A closed `Vector.replicate asidPoolSize 0` is
lifted by the compiler into one constant the module's initializer builds and
keeps for the program's life, shared by every pool built from it, and the first
assign into a pool still holding that shared array copies it inside the
syscall.  The size is a parameter, so the body is not closed, and
`never_extract` keeps each call where it is written and two calls apart, so
every pool owns its array (`RHTable.emptyFresh`'s shape).  Every pool object is
built through it: the boot's and MakePool's carve. -/
@[noinline, never_extract]
def freshPool (size : Nat) : Vector Nat size := Vector.replicate size 0

@[simp] theorem freshPool_eq (size : Nat) : freshPool size = Vector.replicate size 0 := rfl

/-- **The word in slot `k`**: `0` for a slot that holds no pool and for a slot
past the table, read in place. -/
@[inline] def poolWord (t : AsidPoolTable) (k : Nat) : Nat :=
  if h : k < asidPoolCount then t[k] else 0

/-- **The pool object slot `k` names**, `none` for a free slot. -/
@[inline] def poolAt? (t : AsidPoolTable) (k : Nat) : Option SeLe4n.ObjId :=
  asidEntryRoot? (t.poolWord k)

/-- **The table with the pool object `oid` in slot `k` for each `(k, oid)`
`pools` lists**, every other slot free.  The boot builds its table this way
before it installs an address space (seL4's boot creates ASID pool `0` before
it assigns the initial thread's address space its ASID). -/
def withPools (pools : List (Nat × SeLe4n.ObjId)) : AsidPoolTable :=
  Vector.ofFn fun k =>
    match pools.lookup k.val with
    | some oid => asidEntryWord oid
    | none => 0

/-- The empty table: no slot holds a pool. -/
def empty : AsidPoolTable := withPools []

/-- **The pool object slot `k` of the boot's table names**: the one listed for
it, in the table's range. -/
theorem poolAt?_withPools (pools : List (Nat × SeLe4n.ObjId)) (k : Nat) :
    (withPools pools).poolAt? k = if k < asidPoolCount then pools.lookup k else none := by
  unfold poolAt? poolWord withPools
  by_cases h : k < asidPoolCount
  · rw [dif_pos h, if_pos h, Vector.getElem_ofFn]
    cases pools.lookup k <;> simp
  · rw [dif_neg h, if_neg h]; rfl

/-- **Put the pool object `oid` in slot `k`**, in place (seL4's
`armKSASIDTable[i] = pool`): the slot's word written (`Array.setIfInBounds`,
which writes a uniquely held table in place).  A slot past the table is left as
it is. -/
@[inline] def makePool (t : AsidPoolTable) (k : Nat) (oid : SeLe4n.ObjId) : AsidPoolTable :=
  ⟨t.toArray.setIfInBounds k (asidEntryWord oid), by simp⟩

/-- **The slots after a pool is made in `k`**: slot `k`, when in the table,
names the pool, and every other slot is as it was. -/
theorem poolAt?_makePool (t : AsidPoolTable) (k j : Nat) (oid : SeLe4n.ObjId) :
    (t.makePool k oid).poolAt? j =
      if k = j ∧ j < asidPoolCount then some oid else t.poolAt? j := by
  unfold poolAt? poolWord makePool
  by_cases hj : j < asidPoolCount
  · rw [dif_pos hj, dif_pos hj]
    simp only [Vector.getElem_mk]
    by_cases h : k = j
    · subst h; simp [hj]
    · simp [h, hj]
  · rw [dif_neg hj, dif_neg hj]; simp [hj]

/-- A slot other than the made one is as it was. -/
theorem poolAt?_makePool_ne (t : AsidPoolTable) {k j : Nat} (oid : SeLe4n.ObjId) (h : k ≠ j) :
    (t.makePool k oid).poolAt? j = t.poolAt? j := by
  rw [poolAt?_makePool, if_neg (fun e => h e.1)]

/-- WS-SX SX53.2 part 10: **free slot `k`**, in place (seL4's
`deleteASIDPool` writing `armKSASIDTable[k] = NULL`): the slot's word written
`0`.  A slot past the table is left as it is. -/
@[inline] def clearSlot (t : AsidPoolTable) (k : Nat) : AsidPoolTable :=
  ⟨t.toArray.setIfInBounds k 0, by simp⟩

/-- **The slots after slot `k` is freed**: slot `k` names nothing, and every
other slot is as it was. -/
theorem poolAt?_clearSlot (t : AsidPoolTable) (k j : Nat) :
    (t.clearSlot k).poolAt? j = if k = j then none else t.poolAt? j := by
  unfold poolAt? poolWord clearSlot
  by_cases hj : j < asidPoolCount
  · rw [dif_pos hj, dif_pos hj]
    simp only [Vector.getElem_mk]
    by_cases h : k = j
    · subst h; simp [asidEntryRoot?]
    · rw [Array.getElem_setIfInBounds_ne _ h, if_neg h]; rfl
  · rw [dif_neg hj, dif_neg hj]
    by_cases h : k = j <;> simp [h, asidEntryRoot?]

/-- A freed slot names nothing a slot named before did not. -/
theorem poolAt?_of_clearSlot {t : AsidPoolTable} {k j : Nat} {oid : SeLe4n.ObjId}
    (h : (t.clearSlot k).poolAt? j = some oid) : t.poolAt? j = some oid := by
  rw [poolAt?_clearSlot] at h
  split at h
  · cases h
  · exact h

end AsidPoolTable

/-- **The root ASID `a`'s entry names in array `e`**, `none` for an empty
entry. -/
@[inline] def AsidPoolEntries.root? (e : AsidPoolEntries) (a : SeLe4n.ASID) : Option SeLe4n.ObjId :=
  asidEntryRoot? (e[a.entryIndex]'a.entryIndex_lt)

/-- **Write the word `w` into ASID `a`'s entry**, at an index proved in bounds
(`Vector.set`, which writes a uniquely held array in place). -/
@[inline] def AsidPoolEntries.write (e : AsidPoolEntries) (a : SeLe4n.ASID) (w : Nat) :
    AsidPoolEntries :=
  e.set a.entryIndex w a.entryIndex_lt

@[simp] theorem AsidPoolEntries.root?_write_self (e : AsidPoolEntries) (a : SeLe4n.ASID) (w : Nat) :
    (e.write a w).root? a = asidEntryRoot? w := by
  unfold AsidPoolEntries.root? AsidPoolEntries.write; rw [Vector.getElem_set_self]

/-- A write leaves every other entry of its array as it was. -/
theorem AsidPoolEntries.root?_write_ne (e : AsidPoolEntries) {a b : SeLe4n.ASID} (w : Nat)
    (h : a.entryIndex ≠ b.entryIndex) : (e.write a w).root? b = e.root? b := by
  unfold AsidPoolEntries.root? AsidPoolEntries.write; rw [Vector.getElem_set_ne _ _ h]

/-- **A cleared entry names nothing**: after `a`'s entry is written `0`, an
entry that names a root named it before. -/
theorem AsidPoolEntries.root?_of_write_zero (e : AsidPoolEntries) (a b : SeLe4n.ASID)
    {r : SeLe4n.ObjId} (h : (e.write a 0).root? b = some r) : e.root? b = some r := by
  by_cases hi : a.entryIndex = b.entryIndex
  · unfold AsidPoolEntries.root? AsidPoolEntries.write at h
    rw [Vector.getElem_set, if_pos hi] at h
    cases h
  · rwa [AsidPoolEntries.root?_write_ne _ _ hi] at h

@[simp] theorem AsidPoolEntries.root?_fresh (a : SeLe4n.ASID) :
    AsidPoolEntries.root? (AsidPoolTable.freshPool asidPoolSize) a = none := by
  simp [AsidPoolEntries.root?, asidEntryRoot?]

end SeLe4n.Model
