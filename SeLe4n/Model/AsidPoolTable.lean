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
high bits to an ASID pool, and the pool's array maps its low bits to the
address space assigned there (`findMapForASID`).  `AsidPoolTable` is that
table: slot `k` holds `none` until a pool is made there, and then the pool's
binding array, one word per low-ASID entry.  A word is `0` for an empty entry
and `oid + 1` for an entry naming the root at `oid` (`asidEntryWord`), so an
entry holds no boxed value and is written in place.

The array is built when its pool is made; an assign writes one entry and a
delete clears it, each in place (`AsidPoolTable.writeEntry`, which takes the
pool out of its slot with `Array.modify` and writes its array the same way).
`AsidPoolTable.lookup` is the one reader.  `ASID.invalid` names no entry: it
is never bound (seL4's `asidInvalid`), so its lookup is `none` and a write of
it changes nothing.
-/

namespace SeLe4n.Model

/-- **A pool's binding array**: one word per low-ASID entry. -/
abbrev AsidPoolEntries := Vector Nat asidPoolSize

/-- **The kernel's ASID pool table**, seL4's `armKSASIDTable`: slot `k` holds
the pool made there, as its binding array, or `none`. -/
abbrev AsidPoolTable := Vector (Option AsidPoolEntries) asidPoolCount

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
every pool owns its array (`RHTable.emptyFresh`'s shape).  Every pool is built
through it: the boot's here, and MakePool's carve when it lands (WS-SX SX53.2
part 6, whose plan row requires it). -/
@[noinline, never_extract]
def freshPool (size : Nat) : Vector Nat size := Vector.replicate size 0

@[simp] theorem freshPool_eq (size : Nat) : freshPool size = Vector.replicate size 0 := rfl

/-- **The table with a pool in each slot `slots` lists**, every entry of every
pool empty.  The boot builds its table this way before it installs an address
space (seL4's boot creates ASID pool `0` before it assigns the initial thread's
address space its ASID); each pool is built once, here, its own array
(`freshPool`). -/
def withPools (slots : List Nat) : AsidPoolTable :=
  Vector.ofFn fun k =>
    if slots.contains k.val then some (freshPool asidPoolSize) else none

/-- The empty table: no slot holds a pool. -/
def empty : AsidPoolTable := withPools []

/-- **Whether slot `k` holds a pool.** -/
def taken (t : AsidPoolTable) (k : Nat) : Bool :=
  match t[k]? with
  | some (some _) => true
  | _ => false

theorem withPools_getElem? (slots : List Nat) (k : Nat) :
    (withPools slots)[k]? = if k < asidPoolCount then
      some (if slots.contains k then some (Vector.replicate asidPoolSize 0) else none)
    else none := by
  unfold withPools
  split
  · rename_i h; rw [Vector.getElem?_ofFn]; simp [h]
  · rename_i h; rw [Vector.getElem?_ofFn]; simp [h]

/-- **A slot of the boot's table holds a pool exactly when it is listed.** -/
theorem taken_withPools (slots : List Nat) (k : Nat) :
    (withPools slots).taken k = (decide (k < asidPoolCount) && slots.contains k) := by
  unfold taken; rw [withPools_getElem?]
  by_cases h1 : k < asidPoolCount <;> by_cases h2 : k ∈ slots <;> simp [h1, h2]

/-- **The root ASID `a` is bound to**: its pool's entry, read through the slot
its high bits select; `none` for `ASID.invalid`, for a slot that holds no pool
and for an empty entry. -/
def lookup (t : AsidPoolTable) (a : SeLe4n.ASID) : Option SeLe4n.ObjId :=
  if a = SeLe4n.ASID.invalid then none else
  match t[a.poolSlot]? with
  | some (some e) => asidEntryRoot? (e[a.entryIndex]'a.entryIndex_lt)
  | _ => none

/-- **The word in ASID `a`'s entry**, read in place: `0` for `ASID.invalid`,
for a slot that holds no pool and for an empty entry.  A word, not an `Option`,
so a compiled check that reads it builds nothing (`lookup_eq_entryWord`). -/
@[inline] def entryWord (t : AsidPoolTable) (a : SeLe4n.ASID) : Nat :=
  if a = SeLe4n.ASID.invalid then 0 else
  if h : a.poolSlot < asidPoolCount then
    match t[a.poolSlot] with
    | some e => e[a.entryIndex]'a.entryIndex_lt
    | none => 0
  else 0

/-- **The lookup is the root its entry's word names.** -/
theorem lookup_eq_entryWord (t : AsidPoolTable) (a : SeLe4n.ASID) :
    t.lookup a = asidEntryRoot? (t.entryWord a) := by
  unfold lookup entryWord
  by_cases hI : a = SeLe4n.ASID.invalid
  · simp [hI, asidEntryRoot?]
  · rw [if_neg hI, if_neg hI]
    by_cases hS : a.poolSlot < asidPoolCount
    · rw [dif_pos hS, Vector.getElem?_eq_getElem hS]
      cases t[a.poolSlot] <;> simp [asidEntryRoot?]
    · rw [dif_neg hS, Vector.getElem?_eq_none (by omega)]; simp [asidEntryRoot?]

/-- **The lookup as compiled**: the root the entry's word names, read in
place and inlined into the reader, so a reader that matches on it branches on
the word and builds no `Option` (`lookup_eq_impl`). -/
@[inline] def lookupImpl (t : AsidPoolTable) (a : SeLe4n.ASID) : Option SeLe4n.ObjId :=
  asidEntryRoot? (t.entryWord a)

@[csimp] theorem lookup_eq_impl : @lookup = @lookupImpl := by
  funext t a; exact lookup_eq_entryWord t a

/-- **Write the word `w` into ASID `a`'s entry**, in place: the pool is taken
out of its slot (`Array.modify`), its entry set at an index proved in bounds
(`Vector.set`, no bounds branch between the match and the rebuild, so the
pool's `some` cell is reused), and put back.  A slot that holds no pool, and
`ASID.invalid`, are left as they are. -/
@[inline] def writeEntry (t : AsidPoolTable) (a : SeLe4n.ASID) (w : Nat) : AsidPoolTable :=
  if a = SeLe4n.ASID.invalid then t else
  ⟨t.toArray.modify a.poolSlot (fun o => match o with
      | some e => some (e.set a.entryIndex w a.entryIndex_lt)
      | none => none), by simp⟩

/-- **Bind ASID `a` to the root at `oid`** (seL4's `ASIDPool_Assign` entry
write). -/
@[inline] def bind (t : AsidPoolTable) (a : SeLe4n.ASID) (oid : SeLe4n.ObjId) : AsidPoolTable :=
  t.writeEntry a (asidEntryWord oid)

/-- **Clear ASID `a`'s entry** (seL4's `deleteASID`). -/
@[inline] def unbind (t : AsidPoolTable) (a : SeLe4n.ASID) : AsidPoolTable :=
  t.writeEntry a 0

@[simp] theorem lookup_invalid (t : AsidPoolTable) : t.lookup SeLe4n.ASID.invalid = none := by
  simp [lookup]

/-- **The boot's table binds no ASID**: every entry of every pool is empty. -/
@[simp] theorem withPools_lookup (slots : List Nat) (a : SeLe4n.ASID) :
    (withPools slots).lookup a = none := by
  unfold lookup
  split
  · rfl
  · rw [withPools_getElem?]
    by_cases h1 : a.poolSlot < asidPoolCount <;> by_cases h2 : a.poolSlot ∈ slots <;>
      simp [h1, h2]

@[simp] theorem empty_lookup (a : SeLe4n.ASID) : empty.lookup a = none := withPools_lookup _ _

/-- The slot `k` after a write: the pool there with ASID `a`'s entry written
when `k` is `a`'s slot, and as it was otherwise. -/
theorem writeEntry_getElem? (t : AsidPoolTable) {a : SeLe4n.ASID} (w : Nat)
    (hV : a ≠ SeLe4n.ASID.invalid) (k : Nat) :
    (t.writeEntry a w)[k]? =
      if a.poolSlot = k then t[k]?.map (fun o => match o with
        | some e => some (e.set a.entryIndex w a.entryIndex_lt)
        | none => none)
      else t[k]? := by
  unfold writeEntry
  rw [if_neg hV, Vector.getElem?_mk, Array.getElem?_modify, Vector.getElem?_toArray]

/-- **A write touches only its ASID's pool**: every other slot reads as it did. -/
theorem writeEntry_getElem?_ne (t : AsidPoolTable) {a : SeLe4n.ASID} (w : Nat) {k : Nat}
    (hk : a.poolSlot ≠ k) : (t.writeEntry a w)[k]? = t[k]? := by
  by_cases hV : a = SeLe4n.ASID.invalid
  · unfold writeEntry; rw [if_pos hV]
  rw [writeEntry_getElem? t w hV k, if_neg hk]

/-- **A write keeps which slots hold a pool.** -/
@[simp] theorem taken_writeEntry (t : AsidPoolTable) (a : SeLe4n.ASID) (w : Nat) (k : Nat) :
    (t.writeEntry a w).taken k = t.taken k := by
  by_cases hV : a = SeLe4n.ASID.invalid
  · unfold writeEntry; rw [if_pos hV]
  unfold taken
  rw [writeEntry_getElem? t w hV k]
  by_cases hk : a.poolSlot = k
  · rw [if_pos hk]
    cases t[k]? with
    | none => rfl
    | some o => cases o <;> rfl
  · rw [if_neg hk]

/-- **The entry written reads back**: in a slot that holds a pool, ASID `a`'s
entry after the write of `w` names what `w` names. -/
theorem lookup_writeEntry_self (t : AsidPoolTable) {a : SeLe4n.ASID} (w : Nat)
    (hV : a ≠ SeLe4n.ASID.invalid) (hT : t.taken a.poolSlot = true) :
    (t.writeEntry a w).lookup a = asidEntryRoot? w := by
  unfold taken at hT
  unfold lookup
  rw [if_neg hV, writeEntry_getElem? t w hV, if_pos rfl]
  split at hT
  · next e he =>
    rw [he]
    simp only [Option.map_some]
    rw [Vector.getElem_set_self]
  · cases hT

/-- **A write leaves every other ASID's entry as it was.** -/
theorem lookup_writeEntry_ne (t : AsidPoolTable) {a b : SeLe4n.ASID} (w : Nat) (hNe : b ≠ a) :
    (t.writeEntry a w).lookup b = t.lookup b := by
  by_cases hV : a = SeLe4n.ASID.invalid
  · unfold writeEntry; rw [if_pos hV]
  unfold lookup
  split
  · rfl
  rw [writeEntry_getElem? t w hV]
  by_cases hS : a.poolSlot = b.poolSlot
  · rw [if_pos hS]
    cases hk : t[b.poolSlot]? with
    | none => rfl
    | some o =>
      cases o with
      | none => rfl
      | some e =>
        simp only [Option.map_some]
        have hE : a.entryIndex ≠ b.entryIndex := fun h => hNe (SeLe4n.ASID.eq_of_slot_entry hS h).symm
        rw [Vector.getElem_set_ne _ _ hE]
  · rw [if_neg hS]

/-- **A bound ASID lies in a slot that holds a pool, and is not
`ASID.invalid`.** -/
theorem taken_of_lookup {t : AsidPoolTable} {a : SeLe4n.ASID} {oid : SeLe4n.ObjId}
    (h : t.lookup a = some oid) : t.taken a.poolSlot = true ∧ a ≠ SeLe4n.ASID.invalid := by
  unfold lookup at h
  split at h
  · cases h
  next hV =>
  refine ⟨?_, hV⟩
  unfold taken
  split at h
  · next e he => first | rfl | simp [he]
  · cases h

theorem lookup_bind_self (t : AsidPoolTable) {a : SeLe4n.ASID} (oid : SeLe4n.ObjId)
    (hV : a ≠ SeLe4n.ASID.invalid) (hT : t.taken a.poolSlot = true) :
    (t.bind a oid).lookup a = some oid := by
  unfold bind; rw [lookup_writeEntry_self t _ hV hT, asidEntryRoot?_word]

/-- A bind of `ASID.invalid` binds nothing. -/
@[simp] theorem bind_invalid (t : AsidPoolTable) (oid : SeLe4n.ObjId) :
    t.bind SeLe4n.ASID.invalid oid = t := by
  simp [bind, writeEntry]

theorem lookup_bind_ne (t : AsidPoolTable) {a b : SeLe4n.ASID} (oid : SeLe4n.ObjId)
    (hNe : b ≠ a) : (t.bind a oid).lookup b = t.lookup b :=
  lookup_writeEntry_ne t _ hNe

theorem lookup_unbind_self (t : AsidPoolTable) (a : SeLe4n.ASID) :
    (t.unbind a).lookup a = none := by
  by_cases hV : a = SeLe4n.ASID.invalid
  · subst hV; exact lookup_invalid _
  by_cases hT : t.taken a.poolSlot = true
  · unfold unbind; rw [lookup_writeEntry_self t _ hV hT]; rfl
  · cases h : (t.unbind a).lookup a with
    | none => rfl
    | some oid =>
      have := (taken_of_lookup h).1
      unfold unbind at this; rw [taken_writeEntry] at this
      exact absurd this hT

theorem lookup_unbind_ne (t : AsidPoolTable) {a b : SeLe4n.ASID} (hNe : b ≠ a) :
    (t.unbind a).lookup b = t.lookup b :=
  lookup_writeEntry_ne t _ hNe

@[simp] theorem taken_bind (t : AsidPoolTable) (a : SeLe4n.ASID) (oid : SeLe4n.ObjId) (k : Nat) :
    (t.bind a oid).taken k = t.taken k := taken_writeEntry _ _ _ _

/-- **Make a pool in slot `k`**, in place (WS-SX SX53.2 part 6, seL4's
`armKSASIDTable[i] = pool`): its binding array built where it is called, every
entry empty (`freshPool`, so no two pools share an array and its first assign
writes in place), put in the slot (`Array.setIfInBounds`, which writes a
uniquely held table in place).  A slot past the table is left as it is. -/
@[inline] def makePool (t : AsidPoolTable) (k : Nat) : AsidPoolTable :=
  ⟨t.toArray.setIfInBounds k (some (freshPool asidPoolSize)), by simp⟩

/-- **The slots after a pool is made in `k`**: slot `k`, when in the table,
holds the pool with every entry empty, and every other slot is as it was. -/
theorem makePool_getElem? (t : AsidPoolTable) (k j : Nat) :
    (t.makePool k)[j]? =
      if k = j then (t[j]?).map (fun _ => some (Vector.replicate asidPoolSize 0)) else t[j]? := by
  unfold makePool
  rw [Vector.getElem?_mk, Array.getElem?_setIfInBounds, Vector.getElem?_toArray]
  by_cases h : k = j
  · subst h
    simp only [↓reduceIte, freshPool_eq]
    by_cases hk : k < asidPoolCount
    · rw [Vector.getElem?_eq_getElem hk]; simp [hk]
    · rw [Vector.getElem?_eq_none (Nat.le_of_not_lt hk)]; simp [hk]
  · simp [h]

/-- **A made pool's slot is taken**, when in the table; every other slot keeps
whether it holds a pool. -/
theorem taken_makePool (t : AsidPoolTable) (k j : Nat) :
    (t.makePool k).taken j = if k = j ∧ k < asidPoolCount then true else t.taken j := by
  unfold taken
  rw [makePool_getElem?]
  by_cases h : k = j
  · subst h
    by_cases hk : k < asidPoolCount
    · simp [hk]
    · simp [hk]
  · simp [h]

/-- A slot other than the made one is as it was. -/
theorem makePool_getElem?_ne (t : AsidPoolTable) {k j : Nat} (h : k ≠ j) :
    (t.makePool k)[j]? = t[j]? := by
  rw [makePool_getElem?, if_neg h]

/-- **A pool made in a free slot binds nothing**: every ASID is bound as it was,
since the slot held no pool, and the new pool's every entry is empty. -/
theorem lookup_makePool (t : AsidPoolTable) {k : Nat} (hF : t.taken k = false)
    (a : SeLe4n.ASID) : (t.makePool k).lookup a = t.lookup a := by
  unfold lookup
  split
  · rfl
  rw [makePool_getElem?]
  by_cases h : k = a.poolSlot
  · subst h
    rw [if_pos rfl]
    unfold taken at hF
    cases hS : t[a.poolSlot]? with
    | none => rfl
    | some o =>
      cases o with
      | none => simp
      | some e => rw [hS] at hF; cases hF
  · rw [if_neg h]

end AsidPoolTable

end SeLe4n.Model
