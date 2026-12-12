-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.Object

/-!
# The object store

`SystemState.objects` has the type `ObjectStore`: an array indexed by object
id, whose slot `i` holds the object with id `i`, if any, beside the count of
occupied slots (WS-SX SX53.3 part 3.7.4.13).  A lookup reads one slot, a write
to a present id rewrites that slot's cell in place, and no write moves another
object, so there is no hashing, probing or displacement to reason about.

Readers and writers use this interface: a lookup `s[id]?`, a write
`s.insert id obj`, the store's well-formedness `s.invExt` (the count is the
number of occupied slots), and what a lookup reads after a write
(`getElem?_insert_self`, `getElem?_insert_ne`, the two together
`getElem?_insert`), that a write keeps the store well-formed (`invExt_insert`,
and `invExtK_insert` with room to spare), that an update in place of a present
object is the write of its new value (`modify_of_getElem?`), what a lookup reads
after one (`getElem?_mapValueAt`) and after a removal (`getElem?_erase_self`).

A write never refuses.  It grows the array only when the id lies past it, or
when the id is absent and the write would fill the last free slot: the boot
sizes the store past every id a deployed kernel stores
(`SystemState.objectIndexBounded`, `SystemState.tablesPresized`), so a kernel
write never grows it (`insert_eq_insertNoResize_of_room`).  The test harness
may build stores of any size holding any ids; a write there grows the array to
fit.

**Allocation.**  A lookup returns the slot's own `Option KernelObject` cell.  A
write to a present id, and every in-place update, rewrites that cell through
`Array.modify` and `Option.map`, which reuse the cell and the array when each is
the only reference.  Only a write to an empty slot builds a cell (the carve's
entry in the store), and only a growth builds an array.
-/

namespace SeLe4n.Model

/-- The kernel's object store: slot `i` holds the object whose id is `i`. -/
structure ObjectStore where
  /-- The slots, one per id below the store's capacity. -/
  slots : Array (Option KernelObject)
  /-- The number of occupied slots (`invExt`). -/
  count : Nat
  /-- The number of slots (the array's size, kept beside it so an in-place
  update keeps it definitionally). -/
  cap : Nat
  /-- The array has `cap` slots. -/
  hCap : slots.size = cap

namespace ObjectStore

/-- The object stored at `id`, if any: the slot's own cell.  Irreducible, so a
reader reasons through the lemmas below and never unfolds the array. -/
@[inline, irreducible] def get? (s : ObjectStore) (id : SeLe4n.ObjId) : Option KernelObject :=
  if h : id.val < s.cap then s.slots[id.val]'(s.hCap ▸ h) else none

/-- Proof-bounded lookup (required by `GetElem?`). -/
instance : GetElem ObjectStore SeLe4n.ObjId KernelObject (fun s id => (s.get? id).isSome) where
  getElem s id h := (s.get? id).get h

/-- The lookup `s[id]?`. -/
instance : GetElem? ObjectStore SeLe4n.ObjId KernelObject (fun s id => (s.get? id).isSome) where
  getElem? s id := s.get? id
  getElem! s id := (s.get? id).getD default

/-- The bracket lookup is `get?`. -/
theorem getElem?_eq_get? (s : ObjectStore) (id : SeLe4n.ObjId) : s[id]? = s.get? id := rfl

/-- Whether the store holds an object at `id`, asked without reading it. -/
@[inline] def findsKey (s : ObjectStore) (id : SeLe4n.ObjId) : Bool :=
  match s.get? id with
  | some _ => true
  | none => false

/-- Rewrite the object at `id` by `f` in its cell, if one is stored there.
Compiled as `mapValueAtImpl`; this form is the specification only. -/
noncomputable def mapValueAt (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : ObjectStore :=
  ⟨s.slots.modify id.val (Option.map f), s.count, s.cap, by simp [s.hCap]⟩

/-- **`mapValueAt` as compiled**: the slot holds `none` while `f` runs, so `f`
receives the cell's only reference on an exclusively owned store and rewrites
it in place.  `Array.modify` would build a monadic closure around the update;
this applies it directly, and is specialised to each `f`, so a capturing `f`
builds no closure (`mapValueAt_eq_impl`). -/
@[specialize] def mapValueAtImpl (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : ObjectStore :=
  if h : id.val < s.slots.size then
    match s.slots[id.val] with
    | some o =>
      ⟨(s.slots.set id.val none h).set id.val (some (f o)) (by simp [h]), s.count, s.cap,
        by simp [s.hCap]⟩
    | none => s
  else s

/-- An array whose slot `i` already holds what `g` makes of it is its own
rewrite. -/
private theorem modify_eq_self {a : Array (Option KernelObject)} {i : Nat}
    {g : Option KernelObject → Option KernelObject}
    (h : ∀ hi : i < a.size, g a[i] = a[i]) : a.modify i g = a := by
  apply Array.ext
  · simp
  · intro j h1 h2
    simp only [Array.getElem_modify]
    split
    · next e => subst e; exact h h2
    · rfl

@[csimp] theorem mapValueAt_eq_impl : @mapValueAt = @mapValueAtImpl := by
  funext s id f
  unfold mapValueAt mapValueAtImpl
  by_cases h : id.val < s.slots.size
  · simp only [dif_pos h]
    split
    · next o hv =>
      congr 1
      apply Array.ext
      · simp
      · intro j h1 h2
        simp only [Array.getElem_set, Array.getElem_modify]
        split <;> simp_all
    · next hv =>
      have := modify_eq_self (a := s.slots) (i := id.val) (g := Option.map f)
        (fun hi => by rw [hv]; rfl)
      simp only [this]
  · simp only [dif_neg h]
    have := modify_eq_self (a := s.slots) (i := id.val) (g := Option.map f)
      (fun hi => absurd hi h)
    simp only [this]

/-- Rewrite the object at `id` by `f`, if one is stored there (`mapValueAt`). -/
@[inline] def modify (s : ObjectStore) (id : SeLe4n.ObjId) (f : KernelObject → KernelObject) :
    ObjectStore :=
  s.mapValueAt id f

/-- Rewrite the object at `id` by an `f` that leaves every object as it is
(`modifyInPlace_of_id`), in its cell. -/
@[inline] def modifyInPlace (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : ObjectStore :=
  s.mapValueAt id f

/-- Write `obj` at `id` without growing the store: a present id's cell is
rewritten in place, an empty slot below the capacity takes a new cell, and an id
past the capacity is left unwritten (`insert_eq_insertNoResize_of_room` says
when a write is this one).  Compiled as `insertNoResizeImpl`; this form is the
specification only. -/
noncomputable def insertNoResize (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject) :
    ObjectStore :=
  if h : id.val < s.slots.size then
    match s.slots[id.val] with
    | some _ => ⟨s.slots.modify id.val (Option.map fun _ => obj), s.count, s.cap, by simp [s.hCap]⟩
    | none => ⟨s.slots.set id.val (some obj), s.count + 1, s.cap, by simp [s.hCap]⟩
  else s

/-- **`insertNoResize` as compiled**: a present id's cell is taken out of its
slot (the slot holds `none` meanwhile) and rewritten, so on an exclusively
owned store the cell is reused; `Array.modify` would build a monadic closure
around the update (`insertNoResize_eq_impl`). -/
@[noinline] def insertNoResizeImpl (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject) :
    ObjectStore :=
  if h : id.val < s.slots.size then
    match s.slots[id.val] with
    | some _ =>
      ⟨(s.slots.set id.val none h).set id.val (some obj) (by simp [h]), s.count, s.cap,
        by simp [s.hCap]⟩
    | none => ⟨s.slots.set id.val (some obj), s.count + 1, s.cap, by simp [s.hCap]⟩
  else s

@[csimp] theorem insertNoResize_eq_impl : @insertNoResize = @insertNoResizeImpl := by
  funext s id obj
  unfold insertNoResize insertNoResizeImpl
  by_cases h : id.val < s.slots.size
  · simp only [dif_pos h]
    split
    · next o hv =>
      congr 1
      apply Array.ext
      · simp
      · intro j h1 h2
        simp only [Array.getElem_set, Array.getElem_modify]
        split <;> simp_all
    · rfl
  · simp only [dif_neg h]

/-- The store with its array extended to `n` slots (no shorter than it was). -/
def grow (s : ObjectStore) (n : Nat) : ObjectStore :=
  ⟨s.slots ++ Array.replicate (n - s.cap) none, s.count, s.cap + (n - s.cap), by simp [s.hCap]⟩

/-- Whether a write at `id` fits the store as it is: the id is below the
capacity, and it is present or the store keeps a free slot after it. -/
@[inline] def fits (s : ObjectStore) (id : SeLe4n.ObjId) : Bool :=
  decide (id.val < s.cap) && (s.findsKey id || decide (s.count + 1 < s.cap))

/-- The capacity a write at `id` that does not fit grows the store to. -/
def grownCapacity (s : ObjectStore) (id : SeLe4n.ObjId) : Nat :=
  max (2 * s.cap) (id.val + 1)

/-- Write `obj` at `id`, growing the store first when the write does not fit
(`fits`).  Out of line, as `insertNoResize` is. -/
@[noinline] def insert (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject) : ObjectStore :=
  if s.fits id then s.insertNoResize id obj
  else (s.grow (s.grownCapacity id)).insertNoResize id obj

/-- Remove the object at `id`, if one is stored there.  Out of line, as
`insertNoResize` is. -/
@[noinline] def erase (s : ObjectStore) (id : SeLe4n.ObjId) : ObjectStore :=
  if h : id.val < s.slots.size then
    match s.slots[id.val] with
    | some _ => ⟨s.slots.set id.val none, s.count - 1, s.cap, by simp [s.hCap]⟩
    | none => s
  else s

/-- The number of objects stored. -/
@[inline] def size (s : ObjectStore) : Nat := s.count

/-- The number of ids the store has slots for. -/
@[inline] def capacity (s : ObjectStore) : Nat := s.cap

/-- The step a walk over the slots takes at slot `i`. -/
@[inline] def foldStep {γ : Type} (s : ObjectStore) (f : γ → SeLe4n.ObjId → KernelObject → γ)
    (acc : γ) (i : Fin s.slots.size) : γ :=
  match s.slots[i] with
  | some o => f acc ⟨i.val⟩ o
  | none => acc

/-- Fold `f` over the stored objects, in id order (an index loop: no list is
built). -/
@[inline] def fold {γ : Type} (s : ObjectStore) (init : γ)
    (f : γ → SeLe4n.ObjId → KernelObject → γ) : γ :=
  Fin.foldl s.slots.size (s.foldStep f) init

/-- The stored objects with their ids, in descending id order (the walk's
order reversed: `fold_eq_toList_reverse_foldl`). -/
@[inline] def toList (s : ObjectStore) : List (SeLe4n.ObjId × KernelObject) :=
  s.fold [] (fun acc k v => (k, v) :: acc)

/-- The stored objects with their ids, in id order: what a walk visits. -/
noncomputable def entries (s : ObjectStore) : List (SeLe4n.ObjId × KernelObject) :=
  (List.range s.slots.size).filterMap fun i => (s.get? ⟨i⟩).map fun o => (⟨i⟩, o)

/-- The ids of the stored objects, in id order. -/
noncomputable def keys (s : ObjectStore) : List SeLe4n.ObjId := s.entries.map Prod.fst

/-- The store's well-formedness: the count is the number of occupied slots. -/
def invExt (s : ObjectStore) : Prop := s.count = s.entries.length

/-- The store's well-formedness with room to spare: a free slot, and at least
four slots. -/
def invExtK (s : ObjectStore) : Prop := s.invExt ∧ s.size < s.capacity ∧ 4 ≤ s.capacity

/-- An empty store with `cap` slots. -/
def empty (cap : Nat) (_h : 4 ≤ cap) : ObjectStore :=
  ⟨Array.replicate cap none, 0, cap, Array.size_replicate⟩

/-- An empty store with `cap` slots built where it is called, never a module
constant: the compiler would lift a closed `empty cap` into a constant the
module's initializer builds, and the first write into a constant copies its
whole array.  `never_extract` keeps each call where it is written.  The boot's
empty state is built through it (`SystemState.bootEmpty`). -/
@[noinline, never_extract]
def emptyFresh (cap : Nat) (h : 4 ≤ cap) : ObjectStore := empty cap h

/-- The empty store (sixteen slots). -/
instance : EmptyCollection ObjectStore := ⟨empty 16 (by decide)⟩

instance : Inhabited ObjectStore := ⟨{}⟩

end ObjectStore

namespace ObjectStore

/-- Two ids are equal exactly when their numbers are. -/
private theorem objId_val_eq_iff {a b : SeLe4n.ObjId} : a.val = b.val ↔ a = b := by
  cases a; cases b; simp

/-- A lookup reads the id's slot. -/
private theorem getElem?_slots (s : ObjectStore) (id : SeLe4n.ObjId) :
    s[id]? = if h : id.val < s.slots.size then s.slots[id.val] else none := by
  rw [getElem?_eq_get?]; unfold get?
  by_cases h : id.val < s.cap
  · rw [dif_pos h, dif_pos (s.hCap ▸ h)]
  · rw [dif_neg h, dif_neg (s.hCap ▸ h)]

/-- The capacity is the array's size. -/
private theorem capacity_eq (s : ObjectStore) : s.capacity = s.slots.size := s.hCap.symm

/-- A lookup after an in-place update maps the updated id's object and reads
every other id unchanged. -/
theorem getElem?_mapValueAt (s : ObjectStore) (id id' : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) :
    (s.mapValueAt id f)[id']? = if id == id' then s[id']?.map f else s[id']? := by
  rw [getElem?_slots, getElem?_slots]
  simp only [mapValueAt, Array.size_modify]
  by_cases e : id = id'
  · subst e; split <;> simp [Array.getElem_modify]
  · have hv : id.val ≠ id'.val := fun h => e (objId_val_eq_iff.1 h)
    split <;> simp [Array.getElem_modify, hv, e]

/-- A write to a present id is the in-place update to the written object. -/
theorem insertNoResize_of_some {s : ObjectStore} {id : SeLe4n.ObjId} {v : KernelObject}
    (h : s[id]? = some v) (obj : KernelObject) :
    s.insertNoResize id obj = s.mapValueAt id (fun _ => obj) := by
  rw [getElem?_slots] at h
  unfold insertNoResize mapValueAt
  split
  · next hl => rw [dif_pos hl] at h; rw [h]
  · next hl => rw [dif_neg hl] at h; cases h

/-- A write to an empty slot below the capacity fills it and counts it. -/
theorem insertNoResize_of_none {s : ObjectStore} {id : SeLe4n.ObjId}
    (hl : id.val < s.capacity) (h : s[id]? = none) (obj : KernelObject) :
    s.insertNoResize id obj =
      ⟨s.slots.set id.val (some obj) (s.hCap ▸ hl), s.count + 1, s.cap, by simp [s.hCap]⟩ := by
  have hl' : id.val < s.slots.size := s.capacity_eq ▸ hl
  rw [getElem?_slots, dif_pos hl'] at h
  unfold insertNoResize
  rw [dif_pos hl']; rw [h]

/-- A lookup after a write below the capacity: the written object at its own
id, and what it read before at any other. -/
theorem getElem?_insertNoResize (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hl : id.val < s.capacity) (id' : SeLe4n.ObjId) :
    (s.insertNoResize id obj)[id']? = if id == id' then some obj else s[id']? := by
  cases hk : s[id]? with
  | some v =>
    rw [insertNoResize_of_some hk, getElem?_mapValueAt]
    by_cases e : id = id'
    · subst e; simp [hk]
    · simp [e]
  | none =>
    rw [insertNoResize_of_none hl hk, getElem?_slots, getElem?_slots]
    simp only [Array.size_set]
    have hl' : id.val < s.slots.size := s.capacity_eq ▸ hl
    by_cases e : id = id'
    · subst e; simp [hl']
    · have hv : id.val ≠ id'.val := fun h => e (objId_val_eq_iff.1 h)
      simp [Array.getElem_set, hv, e]

end ObjectStore

namespace ObjectStore

/-- What the walk lists at index `i`. -/
private noncomputable def entryAt (s : ObjectStore) (i : Nat) :
    Option (SeLe4n.ObjId × KernelObject) :=
  (s.get? ⟨i⟩).map fun o => (⟨i⟩, o)

private theorem entries_eq (s : ObjectStore) :
    s.entries = (List.range s.capacity).filterMap s.entryAt := by
  rw [capacity_eq]; rfl

/-- Past the capacity the walk lists nothing. -/
private theorem entryAt_of_le {s : ObjectStore} {i : Nat} (h : s.capacity ≤ i) :
    s.entryAt i = none := by
  have : ¬ i < s.slots.size := Nat.not_lt.2 (s.capacity_eq ▸ h)
  unfold entryAt
  rw [← getElem?_eq_get?, getElem?_slots, dif_neg this]; rfl

/-- Listing past the capacity lists the same. -/
private theorem entries_eq_range {s : ObjectStore} {N : Nat} (hN : s.capacity ≤ N) :
    s.entries = (List.range N).filterMap s.entryAt := by
  rw [entries_eq]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [List.range_add, List.filterMap_append]
  suffices h : (List.map (s.capacity + ·) (List.range d)).filterMap s.entryAt = [] by
    rw [h, List.append_nil]
  rw [List.filterMap_eq_nil_iff]
  intro a ha
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  exact entryAt_of_le (Nat.le_add_right _ _)

/-- Two stores that read alike list alike. -/
theorem entries_eq_of_getElem? {s s' : ObjectStore} (h : ∀ k : SeLe4n.ObjId, s[k]? = s'[k]?) :
    s.entries = s'.entries := by
  rw [entries_eq_range (Nat.le_max_left s.capacity s'.capacity),
    entries_eq_range (Nat.le_max_right s.capacity s'.capacity)]
  congr 1
  funext i
  exact congrArg (Option.map _) (h ⟨i⟩)

/-- An entry is listed exactly when the store holds it. -/
theorem mem_entries {s : ObjectStore} {k : SeLe4n.ObjId} {v : KernelObject} :
    (k, v) ∈ s.entries ↔ s[k]? = some v := by
  rw [entries_eq, List.mem_filterMap]
  constructor
  · rintro ⟨i, -, hi⟩
    simp only [entryAt, Option.map_eq_some_iff, Prod.mk.injEq] at hi
    obtain ⟨o, ho, rfl, rfl⟩ := hi
    exact ho
  · intro h
    refine ⟨k.val, ?_, ?_⟩
    · rw [List.mem_range, capacity_eq]
      rw [getElem?_slots] at h
      split at h
      · assumption
      · cases h
    · show (s[(⟨k.val⟩ : SeLe4n.ObjId)]?).map _ = _
      rw [h]; rfl

/-- The listed ids rise strictly. -/
theorem entries_keys_lt (s : ObjectStore) :
    s.entries.Pairwise (fun a b => a.1.val < b.1.val) := by
  rw [entries_eq]
  apply List.Pairwise.filterMap (R := (· < ·))
  · intro a a' hlt b hb b' hb'
    simp only [entryAt, Option.map_eq_some_iff] at hb hb'
    obtain ⟨_, _, rfl⟩ := hb; obtain ⟨_, _, rfl⟩ := hb'
    exact hlt
  · exact List.pairwise_lt_range

/-- The listed ids are distinct. -/
theorem entries_keys_nodup (s : ObjectStore) : (s.entries.map Prod.fst).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact (s.entries_keys_lt).imp fun h e => Nat.ne_of_lt h (congrArg SeLe4n.ObjId.val e)

/-- A fold is the left fold of the listed objects. -/
theorem fold_eq_foldl_entries {γ : Type} (s : ObjectStore) (init : γ)
    (f : γ → SeLe4n.ObjId → KernelObject → γ) :
    s.fold init f = s.entries.foldl (fun acc p => f acc p.1 p.2) init := by
  unfold fold
  rw [Fin.foldl_eq_finRange_foldl]
  have hstep : s.foldStep f = fun acc (i : Fin s.slots.size) =>
      match s.entryAt i.val with
      | some p => f acc p.1 p.2
      | none => acc := by
    funext acc i
    unfold foldStep entryAt
    rw [← getElem?_eq_get?, getElem?_slots, dif_pos i.isLt]
    cases s.slots[i] <;> rfl
  rw [hstep, entries_eq, capacity_eq]
  have hmap : (List.finRange s.slots.size).map Fin.val = List.range s.slots.size := by
    apply List.ext_getElem <;> simp
  show _ = (List.filterMap s.entryAt (List.range s.slots.size)).foldl _ init
  rw [← hmap]
  generalize List.finRange s.slots.size = l
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.filterMap_cons]
    cases s.entryAt a.val <;> simp [ih]

end ObjectStore

namespace ObjectStore

/-! ### Duplicate-free lists -/

private theorem count_of_nodup {α : Type} [DecidableEq α] {l : List α} (h : l.Nodup) (a : α) :
    l.count a = if a ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [List.nodup_cons] at h
    rw [List.count_cons, ih h.2]
    by_cases hab : a = b
    · subst hab; simp [h.1]
    · have : (b == a) = false := by simp [Ne.symm hab]
      simp [hab, this]

/-- Two duplicate-free lists with the same members are permutations. -/
private theorem perm_of_nodup_of_mem_iff {α : Type} [DecidableEq α] {l l' : List α}
    (h : l.Nodup) (h' : l'.Nodup) (hm : ∀ a, a ∈ l ↔ a ∈ l') : l.Perm l' := by
  rw [List.perm_iff_count]
  intro a
  rw [count_of_nodup h, count_of_nodup h']
  by_cases ha : a ∈ l
  · rw [if_pos ha, if_pos ((hm a).1 ha)]
  · rw [if_neg ha, if_neg (fun e => ha ((hm a).2 e))]

/-- A duplicate-free list inside a duplicate-free list is no longer. -/
private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] {l m : List α}
    (h : l.Nodup) (hs : ∀ a ∈ l, a ∈ m) : l.length ≤ m.length := by
  induction l generalizing m with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    have ham : a ∈ m := hs a (List.mem_cons_self ..)
    have ht : ∀ b ∈ t, b ∈ m.erase a := by
      intro b hb
      have hba : b ≠ a := fun e => h.1 (e ▸ hb)
      exact (List.mem_erase_of_ne hba).2 (hs b (List.mem_cons_of_mem _ hb))
    have := ih h.2 ht
    rw [List.length_erase_of_mem ham] at this
    have : 0 < m.length := List.length_pos_of_mem ham
    simp only [List.length_cons]; omega

/-! ### The stored ids -/

/-- An id is listed exactly when the store holds it. -/
theorem mem_keys_iff {s : ObjectStore} {k : SeLe4n.ObjId} : k ∈ s.keys ↔ s[k]? ≠ none := by
  unfold keys
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨k', v⟩, hm, rfl⟩
    rw [mem_entries.1 hm]; simp
  · intro h
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
    exact ⟨(k, v), mem_entries.2 hv, rfl⟩

/-- Each id is listed once. -/
theorem keys_nodup' (s : ObjectStore) : s.keys.Nodup := s.entries_keys_nodup

/-- Two stores holding the same ids list them as permutations. -/
private theorem keys_perm_of_present {s s' : ObjectStore}
    (h : ∀ k : SeLe4n.ObjId, s[k]? ≠ none ↔ s'[k]? ≠ none) : s.keys.Perm s'.keys :=
  perm_of_nodup_of_mem_iff s.keys_nodup' s'.keys_nodup' fun k => by
    rw [mem_keys_iff, mem_keys_iff]; exact h k

private theorem entries_length_eq_keys (s : ObjectStore) : s.entries.length = s.keys.length := by
  simp [keys]

/-- Two stores holding the same ids list as many. -/
private theorem entries_length_of_present {s s' : ObjectStore}
    (h : ∀ k : SeLe4n.ObjId, s[k]? ≠ none ↔ s'[k]? ≠ none) :
    s.entries.length = s'.entries.length := by
  rw [entries_length_eq_keys, entries_length_eq_keys]
  exact (keys_perm_of_present h).length_eq

/-- A store holding one id more than another lists one more. -/
private theorem entries_length_of_present_add {s s' : ObjectStore} {id : SeLe4n.ObjId}
    (hAbs : s[id]? = none)
    (h : ∀ k : SeLe4n.ObjId, s'[k]? ≠ none ↔ (k = id ∨ s[k]? ≠ none)) :
    s'.entries.length = s.entries.length + 1 := by
  rw [entries_length_eq_keys, entries_length_eq_keys]
  have hnd : (id :: s.keys).Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun hm => mem_keys_iff.1 hm hAbs, s.keys_nodup'⟩
  have hp : s'.keys.Perm (id :: s.keys) :=
    perm_of_nodup_of_mem_iff s'.keys_nodup' hnd fun k => by
      rw [mem_keys_iff, h, List.mem_cons, mem_keys_iff]
  rw [hp.length_eq, List.length_cons]

end ObjectStore

namespace ObjectStore

/-! ### Growth -/

/-- A grown store reads as it did. -/
private theorem getElem?_grow (s : ObjectStore) (n : Nat) (k : SeLe4n.ObjId) :
    (s.grow n)[k]? = s[k]? := by
  rw [getElem?_slots, getElem?_slots]
  simp only [grow, Array.size_append, Array.size_replicate]
  by_cases hk : k.val < s.slots.size
  · rw [dif_pos (by omega), dif_pos hk, Array.getElem_append_left hk]
  · rw [dif_neg hk]
    split
    · rw [Array.getElem_append_right (by omega)]; simp
    · rfl

private theorem capacity_grow (s : ObjectStore) (n : Nat) :
    (s.grow n).capacity = s.capacity + (n - s.capacity) := rfl

/-- What a write is: a write below the capacity of a store that reads as the
original, with its count and at least its capacity. -/
private theorem insert_spec (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject) :
    ∃ t : ObjectStore, (∀ k : SeLe4n.ObjId, t[k]? = s[k]?) ∧ t.count = s.count ∧ s.capacity ≤ t.capacity ∧
      id.val < t.capacity ∧ s.insert id obj = t.insertNoResize id obj ∧
      (s.fits id = true → t = s) ∧
      (s.fits id = false → 2 * s.capacity ≤ t.capacity) := by
  unfold insert
  by_cases hf : s.fits id = true
  · refine ⟨s, fun _ => rfl, rfl, Nat.le_refl _, ?_, by rw [if_pos hf], fun _ => rfl,
      fun h => by rw [hf] at h; cases h⟩
    unfold fits at hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    exact hf.1
  · refine ⟨s.grow (s.grownCapacity id), getElem?_grow _ _, rfl, ?_, ?_, by rw [if_neg hf],
      fun h => absurd h hf, fun _ => ?_⟩
    · rw [capacity_grow]; omega
    · rw [capacity_grow]; unfold grownCapacity capacity; omega
    · rw [capacity_grow]; unfold grownCapacity capacity; omega

/-! ### Lookups after a write -/

/-- A lookup after a write: the written object at its own id, and what it
read before at any other. -/
theorem getElem?_insert' (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (id' : SeLe4n.ObjId) :
    (s.insert id obj)[id']? = if id == id' then some obj else s[id']? := by
  obtain ⟨t, hr, -, -, hl, he, -, -⟩ := insert_spec s id obj
  rw [he, getElem?_insertNoResize t id obj hl, hr]

/-- A lookup after a write: the written object at its own id, and what it
read before at any other. -/
theorem getElem?_insert (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (_hExt : s.invExt) (id' : SeLe4n.ObjId) :
    (s.insert id obj)[id']? = if id == id' then some obj else s[id']? :=
  s.getElem?_insert' id obj id'

/-- A lookup after a write to the same id reads the written object. -/
theorem getElem?_insert_self (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (_hExt : s.invExt) : (s.insert id obj)[id]? = some obj := by
  rw [getElem?_insert', if_pos (beq_self_eq_true id)]

/-- A lookup after a write to a different id reads what it read before. -/
theorem getElem?_insert_ne (s : ObjectStore) {id id' : SeLe4n.ObjId} (obj : KernelObject)
    (hNe : id' ≠ id) (_hExt : s.invExt) : (s.insert id obj)[id']? = s[id']? := by
  rw [getElem?_insert', if_neg (fun e => hNe (eq_of_beq e).symm)]

/-- A present id is one the store finds. -/
theorem findsKey_iff {s : ObjectStore} {id : SeLe4n.ObjId} : s.findsKey id = true ↔ s[id]? ≠ none := by
  show (match s.get? id with | some _ => true | none => false) = true ↔ s.get? id ≠ none
  cases s.get? id <;> simp

/-- A present id is one the store finds. -/
theorem findsKey_of_getElem? {s : ObjectStore} {id : SeLe4n.ObjId} {obj : KernelObject}
    (h : s[id]? = some obj) : s.findsKey id = true :=
  findsKey_iff.2 (by rw [h]; simp)

/-- A write to a present id fits the store. -/
private theorem fits_of_findsKey {s : ObjectStore} {id : SeLe4n.ObjId} (h : s.findsKey id = true) :
    s.fits id = true := by
  have hp := findsKey_iff.1 h
  rw [getElem?_slots] at hp
  unfold fits
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  refine ⟨?_, Or.inl h⟩
  rw [← s.hCap]
  split at hp
  · assumption
  · exact absurd rfl hp

/-- A write to a present id is the in-place update to the written object. -/
theorem insert_eq_mapValueAt_of_findsKey {s : ObjectStore} {id : SeLe4n.ObjId}
    (obj : KernelObject) (h : s.findsKey id = true) :
    s.insert id obj = s.mapValueAt id (fun _ => obj) := by
  have hp := findsKey_iff.1 h
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hp
  unfold insert
  rw [if_pos (fits_of_findsKey h), insertNoResize_of_some hv]

end ObjectStore

namespace ObjectStore

/-- Two stores with the same slots and count are equal. -/
private theorem ext' {s s' : ObjectStore} (hs : s.slots.size = s'.slots.size)
    (hg : ∀ i (h : i < s.slots.size), s.slots[i] = s'.slots[i]'(hs ▸ h)) (hc : s.count = s'.count) :
    s = s' := by
  have hcap : s.cap = s'.cap := by rw [← s.hCap, ← s'.hCap, hs]
  cases s; cases s'
  simp only [mk.injEq]
  exact ⟨Array.ext hs fun i h _ => hg i h, hc, hcap⟩

/-- A write below the capacity counts the id when it was absent. -/
private theorem count_insertNoResize (t : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hl : id.val < t.capacity) :
    (t.insertNoResize id obj).count = if t[id]? = none then t.count + 1 else t.count := by
  cases hk : t[id]? with
  | some v => rw [insertNoResize_of_some hk]; rfl
  | none => rw [insertNoResize_of_none hl hk]; rfl

/-- A write keeps the store well-formed. -/
theorem invExt_insert (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hExt : s.invExt) : (s.insert id obj).invExt := by
  obtain ⟨t, hr, hc, -, hl, he, -, -⟩ := insert_spec s id obj
  have htExt : t.invExt := by
    unfold invExt; rw [hc, hExt]; exact congrArg List.length (entries_eq_of_getElem? fun k => (hr k).symm)
  rw [he]
  unfold invExt
  rw [count_insertNoResize t id obj hl]
  have hread := getElem?_insertNoResize t id obj hl
  split
  · next hAbs =>
    rw [entries_length_of_present_add hAbs (fun k => by
      rw [hread]; by_cases e : id = k
      · subst e; simp
      · simp [e, Ne.symm e]), htExt]
  · next hPres =>
    rw [htExt]
    exact entries_length_of_present fun k => by
      rw [hread]; by_cases e : id = k
      · subst e; simp [hPres]
      · simp [e]

/-- A write keeps the store well-formed with room to spare. -/
theorem invExtK_insert (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hK : s.invExtK) : (s.insert id obj).invExtK := by
  refine ⟨invExt_insert s id obj hK.1, ?_, ?_⟩
  · obtain ⟨t, hr, hc, hcap, hl, he, hfit, hgrow⟩ := insert_spec s id obj
    rw [he]
    show (t.insertNoResize id obj).count < (t.insertNoResize id obj).capacity
    have hcapEq : (t.insertNoResize id obj).capacity = t.capacity := by
      unfold insertNoResize capacity; split
      · split <;> simp
      · rfl
    rw [hcapEq, count_insertNoResize t id obj hl, hc]
    have hs : s.count < s.capacity := hK.2.1
    split
    · next hAbs =>
      cases hf : s.fits id
      · have := hgrow hf; omega
      · have hts := hfit hf; subst hts
        unfold fits at hf
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hf
        rcases hf.2 with h | h
        · exact absurd hAbs (findsKey_iff.1 h)
        · exact h
    · omega
  · obtain ⟨t, -, -, hcap, -, he, -, -⟩ := insert_spec s id obj
    rw [he]
    have hcapEq : (t.insertNoResize id obj).capacity = t.capacity := by
      unfold insertNoResize capacity; split
      · split <;> simp
      · rfl
    rw [hcapEq]; exact Nat.le_trans hK.2.2 hcap

end ObjectStore

namespace ObjectStore

private theorem mapValueAt_slot (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) (i : Nat) (h : i < (s.mapValueAt id f).slots.size) :
    (s.mapValueAt id f).slots[i] =
      if id.val = i then (s.slots[i]'(by simpa [mapValueAt] using h)).map f
      else s.slots[i]'(by simpa [mapValueAt] using h) := by
  simp only [mapValueAt, Array.getElem_modify]

/-- An in-place update keeps the store's capacity. -/
@[simp] theorem mapValueAt_capacity (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : (s.mapValueAt id f).capacity = s.capacity := by
  simp [mapValueAt, capacity]

/-- An in-place update keeps the store's count. -/
@[simp] theorem mapValueAt_size (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : (s.mapValueAt id f).size = s.size := rfl

/-- Two in-place updates at different ids commute. -/
theorem mapValueAt_comm (s : ObjectStore) {id id' : SeLe4n.ObjId}
    (f g : KernelObject → KernelObject) (hNe : id ≠ id') :
    (s.mapValueAt id' g).mapValueAt id f = (s.mapValueAt id f).mapValueAt id' g := by
  have hv : id.val ≠ id'.val := fun h => hNe (objId_val_eq_iff.1 h)
  refine ext' (by simp [mapValueAt]) ?_ rfl
  intro i h
  simp only [mapValueAt, Array.getElem_modify]
  by_cases h1 : id.val = i <;> by_cases h2 : id'.val = i <;> simp_all

/-- Two in-place updates at one id are the update by their composition. -/
theorem mapValueAt_mapValueAt (s : ObjectStore) (id : SeLe4n.ObjId)
    (f g : KernelObject → KernelObject) :
    (s.mapValueAt id g).mapValueAt id f = s.mapValueAt id (f ∘ g) := by
  refine ext' (by simp [mapValueAt]) ?_ rfl
  intro i h
  simp only [mapValueAt, Array.getElem_modify]
  split <;> simp [Option.map_map]

/-- An in-place update at an absent id changes nothing. -/
theorem mapValueAt_of_getElem?_none {s : ObjectStore} {id : SeLe4n.ObjId}
    (h : s[id]? = none) (f : KernelObject → KernelObject) : s.mapValueAt id f = s := by
  rw [getElem?_slots] at h
  refine ext' (by simp [mapValueAt]) ?_ rfl
  intro i hi
  simp only [mapValueAt, Array.getElem_modify]
  split
  · next e => subst e; rw [dif_pos (by simpa [mapValueAt] using hi)] at h; rw [h]; rfl
  · rfl

/-- Two in-place updates agreeing on the present object are one update. -/
theorem mapValueAt_congr {s : ObjectStore} {id : SeLe4n.ObjId} {v : KernelObject}
    (h : s[id]? = some v) {F G : KernelObject → KernelObject} (hv : F v = G v) :
    s.mapValueAt id F = s.mapValueAt id G := by
  rw [getElem?_slots] at h
  refine ext' (by simp [mapValueAt]) ?_ rfl
  intro i hi
  simp only [mapValueAt, Array.getElem_modify]
  split
  · next e => subst e; rw [dif_pos (by simpa [mapValueAt] using hi)] at h; rw [h]; simp [hv]
  · rfl

/-- The identity update changes nothing. -/
theorem mapValueAt_id (s : ObjectStore) (k : SeLe4n.ObjId) : s.mapValueAt k id = s := by
  refine ext' (by simp [mapValueAt]) ?_ rfl
  intro i hi
  simp only [mapValueAt, Array.getElem_modify]
  split <;> simp

/-- An update is the in-place update. -/
theorem modify_eq_mapValueAt {s : ObjectStore} (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : s.modify id f = s.mapValueAt id f := rfl

/-- An in-place rewrite by an update that leaves every object as it is
changes nothing. -/
theorem modifyInPlace_of_id (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) (hf : ∀ o, f o = o) : s.modifyInPlace id f = s := by
  show s.mapValueAt id f = s
  rw [show f = _root_.id from funext hf]; exact s.mapValueAt_id id

/-- An in-place rewrite keeps the store's capacity. -/
@[simp] theorem modifyInPlace_capacity (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : (s.modifyInPlace id f).capacity = s.capacity :=
  s.mapValueAt_capacity id f

/-- An update of a present object in place is the write of its new value. -/
theorem modify_of_getElem? {s : ObjectStore} {id : SeLe4n.ObjId} {obj : KernelObject}
    (h : s[id]? = some obj) (f : KernelObject → KernelObject) :
    s.modify id f = s.insert id (f obj) := by
  rw [insert_eq_mapValueAt_of_findsKey _ (findsKey_of_getElem? h), modify_eq_mapValueAt]
  exact mapValueAt_congr h rfl

/-- An update of an absent id changes nothing. -/
theorem modify_of_getElem?_none {s : ObjectStore} {id : SeLe4n.ObjId}
    (h : s[id]? = none) (f : KernelObject → KernelObject) : s.modify id f = s :=
  mapValueAt_of_getElem?_none h f

/-- Writing an id the object it already holds changes nothing. -/
theorem insert_eq_self_of_getElem? {s : ObjectStore} {id : SeLe4n.ObjId}
    {obj : KernelObject} (h : s[id]? = some obj) : s.insert id obj = s := by
  rw [insert_eq_mapValueAt_of_findsKey _ (findsKey_of_getElem? h)]
  exact (mapValueAt_congr h (F := fun _ => obj) (G := _root_.id) rfl).trans (mapValueAt_id s id)

/-- An in-place update keeps the store well-formed. -/
theorem invExt_mapValueAt (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) (hExt : s.invExt) : (s.mapValueAt id f).invExt := by
  unfold invExt
  show s.count = _
  rw [hExt]
  refine entries_length_of_present fun k => ?_
  rw [getElem?_mapValueAt]; split <;> simp

/-- An in-place update keeps the store well-formed with room to spare. -/
theorem invExtK_mapValueAt (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) (hK : s.invExtK) : (s.mapValueAt id f).invExtK :=
  ⟨invExt_mapValueAt s id f hK.1, by simpa using hK.2.1, by simpa using hK.2.2⟩

/-- An in-place update keeps every id found or not found as before. -/
theorem findsKey_mapValueAt (s : ObjectStore) (id id' : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : (s.mapValueAt id f).findsKey id' = s.findsKey id' := by
  apply Bool.eq_iff_iff.2
  rw [findsKey_iff, findsKey_iff, getElem?_mapValueAt]
  split <;> simp

/-- A write to a present id reads the written object there. -/
theorem getElem?_insert_self_of_findsKey {s : ObjectStore} {id : SeLe4n.ObjId}
    (obj : KernelObject) (_h : s.findsKey id = true) : (s.insert id obj)[id]? = some obj := by
  rw [getElem?_insert', if_pos (beq_self_eq_true id)]

/-- A write to a present id reads every other id unchanged. -/
theorem getElem?_insert_ne_of_findsKey {s : ObjectStore} {id : SeLe4n.ObjId}
    (id' : SeLe4n.ObjId) (obj : KernelObject) (_h : s.findsKey id = true) (hNe : id ≠ id') :
    (s.insert id obj)[id']? = s[id']? := by
  rw [getElem?_insert', if_neg (fun e => hNe (eq_of_beq e))]

/-- A write to a present id keeps every id found or not found as before. -/
theorem findsKey_insert_of_findsKey {s : ObjectStore} {id : SeLe4n.ObjId}
    (id' : SeLe4n.ObjId) (obj : KernelObject) (h : s.findsKey id = true) :
    (s.insert id obj).findsKey id' = s.findsKey id' := by
  rw [insert_eq_mapValueAt_of_findsKey obj h, findsKey_mapValueAt]

end ObjectStore

namespace ObjectStore

/-- A write to a present id commutes with an in-place update that keeps the
written object. -/
theorem insert_mapValueAt_comm (s : ObjectStore) (x k : SeLe4n.ObjId)
    (F : KernelObject → KernelObject) {v : KernelObject} (obj : KernelObject)
    (hk : s[k]? = some v) (hF : F obj = obj) :
    (s.mapValueAt x F).insert k obj = (s.insert k obj).mapValueAt x F := by
  have hk' : (s.mapValueAt x F)[k]? = some (if x == k then F v else v) := by
    rw [getElem?_mapValueAt, hk]; split <;> rfl
  rw [insert_eq_mapValueAt_of_findsKey _ (findsKey_of_getElem? hk),
    insert_eq_mapValueAt_of_findsKey _ (findsKey_of_getElem? hk')]
  by_cases hx : x = k
  · subst hx
    rw [mapValueAt_mapValueAt, mapValueAt_mapValueAt]
    congr 1; funext _; simp [hF]
  · exact (mapValueAt_comm _ _ _ hx).symm

/-- A write to a present id commutes with an in-place update at another id. -/
theorem insert_mapValueAt_comm_ne (s : ObjectStore) (x k : SeLe4n.ObjId)
    (F : KernelObject → KernelObject) {v : KernelObject} (obj : KernelObject)
    (hk : s[k]? = some v) (hx : x ≠ k) :
    (s.mapValueAt x F).insert k obj = (s.insert k obj).mapValueAt x F := by
  have hk' : (s.mapValueAt x F)[k]? = some v := by
    rw [getElem?_mapValueAt, hk, if_neg (fun e => hx (eq_of_beq e))]
  rw [insert_eq_mapValueAt_of_findsKey _ (findsKey_of_getElem? hk),
    insert_eq_mapValueAt_of_findsKey _ (findsKey_of_getElem? hk')]
  exact (mapValueAt_comm _ _ _ hx).symm

private theorem capacity_insertNoResize (t : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject) :
    (t.insertNoResize id obj).capacity = t.capacity := by
  unfold insertNoResize capacity; split
  · split <;> simp
  · rfl

/-- A write never shrinks the store's capacity. -/
theorem capacity_le_insert (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject) :
    s.capacity ≤ (s.insert id obj).capacity := by
  obtain ⟨t, -, -, hcap, -, he, -, -⟩ := insert_spec s id obj
  rw [he, capacity_insertNoResize]; exact hcap

/-- A lower bound on the capacity survives a write. -/
@[simp] theorem le_capacity_insert {n : Nat} (s : ObjectStore) (id : SeLe4n.ObjId)
    (obj : KernelObject) (h : n ≤ s.capacity) : n ≤ (s.insert id obj).capacity :=
  Nat.le_trans h (s.capacity_le_insert id obj)

/-- A lower bound on the capacity survives an update. -/
@[simp] theorem le_capacity_modify {n : Nat} (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) (h : n ≤ s.capacity) : n ≤ (s.modify id f).capacity := by
  rw [modify_eq_mapValueAt, mapValueAt_capacity]; exact h

/-- A write to a store with room for the id and a free slot after it does not
grow the store. -/
theorem insert_eq_insertNoResize_of_room (s : ObjectStore) (id : SeLe4n.ObjId)
    (obj : KernelObject) (hId : id.val < s.capacity) (h : s.size + 1 < s.capacity) :
    s.insert id obj = s.insertNoResize id obj := by
  unfold insert
  rw [if_pos]
  unfold fits
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  exact ⟨hId, Or.inr h⟩

/-- **A write that does not fit** (`fits`) has its id at or past the capacity,
or would leave the store no free slot. -/
theorem capacity_le_of_fits_eq_false {s : ObjectStore} {id : SeLe4n.ObjId}
    (h : s.fits id = false) : s.capacity ≤ id.val ∨ s.capacity ≤ s.size + 1 := by
  unfold fits at h
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.or_eq_false_iff] at h
  unfold capacity size
  omega

/-- A write adds at most one object to the count. -/
theorem size_insert_le (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (_hExt : s.invExt) : (s.insert id obj).size ≤ s.size + 1 := by
  obtain ⟨t, -, hc, -, hl, he, -, -⟩ := insert_spec s id obj
  rw [he]
  show (t.insertNoResize id obj).count ≤ s.count + 1
  rw [count_insertNoResize t id obj hl, hc]
  split <;> omega

/-- A write over a present object does not grow the count. -/
theorem size_insert_le_of_getElem? (s : ObjectStore) (id : SeLe4n.ObjId)
    (obj old : KernelObject) (_hExt : s.invExt) (h : s[id]? = some old) :
    (s.insert id obj).size ≤ s.size := by
  rw [insert_eq_mapValueAt_of_findsKey _ (findsKey_of_getElem? h), mapValueAt_size]
  exact Nat.le_refl _

/-- A write keeps a free slot free. -/
theorem insert_size_lt_capacity (s : ObjectStore) (id : SeLe4n.ObjId)
    (obj : KernelObject) (_hExt : s.invExt) (hSize : s.size < s.capacity) :
    (s.insert id obj).size < (s.insert id obj).capacity := by
  obtain ⟨t, hr, hc, -, hl, he, hfit, hgrow⟩ := insert_spec s id obj
  rw [he, capacity_insertNoResize]
  show (t.insertNoResize id obj).count < t.capacity
  rw [count_insertNoResize t id obj hl, hc]
  have hs : s.count < s.capacity := hSize
  split
  · next hAbs =>
    cases hf : s.fits id
    · have := hgrow hf; omega
    · have hts := hfit hf; subst hts
      unfold fits at hf
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hf
      rcases hf.2 with h | h
      · exact absurd hAbs (findsKey_iff.1 h)
      · exact h
  · cases hf : s.fits id
    · have := hgrow hf; omega
    · rw [hfit hf]; exact hs

end ObjectStore

namespace ObjectStore

/-- A lookup after a removal: nothing at the removed id, and what it read
before at any other. -/
private theorem getElem?_erase (s : ObjectStore) (id id' : SeLe4n.ObjId) :
    (s.erase id)[id']? = if id == id' then none else s[id']? := by
  unfold erase
  split
  · next hl =>
    split
    · next v hv =>
      rw [getElem?_slots, getElem?_slots]
      simp only [Array.size_set]
      by_cases e : id = id'
      · subst e; simp [hl]
      · have hv' : id.val ≠ id'.val := fun h => e (objId_val_eq_iff.1 h)
        simp [Array.getElem_set, hv', e]
    · next hv =>
      by_cases e : id = id'
      · subst e; rw [if_pos (beq_self_eq_true _), getElem?_slots, dif_pos hl, hv]
      · rw [if_neg (fun h => e (eq_of_beq h))]
  · next hl =>
    by_cases e : id = id'
    · subst e; rw [if_pos (beq_self_eq_true _), getElem?_slots, dif_neg hl]
    · rw [if_neg (fun h => e (eq_of_beq h))]

/-- A lookup after a removal of the same id reads nothing. -/
theorem getElem?_erase_self (s : ObjectStore) (id : SeLe4n.ObjId)
    (_hExt : s.invExt) : (s.erase id)[id]? = none := by
  rw [getElem?_erase, if_pos (beq_self_eq_true _)]

/-- A lookup after a removal of another id reads what it read before. -/
theorem getElem?_erase_ne (s : ObjectStore) (id id' : SeLe4n.ObjId)
    (hNe : ¬(id == id') = true) (_hExt : s.invExt) (_hSize : s.size < s.capacity) :
    (s.erase id)[id']? = s[id']? := by
  rw [getElem?_erase, if_neg hNe]

/-- A removal keeps the store's capacity. -/
@[simp] theorem erase_capacity (s : ObjectStore) (id : SeLe4n.ObjId) :
    (s.erase id).capacity = s.capacity := by
  unfold erase capacity; split
  · split <;> simp
  · rfl

/-- A removal counts down a present id. -/
private theorem count_erase (s : ObjectStore) (id : SeLe4n.ObjId) :
    (s.erase id).count = if s[id]? = none then s.count else s.count - 1 := by
  unfold erase
  split
  · next hl =>
    split
    · next v hv => rw [if_neg (by rw [getElem?_slots, dif_pos hl, hv]; simp)]
    · next hv => rw [if_pos (by rw [getElem?_slots, dif_pos hl, hv])]
  · next hl => rw [if_pos (by rw [getElem?_slots, dif_neg hl])]

/-- A removal keeps the store well-formed. -/
theorem invExt_erase (s : ObjectStore) (id : SeLe4n.ObjId) (hExt : s.invExt)
    (_hSize : s.size < s.capacity) : (s.erase id).invExt := by
  unfold invExt
  rw [count_erase]
  split
  · next hAbs =>
    rw [hExt]
    exact entries_length_of_present fun k => by
      rw [getElem?_erase]; by_cases e : id = k
      · subst e; simp [hAbs]
      · simp [e]
  · next hPres =>
    have := entries_length_of_present_add (s := s.erase id) (s' := s) (id := id)
      (s.getElem?_erase_self id hExt) (fun k => by
        rw [getElem?_erase]; by_cases e : id = k
        · subst e; simp [hPres]
        · simp [e, Ne.symm e])
    rw [hExt]; omega

/-- A removal keeps a free slot free. -/
theorem erase_size_lt_capacity (s : ObjectStore) (id : SeLe4n.ObjId)
    (hSize : s.size < s.capacity) : (s.erase id).size < (s.erase id).capacity := by
  rw [erase_capacity]
  show (s.erase id).count < s.capacity
  rw [count_erase]
  have : s.count < s.capacity := hSize
  split <;> omega

/-- Removing an id after an in-place update there is removing it. -/
theorem erase_mapValueAt (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : (s.mapValueAt id f).erase id = s.erase id := by
  cases hk : s[id]? with
  | none => rw [mapValueAt_of_getElem?_none hk]
  | some v =>
    have hl : id.val < s.slots.size := by
      rw [getElem?_slots] at hk; split at hk
      · assumption
      · cases hk
    have hv : s.slots[id.val] = some v := by rw [getElem?_slots, dif_pos hl] at hk; exact hk
    unfold erase
    simp only [mapValueAt, Array.size_modify, dif_pos hl, Array.getElem_modify, if_true, hv,
      Option.map_some]
    congr 1
    apply Array.ext (by simp)
    intro i h1 h2
    simp only [Array.getElem_set, Array.getElem_modify]
    split <;> simp_all

/-! ### The empty store -/

/-- An empty store holds no object. -/
theorem getElem?_empty (cap : Nat) (h : 4 ≤ cap) (k : SeLe4n.ObjId) :
    (ObjectStore.empty cap h)[k]? = none := by
  rw [getElem?_slots]; simp [empty]

/-- An empty store has the slots it was made with. -/
theorem capacity_empty (cap : Nat) (h : 4 ≤ cap) : (ObjectStore.empty cap h).capacity = cap :=
  rfl

/-- The empty store holds no object. -/
theorem getElem?_emptyCollection (k : SeLe4n.ObjId) : ({} : ObjectStore)[k]? = none :=
  getElem?_empty 16 (by decide) k

private theorem entries_empty (cap : Nat) (h : 4 ≤ cap) : (ObjectStore.empty cap h).entries = [] := by
  rw [entries_eq, List.filterMap_eq_nil_iff]
  intro i _
  show ((ObjectStore.empty cap h)[(⟨i⟩ : SeLe4n.ObjId)]?).map _ = none
  rw [getElem?_empty]; rfl

/-- An empty store is well-formed with room to spare. -/
theorem invExtK_empty (cap : Nat) (h : 4 ≤ cap) : (ObjectStore.empty cap h).invExtK := by
  refine ⟨?_, ?_, ?_⟩
  · unfold invExt; rw [entries_empty]; rfl
  · show 0 < cap; omega
  · exact h

end ObjectStore

namespace ObjectStore

/-! ### Folds over the stored objects -/

/-- A property every step keeps holds after a fold over the store. -/
theorem fold_preserves {γ : Type} (s : ObjectStore) (init : γ)
    (f : γ → SeLe4n.ObjId → KernelObject → γ) (P : γ → Prop) (hInit : P init)
    (hStep : ∀ acc k v, P acc → P (f acc k v)) : P (s.fold init f) := by
  rw [fold_eq_foldl_entries]
  generalize s.entries = l
  induction l generalizing init with
  | nil => exact hInit
  | cons p l ih => exact ih _ (hStep _ _ _ hInit)

/-- A property every step at a stored object keeps holds after a fold over
the store. -/
theorem fold_preserves_of_lookup {γ : Type} (s : ObjectStore) (init : γ)
    (f : γ → SeLe4n.ObjId → KernelObject → γ) (P : γ → Prop) (_hExt : s.invExt)
    (hInit : P init) (hStep : ∀ acc k v, s[k]? = some v → P acc → P (f acc k v)) :
    P (s.fold init f) := by
  rw [fold_eq_foldl_entries]
  have hl : ∀ p ∈ s.entries, s[p.1]? = some p.2 := fun p hp => mem_entries.1 hp
  generalize s.entries = l at hl
  induction l generalizing init with
  | nil => exact hInit
  | cons p l ih =>
    exact ih _ (hStep _ _ _ (hl p (List.mem_cons_self ..)) hInit)
      (fun q hq => hl q (List.mem_cons_of_mem _ hq))

/-- A fold visits each stored object once: a fact a step at an id establishes,
and steps at other ids keep, holds of that id after the fold. -/
theorem fold_pointwise {γ : Type} (s : ObjectStore) (init : γ)
    (f : γ → SeLe4n.ObjId → KernelObject → γ)
    (Pre : SeLe4n.ObjId → γ → Prop) (Q : SeLe4n.ObjId → γ → Prop) (_hExt : s.invExt)
    (hPreInit : ∀ k, Pre k init)
    (hPreStable : ∀ acc k k' v', k ≠ k' → Pre k acc → Pre k (f acc k' v'))
    (hEstablish : ∀ acc k v, s[k]? = some v → Pre k acc → Q k (f acc k v))
    (hStable : ∀ acc k k' v', k ≠ k' → Q k acc → Q k (f acc k' v'))
    (k : SeLe4n.ObjId) (v : KernelObject) (hk : s[k]? = some v) :
    Q k (s.fold init f) := by
  rw [fold_eq_foldl_entries]
  have hl : ∀ p ∈ s.entries, s[p.1]? = some p.2 := fun p hp => mem_entries.1 hp
  have hnd := s.entries_keys_nodup
  have hm : (k, v) ∈ s.entries := mem_entries.2 hk
  have hPre := hPreInit k
  clear hPreInit
  generalize s.entries = l at hl hnd hm
  induction l generalizing init with
  | nil => cases hm
  | cons p l ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    by_cases e : p.1 = k
    · -- the step at `k`, then steps at other ids
      have hkl : k ∉ l.map Prod.fst := e ▸ hnd.1
      have hQ : Q k (f init p.1 p.2) := by
        rw [e]; exact hEstablish _ _ _ (e ▸ hl p (List.mem_cons_self ..)) hPre
      clear ih hm hl hnd
      generalize f init p.1 p.2 = acc at hQ
      induction l generalizing acc with
      | nil => exact hQ
      | cons q l ih2 =>
        simp only [List.map_cons, List.mem_cons, not_or] at hkl
        exact ih2 hkl.2 _ (hStable _ _ _ _ hkl.1 hQ)
    · have hm' : (k, v) ∈ l := by
        rcases List.mem_cons.1 hm with h | h
        · exact absurd (congrArg Prod.fst h).symm e
        · exact h
      have hl' : ∀ q ∈ l, s[q.1]? = some q.2 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
      have hPre' : Pre k (f init p.1 p.2) := hPreStable init k p.1 p.2 (Ne.symm e) hPre
      exact ih _ hPre' hl' hnd.2 hm'

end ObjectStore

namespace ObjectStore

/-- A fold that ors a test over the stored objects holds exactly when some
stored object passes it. -/
theorem fold_or_false_iff (s : ObjectStore) (f : SeLe4n.ObjId → KernelObject → Bool)
    (_hExt : s.invExt) :
    s.fold false (fun acc k v => acc || f k v) = true ↔ ∃ k v, s[k]? = some v ∧ f k v = true := by
  rw [fold_eq_foldl_entries]
  have key : ∀ (l : List (SeLe4n.ObjId × KernelObject)) (b : Bool),
      l.foldl (fun acc p => acc || f p.1 p.2) b = true ↔ b = true ∨ ∃ p ∈ l, f p.1 p.2 = true := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih => intro b; rw [List.foldl_cons, ih]; simp [or_assoc]
  rw [key]
  simp only [Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨⟨k, v⟩, hm, h⟩; exact ⟨k, v, mem_entries.1 hm, h⟩
  · rintro ⟨k, v, hk, h⟩; exact ⟨(k, v), mem_entries.2 hk, h⟩

private theorem foldl_and_true_iff (f : SeLe4n.ObjId → KernelObject → Bool) :
    ∀ (l : List (SeLe4n.ObjId × KernelObject)) (b : Bool),
      l.foldl (fun acc p => acc && f p.1 p.2) b = true ↔ b = true ∧ ∀ p ∈ l, f p.1 p.2 = true := by
  intro l
  induction l with
  | nil => simp
  | cons p l ih => intro b; rw [List.foldl_cons, ih]; simp [and_assoc]

/-- A fold that ands a test over the stored objects, when it holds, holds of
each stored object. -/
theorem fold_and_true_of_getElem? (s : ObjectStore)
    (f : SeLe4n.ObjId → KernelObject → Bool)
    (hFold : s.fold true (fun acc k v => acc && f k v) = true)
    {k : SeLe4n.ObjId} {v : KernelObject} (hGet : s[k]? = some v) : f k v = true := by
  rw [fold_eq_foldl_entries, foldl_and_true_iff] at hFold
  exact hFold.2 (k, v) (mem_entries.2 hGet)

/-- A fold that ands a test holding of every stored object holds. -/
theorem fold_and_true_of_forall_getElem? (s : ObjectStore)
    (f : SeLe4n.ObjId → KernelObject → Bool) (_hExt : s.invExt)
    (h : ∀ k v, s[k]? = some v → f k v = true) :
    s.fold true (fun acc k v => acc && f k v) = true := by
  rw [fold_eq_foldl_entries, foldl_and_true_iff]
  exact ⟨rfl, fun p hp => h p.1 p.2 (mem_entries.1 hp)⟩

private theorem mem_foldl_elim_cons {β : Type} (g : SeLe4n.ObjId → KernelObject → Option β) (x : β) :
    ∀ (l : List (SeLe4n.ObjId × KernelObject)) (acc : List β),
      x ∈ l.foldl (fun acc p => (g p.1 p.2).elim acc (· :: acc)) acc ↔
        x ∈ acc ∨ ∃ p ∈ l, g p.1 p.2 = some x := by
  intro l
  induction l with
  | nil => simp
  | cons p l ih =>
    intro acc
    rw [List.foldl_cons, ih]
    cases hg : g p.1 p.2 with
    | none => simp [hg]
    | some y =>
      have hc : (∃ q, q ∈ p :: l ∧ g q.1 q.2 = some x) ↔
          g p.1 p.2 = some x ∨ ∃ q, q ∈ l ∧ g q.1 q.2 = some x := by
        constructor
        · rintro ⟨q, hq, h⟩
          rcases List.mem_cons.1 hq with rfl | hq
          · exact Or.inl h
          · exact Or.inr ⟨q, hq, h⟩
        · rintro (h | ⟨q, hq, h⟩)
          · exact ⟨p, List.mem_cons_self .., h⟩
          · exact ⟨q, List.mem_cons_of_mem _ hq, h⟩
      rw [hc, hg]
      simp only [Option.elim_some, List.mem_cons, Option.some.injEq]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h.symm)
        · exact Or.inr h

/-- A collecting fold lists exactly what some stored object yields. -/
theorem mem_fold_elim_cons_iff {β : Type} (s : ObjectStore) (_hExt : s.invExt)
    (g : SeLe4n.ObjId → KernelObject → Option β) (x : β) :
    x ∈ s.fold [] (fun acc k v => (g k v).elim acc (· :: acc)) ↔
      ∃ k v, s[k]? = some v ∧ g k v = some x := by
  rw [fold_eq_foldl_entries, mem_foldl_elim_cons]
  simp only [List.not_mem_nil, false_or]
  constructor
  · rintro ⟨⟨k, v⟩, hm, h⟩; exact ⟨k, v, mem_entries.1 hm, h⟩
  · rintro ⟨k, v, hk, h⟩; exact ⟨(k, v), mem_entries.2 hk, h⟩

/-- Whatever a collecting fold lists, some object yielded (with no
well-formedness premise). -/
theorem exists_of_mem_fold_elim_cons {β : Type} (s : ObjectStore)
    (g : SeLe4n.ObjId → KernelObject → Option β) (x : β)
    (h : x ∈ s.fold [] (fun acc k v => (g k v).elim acc (· :: acc))) :
    ∃ k v, g k v = some x := by
  rw [fold_eq_foldl_entries, mem_foldl_elim_cons] at h
  rcases h with h | ⟨p, -, hp⟩
  · cases h
  · exact ⟨p.1, p.2, hp⟩

/-- A collecting fold whose step yields nothing lists nothing. -/
theorem fold_elim_cons_eq_nil {β : Type} (s : ObjectStore)
    (g : SeLe4n.ObjId → KernelObject → Option β) (h : ∀ k v, g k v = none) :
    s.fold [] (fun acc k v => (g k v).elim acc (· :: acc)) = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro x hx
  obtain ⟨k, v, hk⟩ := s.exists_of_mem_fold_elim_cons g x hx
  rw [h] at hk; cases hk

end ObjectStore

namespace ObjectStore

/-- The list is the walk's entries, last first. -/
theorem toList_eq_entries_reverse (s : ObjectStore) : s.toList = s.entries.reverse := by
  unfold toList
  rw [fold_eq_foldl_entries]
  have : ∀ (l : List (SeLe4n.ObjId × KernelObject)) acc,
      l.foldl (fun acc p => (p.1, p.2) :: acc) acc = l.reverse ++ acc := by
    intro l; induction l with
    | nil => simp
    | cons p l ih => intro acc; simp [ih]
  rw [this, List.append_nil]

/-- The empty store lists nothing. -/
theorem toList_emptyCollection : ({} : ObjectStore).toList = [] := by
  rw [toList_eq_entries_reverse, show ({} : ObjectStore) = empty 16 (by decide) from rfl,
    entries_empty]; rfl

/-- A fold is the left fold of the listed objects, last listed first. -/
theorem fold_eq_toList_reverse_foldl {γ : Type} (s : ObjectStore) (init : γ)
    (f : γ → SeLe4n.ObjId → KernelObject → γ) :
    s.fold init f = s.toList.reverse.foldl (fun acc p => f acc p.1 p.2) init := by
  rw [toList_eq_entries_reverse, List.reverse_reverse, fold_eq_foldl_entries]

/-- The listed ids are distinct. -/
theorem toList_keys_nodup (s : ObjectStore) (_hExt : s.invExt) :
    (s.toList.map Prod.fst).Nodup := by
  rw [toList_eq_entries_reverse, List.map_reverse, List.Nodup, List.pairwise_reverse]
  exact s.entries_keys_nodup.imp Ne.symm

/-- An id is listed exactly when the store holds it. -/
theorem mem_toList_keys_iff (s : ObjectStore) (_hExt : s.invExt) (k : SeLe4n.ObjId) :
    k ∈ s.toList.map Prod.fst ↔ s[k]? ≠ none := by
  rw [toList_eq_entries_reverse, List.map_reverse, List.mem_reverse]
  exact mem_keys_iff

/-- The list has one entry per stored object. -/
theorem toList_length (s : ObjectStore) (hExt : s.invExt) : s.toList.length = s.size := by
  rw [toList_eq_entries_reverse, List.length_reverse]; exact hExt.symm

/-- A stored object is listed with its id. -/
theorem toList_contains_of_getElem? (s : ObjectStore) (k : SeLe4n.ObjId)
    (v : KernelObject) (_hExt : s.invExt) (h : s[k]? = some v) : (k, v) ∈ s.toList := by
  rw [toList_eq_entries_reverse, List.mem_reverse]; exact mem_entries.2 h

/-- An id the store does not hold is listed with no object. -/
theorem toList_absent_of_getElem?_none (s : ObjectStore) (k : SeLe4n.ObjId)
    (_hExt : s.invExt) (h : s[k]? = none) (v : KernelObject) : (k, v) ∉ s.toList := by
  rw [toList_eq_entries_reverse, List.mem_reverse, mem_entries, h]; simp

/-- No two listed entries share an id. -/
theorem toList_pairwise_keys_ne (s : ObjectStore) (hExt : s.invExt) :
    s.toList.Pairwise (fun a b => a.1 ≠ b.1) :=
  List.pairwise_map.mp (s.toList_keys_nodup hExt)

/-- There are as many ids as the store holds objects. -/
theorem keys_length (s : ObjectStore) (hInv : s.invExt) : s.keys.length = s.size := by
  rw [← entries_length_eq_keys]; exact hInv.symm

/-- Every stored object's id is listed. -/
theorem mem_keys {s : ObjectStore} {x : SeLe4n.ObjId} {o : KernelObject}
    (h : s[x]? = some o) : x ∈ s.keys :=
  mem_keys_iff.2 (by rw [h]; simp)

/-- Each id is listed once. -/
theorem keys_nodup {s : ObjectStore} (_hInv : s.invExt) : s.keys.Nodup := s.keys_nodup'

/-- Distinct ids the store holds number at most its count. -/
theorem length_le_size_of_nodup_present (s : ObjectStore) (hExt : s.invExt)
    (L : List SeLe4n.ObjId) (hL : L.Nodup) (hP : ∀ k ∈ L, s[k]? ≠ none) : L.length ≤ s.size := by
  rw [← s.keys_length hExt]
  exact length_le_of_nodup_subset hL fun k hk => mem_keys_iff.2 (hP k hk)

/-- The count is at most the length of a duplicate-free list naming (through an
injective `f`) every stored id. -/
theorem size_le_length_of_keys_mem (f : SeLe4n.ObjId → Nat)
    (hf : ∀ a b, f a = f b → a = b) (S : List Nat) (_hS : S.Nodup) (s : ObjectStore)
    (hExt : s.invExt) (_hLt : s.size < s.capacity) (hKeys : ∀ k v, s[k]? = some v → f k ∈ S) :
    s.size ≤ S.length := by
  rw [← s.keys_length hExt, ← List.length_map (f := f)]
  refine length_le_of_nodup_subset ?_ ?_
  · rw [List.Nodup, List.pairwise_map]
    exact s.keys_nodup'.imp fun hne e => hne (hf _ _ e)
  · intro n hn
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (mem_keys_iff.1 hk)
    exact hKeys k v hv

/-- Two stores holding the same ids hold as many objects. -/
theorem size_eq_of_present_iff (s s' : ObjectStore) (hExt : s.invExt)
    (hExt' : s'.invExt) (h : ∀ k : SeLe4n.ObjId, s[k]? ≠ none ↔ s'[k]? ≠ none) : s.size = s'.size := by
  show s.count = s'.count
  rw [hExt, hExt']; exact entries_length_of_present h

/-- A fold whose step reads only the id, and whose steps commute, is the left
fold of any duplicate-free list of the stored ids. -/
theorem fold_eq_foldl_of_keys {γ : Type} (s : ObjectStore) (_hExt : s.invExt)
    (l : List SeLe4n.ObjId) (hl : l.Nodup) (hMem : ∀ k, k ∈ l ↔ s[k]? ≠ none)
    (f : γ → SeLe4n.ObjId → KernelObject → γ) (g : γ → SeLe4n.ObjId → γ)
    (hfg : ∀ acc k v, s[k]? = some v → f acc k v = g acc k)
    (comm : ∀ z x y, g (g z x) y = g (g z y) x) (init : γ) :
    s.fold init f = l.foldl g init := by
  rw [fold_eq_foldl_entries]
  have h1 : s.entries.foldl (fun acc p => f acc p.1 p.2) init = s.keys.foldl g init := by
    unfold keys
    rw [List.foldl_map]
    have hm : ∀ p ∈ s.entries, s[p.1]? = some p.2 := fun p hp => mem_entries.1 hp
    generalize s.entries = L at hm
    induction L generalizing init with
    | nil => rfl
    | cons p L ih =>
      simp only [List.foldl_cons]
      rw [hfg _ _ _ (hm p (List.mem_cons_self ..))]
      exact ih _ fun q hq => hm q (List.mem_cons_of_mem _ hq)
  rw [h1]
  exact (perm_of_nodup_of_mem_iff s.keys_nodup' hl fun k => by
    rw [mem_keys_iff, hMem]).foldl_eq' (fun x _ y _ z => comm z x y) init

/-! ### What a walk sees, slot by slot -/

/-- What a walk over the store sees through `view`, in id order: for each slot,
the id and the view of its object.  Two stores with one slot view fold alike
under any step that reads only the view (`fold_eq_foldl_slotView`). -/
noncomputable def slotView {δ : Type} (s : ObjectStore) (view : KernelObject → δ) :
    List (Option (SeLe4n.ObjId × δ)) :=
  (List.range s.capacity).map fun i => (s.get? ⟨i⟩).map fun o => (⟨i⟩, view o)

/-- An in-place update that keeps the view of the object it rewrites keeps the
slot view. -/
theorem slotView_mapValueAt {δ : Type} (s : ObjectStore) (k : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) (view : KernelObject → δ)
    (h : ∀ v, s[k]? = some v → view (f v) = view v) :
    (s.mapValueAt k f).slotView view = s.slotView view := by
  unfold slotView
  rw [mapValueAt_capacity]
  apply List.map_congr_left
  intro i _
  show ((s.mapValueAt k f)[(⟨i⟩ : SeLe4n.ObjId)]?).map _ = (s[(⟨i⟩ : SeLe4n.ObjId)]?).map _
  rw [getElem?_mapValueAt]
  split
  · next e =>
    have e' : k = ⟨i⟩ := eq_of_beq e
    cases hv : s[(⟨i⟩ : SeLe4n.ObjId)]? with
    | none => rfl
    | some v => simp [h v (e' ▸ hv)]
  · rfl

/-- A fold whose step reads only the view is the left fold of the slot view. -/
theorem fold_eq_foldl_slotView {γ δ : Type} (s : ObjectStore)
    (view : KernelObject → δ) (g : γ → SeLe4n.ObjId → δ → γ) (init : γ) :
    s.fold init (fun acc k o => g acc k (view o)) =
      (s.slotView view).foldl (fun acc slot =>
        match slot with
        | some (k, d) => g acc k d
        | none => acc) init := by
  rw [fold_eq_foldl_entries, entries_eq]
  unfold slotView
  rw [List.foldl_map]
  generalize List.range s.capacity = l
  induction l generalizing init with
  | nil => rfl
  | cons i l ih =>
    simp only [List.filterMap_cons, List.foldl_cons]
    simp only [entryAt] at ih ⊢
    cases s.get? ⟨i⟩ <;> simp [ih]

end ObjectStore

end SeLe4n.Model
