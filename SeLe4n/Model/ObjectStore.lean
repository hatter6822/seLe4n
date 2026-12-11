-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.Object
import SeLe4n.Kernel.RobinHood.Bridge
import SeLe4n.Kernel.RobinHood.Invariant.MapValueAt
import SeLe4n.Kernel.RobinHood.Invariant.InPlaceCommute
import SeLe4n.Model.TableToList

/-!
# The object store's interface

`SystemState.objects` has the type `ObjectStore`, and its readers and writers
use this interface: a lookup `s[id]?`, a write `s.insert id obj`, the store's
well-formedness `s.invExt`, and what a lookup reads after a write
(`getElem?_insert_self`, `getElem?_insert_ne`, the two together
`getElem?_insert`), that a write keeps the
store well-formed (`invExt_insert`, and `invExtK_insert` while the table's
load bound is part of it), that an update in place of a present object is the
write of its new value (`modify_of_getElem?`), what a lookup reads after one
(`getElem?_mapValueAt`) and that it keeps the store well-formed
(`invExt_mapValueAt`), and what a lookup reads after a removal of the same id
(`getElem?_erase_self`).

`ObjectStore` is a structure of its own (WS-SX SX53.3 part 3.7.4.13), so a
reader or writer reaches the objects only through the operations and lemmas
below; none reaches the representation underneath by unfolding.  That
representation is still the Robin Hood table, held in the one field `table`,
until an array indexed by object id replaces it; only this file changes when
it does.  A structure with one field is represented by that field in compiled
code, and every operation is `@[inline]`, so the wrapper costs nothing at run
time.
-/

namespace SeLe4n.Model

open SeLe4n.Kernel.RobinHood

/-- The kernel's object store: the objects by id. -/
structure ObjectStore where
  /-- The representation: the Robin Hood table of objects by id. -/
  table : RHTable SeLe4n.ObjId KernelObject

namespace ObjectStore

/-- The object stored at `id`, if any. -/
@[inline] def get? (s : ObjectStore) (id : SeLe4n.ObjId) : Option KernelObject :=
  s.table.get? id

/-- Proof-bounded lookup (required by `GetElem?`). -/
instance : GetElem ObjectStore SeLe4n.ObjId KernelObject (fun s id => (s.get? id).isSome) where
  getElem s id h := (s.get? id).get h

/-- The lookup `s[id]?`. -/
instance : GetElem? ObjectStore SeLe4n.ObjId KernelObject (fun s id => (s.get? id).isSome) where
  getElem? s id := s.get? id
  getElem! s id := (s.get? id).getD default

/-- The bracket lookup is `get?`. -/
theorem getElem?_eq_get? (s : ObjectStore) (id : SeLe4n.ObjId) : s[id]? = s.get? id := rfl

/-- Write `obj` at `id`. -/
@[inline] def insert (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject) : ObjectStore :=
  ⟨s.table.insert id obj⟩

/-- Write `obj` at `id` without growing the store (the write a presized store
makes: `SystemState.objects_insert_eq_insertNoResize`). -/
@[inline] def insertNoResize (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject) :
    ObjectStore :=
  ⟨s.table.insertNoResize id obj⟩

/-- Remove the object at `id`. -/
@[inline] def erase (s : ObjectStore) (id : SeLe4n.ObjId) : ObjectStore :=
  ⟨s.table.erase id⟩

/-- Rewrite the object at `id` by `f`, if one is stored there. -/
@[inline] def modify (s : ObjectStore) (id : SeLe4n.ObjId) (f : KernelObject → KernelObject) :
    ObjectStore :=
  ⟨s.table.modify id f⟩

/-- Rewrite the object at `id` by `f` in its place, if one is stored there. -/
@[inline] def mapValueAt (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : ObjectStore :=
  ⟨s.table.mapValueAt id f⟩

/-- Rewrite the object at `id` by an `f` that leaves every object as it is
(`modifyInPlace_of_id`), in its place. -/
@[inline] def modifyInPlace (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : ObjectStore :=
  ⟨s.table.modifyInPlace id f⟩

/-- The store's entry for `id`, as stored (the compiled read's form:
`get?_eq_getEntry?_map`). -/
@[inline] def getEntry? (s : ObjectStore) (id : SeLe4n.ObjId) :
    Option (RHEntry SeLe4n.ObjId KernelObject) :=
  s.table.getEntry? id

/-- Whether the store holds an object at `id`, asked without reading it. -/
@[inline] def findsKey (s : ObjectStore) (id : SeLe4n.ObjId) : Bool :=
  s.table.findsKey id

/-- The number of objects stored. -/
@[inline] def size (s : ObjectStore) : Nat := s.table.size

/-- The number of ids the store has room for before a write grows it. -/
@[inline] def capacity (s : ObjectStore) : Nat := s.table.capacity

/-- Fold `f` over the stored objects. -/
@[inline] def fold {γ : Type} (s : ObjectStore) (init : γ)
    (f : γ → SeLe4n.ObjId → KernelObject → γ) : γ :=
  s.table.fold init f

/-- The stored objects with their ids. -/
@[inline] def toList (s : ObjectStore) : List (SeLe4n.ObjId × KernelObject) := s.table.toList

/-- The ids of the stored objects. -/
def keys (s : ObjectStore) : List SeLe4n.ObjId :=
  s.table.slots.toList.filterMap fun o => o.map (·.key)

/-- The store's well-formedness. -/
def invExt (s : ObjectStore) : Prop := s.table.invExt

/-- The store's well-formedness with room to spare (the table's load bound). -/
def invExtK (s : ObjectStore) : Prop := s.table.invExtK

/-- An empty store with room for `cap` objects, built afresh at each call. -/
@[inline] def emptyFresh (cap : Nat) (h : 4 ≤ cap) : ObjectStore := ⟨RHTable.emptyFresh cap h⟩

/-- An empty store with room for `cap` objects. -/
def empty (cap : Nat) (h : 4 ≤ cap) : ObjectStore := ⟨RHTable.empty cap h⟩

/-- A store holding `entries`, written in order into an empty store with room
for 16 objects (it grows as it fills). -/
def ofList (entries : List (SeLe4n.ObjId × KernelObject)) : ObjectStore :=
  entries.foldl (fun acc kv => acc.insert kv.1 kv.2) (empty 16 (by decide))

/-- The empty store. -/
instance : EmptyCollection ObjectStore := ⟨⟨{}⟩⟩

instance : Inhabited ObjectStore := ⟨{}⟩

/-- A fresh empty store is the empty store. -/
@[simp] theorem emptyFresh_eq (cap : Nat) (h : 4 ≤ cap) : emptyFresh cap h = empty cap h := by
  unfold emptyFresh empty; rw [RHTable.emptyFresh_eq]

end ObjectStore

/-- A lookup after a write to the same id reads the written object. -/
theorem ObjectStore.getElem?_insert_self (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hExt : s.invExt) : (s.insert id obj)[id]? = some obj :=
  RHTable.get_after_insert_eq s.table id obj hExt

/-- A lookup after a write to a different id reads what it read before. -/
theorem ObjectStore.getElem?_insert_ne (s : ObjectStore) {id id' : SeLe4n.ObjId} (obj : KernelObject)
    (hNe : id' ≠ id) (hExt : s.invExt) : (s.insert id obj)[id']? = s[id']? :=
  RHTable.get_after_insert_ne s.table id id' obj (fun h => hNe (eq_of_beq h).symm) hExt

/-- A lookup after a write: the written object at its own id, and what it
read before at any other. -/
theorem ObjectStore.getElem?_insert (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hExt : s.invExt) (id' : SeLe4n.ObjId) :
    (s.insert id obj)[id']? = if id == id' then some obj else s[id']? := by
  by_cases h : id = id'
  · subst h; rw [if_pos (beq_self_eq_true id)]; exact ObjectStore.getElem?_insert_self s id obj hExt
  · rw [if_neg (fun e => h (eq_of_beq e))]; exact ObjectStore.getElem?_insert_ne s obj (Ne.symm h) hExt

/-- A write keeps the store well-formed. -/
theorem ObjectStore.invExt_insert (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hExt : s.invExt) : (s.insert id obj).invExt :=
  RHTable.insert_preserves_invExt s.table id obj hExt

/-- A write keeps the store well-formed with room to spare (`invExtK`: the
table's form of well-formedness that also carries its load bound). -/
theorem ObjectStore.invExtK_insert (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hK : s.invExtK) : (s.insert id obj).invExtK :=
  RHTable.insert_preserves_invExtK s.table id obj hK

/-- An update of a present object in place is the write of its new value. -/
theorem ObjectStore.modify_of_getElem? {s : ObjectStore} {id : SeLe4n.ObjId} {obj : KernelObject}
    (h : s[id]? = some obj) (f : KernelObject → KernelObject) :
    s.modify id f = s.insert id (f obj) :=
  congrArg ObjectStore.mk (RHTable.modify_of_get? h f)

/-- An update of an absent id changes nothing. -/
theorem ObjectStore.modify_of_getElem?_none {s : ObjectStore} {id : SeLe4n.ObjId}
    (h : s[id]? = none) (f : KernelObject → KernelObject) : s.modify id f = s := by
  show ObjectStore.mk (s.table.modify id f) = s
  unfold RHTable.modify; rw [← RHTable_getElem?_eq_get?, show s.table[id]? = none from h]

/-- Writing an id the object it already holds changes nothing. -/
theorem ObjectStore.insert_eq_self_of_getElem? {s : ObjectStore} {id : SeLe4n.ObjId}
    {obj : KernelObject} (h : s[id]? = some obj) : s.insert id obj = s := by
  show ObjectStore.mk (s.table.insert id obj) = s
  rw [RHTable.insert_of_findsKey _ _ (RHTable.findsKey_of_get? h),
    RHTable.insertNoResize_eq_self_of_get? _ _ _ h]

/-- A lookup after an in-place update maps the updated id's object and reads
every other id unchanged. -/
theorem ObjectStore.getElem?_mapValueAt (s : ObjectStore) (id id' : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) :
    (s.mapValueAt id f)[id']? = if id == id' then s[id']?.map f else s[id']? :=
  RHTable.get?_mapValueAt s.table id id' f

/-- A lookup after a removal of the same id reads nothing. -/
theorem ObjectStore.getElem?_erase_self (s : ObjectStore) (id : SeLe4n.ObjId)
    (hExt : s.invExt) : (s.erase id)[id]? = none :=
  RHTable.get_after_erase_eq s.table id hExt

/-- An in-place update keeps the store well-formed. -/
theorem ObjectStore.invExt_mapValueAt (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) (hExt : s.invExt) : (s.mapValueAt id f).invExt :=
  RHTable.mapValueAt_invExt s.table id f hExt

/-- An in-place update keeps the store well-formed with room to spare. -/
theorem ObjectStore.invExtK_mapValueAt (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) (hK : s.invExtK) : (s.mapValueAt id f).invExtK :=
  ⟨RHTable.mapValueAt_invExt s.table id f hK.1, hK.2.1, hK.2.2⟩

/-! ### Writes where the id is already present

An in-place path writes only an id the store already holds
(`s.findsKey id`): such a write moves nothing else, needs no well-formedness
premise, and keeps every in-place question answered as before. -/

/-- A present id is one the store finds. -/
theorem ObjectStore.findsKey_of_getElem? {s : ObjectStore} {id : SeLe4n.ObjId} {obj : KernelObject}
    (h : s[id]? = some obj) : s.findsKey id = true :=
  RHTable.findsKey_of_get? h

/-- A write to a present id reads the written object there. -/
theorem ObjectStore.getElem?_insert_self_of_findsKey {s : ObjectStore} {id : SeLe4n.ObjId}
    (obj : KernelObject) (h : s.findsKey id = true) : (s.insert id obj)[id]? = some obj :=
  RHTable.get?_insert_self_of_findsKey obj h

/-- A write to a present id reads every other id unchanged. -/
theorem ObjectStore.getElem?_insert_ne_of_findsKey {s : ObjectStore} {id : SeLe4n.ObjId}
    (id' : SeLe4n.ObjId) (obj : KernelObject) (h : s.findsKey id = true) (hNe : id ≠ id') :
    (s.insert id obj)[id']? = s[id']? :=
  RHTable.get?_insert_ne_of_findsKey id' obj h hNe

/-- A write to a present id keeps every id found or not found as before. -/
theorem ObjectStore.findsKey_insert_of_findsKey {s : ObjectStore} {id : SeLe4n.ObjId}
    (id' : SeLe4n.ObjId) (obj : KernelObject) (h : s.findsKey id = true) :
    (s.insert id obj).findsKey id' = s.findsKey id' :=
  RHTable.findsKey_insert_of_findsKey id' obj h

/-- A write to a present id is the in-place update to the written object. -/
theorem ObjectStore.insert_eq_mapValueAt_of_findsKey {s : ObjectStore} {id : SeLe4n.ObjId}
    (obj : KernelObject) (h : s.findsKey id = true) :
    s.insert id obj = s.mapValueAt id (fun _ => obj) :=
  congrArg ObjectStore.mk (RHTable.insert_eq_mapValueAt_of_findsKey obj h)

/-- An in-place update keeps every id found or not found as before. -/
theorem ObjectStore.findsKey_mapValueAt (s : ObjectStore) (id id' : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : (s.mapValueAt id f).findsKey id' = s.findsKey id' :=
  RHTable.findsKey_mapValueAt s.table id id' f

/-- Two in-place updates at different ids commute. -/
theorem ObjectStore.mapValueAt_comm (s : ObjectStore) {id id' : SeLe4n.ObjId}
    (f g : KernelObject → KernelObject) (hNe : id ≠ id') :
    (s.mapValueAt id' g).mapValueAt id f = (s.mapValueAt id f).mapValueAt id' g :=
  congrArg ObjectStore.mk (RHTable.mapValueAt_comm s.table f g hNe)

/-- Two in-place updates at one id are the update by their composition. -/
theorem ObjectStore.mapValueAt_mapValueAt (s : ObjectStore) (id : SeLe4n.ObjId)
    (f g : KernelObject → KernelObject) :
    (s.mapValueAt id g).mapValueAt id f = s.mapValueAt id (f ∘ g) :=
  congrArg ObjectStore.mk (RHTable.mapValueAt_mapValueAt s.table id f g)

/-- A write to a present id commutes with an in-place update that keeps the
written object. -/
theorem ObjectStore.insert_mapValueAt_comm (s : ObjectStore) (x k : SeLe4n.ObjId)
    (F : KernelObject → KernelObject) {v : KernelObject} (obj : KernelObject)
    (hk : s[k]? = some v) (hF : F obj = obj) :
    (s.mapValueAt x F).insert k obj = (s.insert k obj).mapValueAt x F := by
  have hk' : (s.mapValueAt x F)[k]? = some (if x == k then F v else v) := by
    rw [ObjectStore.getElem?_mapValueAt, hk]; split <;> rfl
  rw [ObjectStore.insert_eq_mapValueAt_of_findsKey _ (ObjectStore.findsKey_of_getElem? hk),
    ObjectStore.insert_eq_mapValueAt_of_findsKey _ (ObjectStore.findsKey_of_getElem? hk')]
  by_cases hx : x = k
  · subst hx
    rw [ObjectStore.mapValueAt_mapValueAt, ObjectStore.mapValueAt_mapValueAt]
    congr 1; funext _; simp [hF]
  · exact (ObjectStore.mapValueAt_comm _ _ _ hx).symm

/-- A write to a present id commutes with an in-place update at another id. -/
theorem ObjectStore.insert_mapValueAt_comm_ne (s : ObjectStore) (x k : SeLe4n.ObjId)
    (F : KernelObject → KernelObject) {v : KernelObject} (obj : KernelObject)
    (hk : s[k]? = some v) (hx : x ≠ k) :
    (s.mapValueAt x F).insert k obj = (s.insert k obj).mapValueAt x F := by
  have hk' : (s.mapValueAt x F)[k]? = some v := by
    rw [ObjectStore.getElem?_mapValueAt, hk, if_neg (fun e => hx (eq_of_beq e))]
  rw [ObjectStore.insert_eq_mapValueAt_of_findsKey _ (ObjectStore.findsKey_of_getElem? hk),
    ObjectStore.insert_eq_mapValueAt_of_findsKey _ (ObjectStore.findsKey_of_getElem? hk')]
  exact (ObjectStore.mapValueAt_comm _ _ _ hx).symm

/-! ### Capacity and size

A write never shrinks the store, and an in-place update changes neither its
capacity nor its count. -/

/-- A write never shrinks the store's capacity. -/
theorem ObjectStore.capacity_le_insert (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject) :
    s.capacity ≤ (s.insert id obj).capacity :=
  RHTable.capacity_le_insert s.table id obj

/-- A lower bound on the capacity survives a write. -/
@[simp] theorem ObjectStore.le_capacity_insert {n : Nat} (s : ObjectStore) (id : SeLe4n.ObjId)
    (obj : KernelObject) (h : n ≤ s.capacity) : n ≤ (s.insert id obj).capacity :=
  RHTable.le_capacity_insert s.table id obj h

/-- A lower bound on the capacity survives an update. -/
@[simp] theorem ObjectStore.le_capacity_modify {n : Nat} (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) (h : n ≤ s.capacity) : n ≤ (s.modify id f).capacity :=
  RHTable.le_capacity_modify s.table id f h

/-- An in-place update keeps the store's capacity. -/
@[simp] theorem ObjectStore.mapValueAt_capacity (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : (s.mapValueAt id f).capacity = s.capacity := rfl

/-- An in-place update keeps the store's count. -/
@[simp] theorem ObjectStore.mapValueAt_size (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : (s.mapValueAt id f).size = s.size := rfl

/-- A lookup after a removal of another id reads what it read before (while
the store has a free slot). -/
theorem ObjectStore.getElem?_erase_ne (s : ObjectStore) (id id' : SeLe4n.ObjId)
    (hNe : ¬(id == id') = true) (hExt : s.invExt) (hSize : s.size < s.capacity) :
    (s.erase id)[id']? = s[id']? :=
  RHTable.get_after_erase_ne s.table id id' hNe hExt hSize

/-- A removal keeps the store well-formed (while it has a free slot). -/
theorem ObjectStore.invExt_erase (s : ObjectStore) (id : SeLe4n.ObjId) (hExt : s.invExt)
    (hSize : s.size < s.capacity) : (s.erase id).invExt :=
  RHTable.erase_preserves_invExt s.table id hExt hSize

/-- A removal keeps the store's capacity. -/
@[simp] theorem ObjectStore.erase_capacity (s : ObjectStore) (id : SeLe4n.ObjId) :
    (s.erase id).capacity = s.capacity := by
  show (s.table.erase id).capacity = s.table.capacity
  unfold RHTable.erase; simp only []; split <;> rfl

/-- A write keeps a free slot free. -/
theorem ObjectStore.insert_size_lt_capacity (s : ObjectStore) (id : SeLe4n.ObjId)
    (obj : KernelObject) (hExt : s.invExt) (hSize : s.size < s.capacity) :
    (s.insert id obj).size < (s.insert id obj).capacity :=
  RHTable.insert_size_lt_capacity s.table id obj hExt hSize s.table.hCapGe4

/-- Removing an id after an in-place update there is removing it. -/
theorem ObjectStore.erase_mapValueAt (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : (s.mapValueAt id f).erase id = s.erase id :=
  congrArg ObjectStore.mk (RHTable.erase_mapValueAt s.table id f)

/-- A removal keeps a free slot free. -/
theorem ObjectStore.erase_size_lt_capacity (s : ObjectStore) (id : SeLe4n.ObjId)
    (hSize : s.size < s.capacity) : (s.erase id).size < (s.erase id).capacity :=
  RHTable.erase_size_lt_capacity s.table id hSize

/-! ### Folds over the stored objects -/

/-- A property every step keeps holds after a fold over the store. -/
theorem ObjectStore.fold_preserves {γ : Type} (s : ObjectStore) (init : γ)
    (f : γ → SeLe4n.ObjId → KernelObject → γ) (P : γ → Prop) (hInit : P init)
    (hStep : ∀ acc k v, P acc → P (f acc k v)) : P (s.fold init f) :=
  RHTable.fold_preserves s.table init f P hInit hStep

/-- A property every step at a stored object keeps holds after a fold over
the store. -/
theorem ObjectStore.fold_preserves_of_lookup {γ : Type} (s : ObjectStore) (init : γ)
    (f : γ → SeLe4n.ObjId → KernelObject → γ) (P : γ → Prop) (hExt : s.invExt)
    (hInit : P init) (hStep : ∀ acc k v, s[k]? = some v → P acc → P (f acc k v)) :
    P (s.fold init f) :=
  RHTable.fold_preserves_of_lookup s.table init f P hExt hInit hStep

/-- A fold visits each stored object once: a fact a step at an id establishes,
and steps at other ids keep, holds of that id after the fold. -/
theorem ObjectStore.fold_pointwise {γ : Type} (s : ObjectStore) (init : γ)
    (f : γ → SeLe4n.ObjId → KernelObject → γ)
    (Pre : SeLe4n.ObjId → γ → Prop) (Q : SeLe4n.ObjId → γ → Prop) (hExt : s.invExt)
    (hPreInit : ∀ k, Pre k init)
    (hPreStable : ∀ acc k k' v', k ≠ k' → Pre k acc → Pre k (f acc k' v'))
    (hEstablish : ∀ acc k v, s[k]? = some v → Pre k acc → Q k (f acc k v))
    (hStable : ∀ acc k k' v', k ≠ k' → Q k acc → Q k (f acc k' v'))
    (k : SeLe4n.ObjId) (v : KernelObject) (hk : s[k]? = some v) :
    Q k (s.fold init f) :=
  RHTable.fold_pointwise s.table init f Pre Q hExt hPreInit hPreStable hEstablish hStable k v hk

/-! ### The empty store -/

/-- An empty store holds no object. -/
theorem ObjectStore.getElem?_empty (cap : Nat) (h : 4 ≤ cap) (k : SeLe4n.ObjId) :
    (ObjectStore.empty cap h)[k]? = none :=
  RHTable.getElem?_empty cap h k

/-- The empty store holds no object. -/
theorem ObjectStore.getElem?_emptyCollection (k : SeLe4n.ObjId) : ({} : ObjectStore)[k]? = none :=
  RHTable.getElem?_empty _ _ k

/-- The empty store holds no object. -/
theorem ObjectStore.size_emptyCollection : ({} : ObjectStore).size = 0 := rfl

/-- An empty store is well-formed with room to spare. -/
theorem ObjectStore.invExtK_empty (cap : Nat) (h : 4 ≤ cap) : (ObjectStore.empty cap h).invExtK :=
  RHTable.empty_invExtK cap h

/-- The empty store lists nothing. -/
theorem ObjectStore.toList_emptyCollection : ({} : ObjectStore).toList = [] :=
  RHTable.toList_empty _ _

/-- An empty store has the room it was made with. -/
theorem ObjectStore.capacity_empty (cap : Nat) (h : 4 ≤ cap) :
    (ObjectStore.empty cap h).capacity = cap := rfl

/-! ### The compiled forms -/

/-- A lookup reads the value of the stored entry. -/
theorem ObjectStore.get?_eq_getEntry?_map (s : ObjectStore) (id : SeLe4n.ObjId) :
    s[id]? = (s.getEntry? id).map RHEntry.value :=
  RHTable.get?_eq_getEntry?_map s.table id

/-- A write to a store with room below its load bound does not grow it. -/
theorem ObjectStore.insert_eq_insertNoResize_of_load (s : ObjectStore) (id : SeLe4n.ObjId)
    (obj : KernelObject) (h : (s.size + 1) * 4 < s.capacity * 3) :
    s.insert id obj = s.insertNoResize id obj :=
  congrArg ObjectStore.mk (RHTable.insert_eq_insertNoResize_of_load s.table id obj h)

/-- An in-place rewrite by an update that leaves every object as it is
changes nothing. -/
theorem ObjectStore.modifyInPlace_of_id (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) (hf : ∀ o, f o = o) : s.modifyInPlace id f = s :=
  congrArg ObjectStore.mk (RHTable.modifyInPlace_of_id s.table id f hf)

/-- An in-place rewrite keeps the store's capacity. -/
@[simp] theorem ObjectStore.modifyInPlace_capacity (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : (s.modifyInPlace id f).capacity = s.capacity :=
  RHTable.modifyInPlace_capacity s.table id f

/-! ### Counting the stored objects -/

/-- A write over a present object does not grow the count. -/
theorem ObjectStore.size_insert_le_of_getElem? (s : ObjectStore) (id : SeLe4n.ObjId)
    (obj old : KernelObject) (hExt : s.invExt) (h : s[id]? = some old) :
    (s.insert id obj).size ≤ s.size :=
  RHTable.size_insert_le_of_get? s.table id obj old hExt h

/-- Distinct ids the store holds number at most its count. -/
theorem ObjectStore.length_le_size_of_nodup_present (s : ObjectStore) (hExt : s.invExt)
    (L : List SeLe4n.ObjId) (hL : L.Nodup) (hP : ∀ k ∈ L, s[k]? ≠ none) : L.length ≤ s.size :=
  RHTable.length_le_size_of_nodup_present s.table hExt L hL hP

/-- The count is at most the length of a duplicate-free list naming (through an
injective `f`) every stored id. -/
theorem ObjectStore.size_le_length_of_keys_mem (f : SeLe4n.ObjId → Nat)
    (hf : ∀ a b, f a = f b → a = b) (S : List Nat) (hS : S.Nodup) (s : ObjectStore)
    (hExt : s.invExt) (hLt : s.size < s.capacity) (hKeys : ∀ k v, s[k]? = some v → f k ∈ S) :
    s.size ≤ S.length :=
  RHTable.size_le_length_of_keys_mem f hf S hS s.table hExt hLt hKeys

/-- The listed ids are distinct. -/
theorem ObjectStore.toList_keys_nodup (s : ObjectStore) (hExt : s.invExt) :
    (s.toList.map Prod.fst).Nodup :=
  SeLe4n.Model.toList_keys_nodup s.table hExt

/-- An id is listed exactly when the store holds it. -/
theorem ObjectStore.mem_toList_keys_iff (s : ObjectStore) (hExt : s.invExt) (k : SeLe4n.ObjId) :
    k ∈ s.toList.map Prod.fst ↔ s[k]? ≠ none :=
  SeLe4n.Model.mem_toList_keys_iff s.table hExt k

/-- The list has one entry per stored object. -/
theorem ObjectStore.toList_length (s : ObjectStore) (hExt : s.invExt) : s.toList.length = s.size :=
  SeLe4n.Model.toList_length s.table hExt

/-! ### The stored ids -/

/-- There are as many ids as the store holds objects. -/
theorem ObjectStore.keys_length (s : ObjectStore) (hInv : s.invExt) : s.keys.length = s.size := by
  unfold ObjectStore.keys
  show _ = s.table.size
  rw [List.length_filterMap_eq_countP, hInv.1.sizeCount]
  unfold SeLe4n.Kernel.RobinHood.countOccupied
  congr 1
  funext o
  cases o <;> rfl

/-- Every stored object's id is listed. -/
theorem ObjectStore.mem_keys {s : ObjectStore} {x : SeLe4n.ObjId} {o : KernelObject}
    (h : s[x]? = some o) : x ∈ s.keys := by
  obtain ⟨p, hp, e, he, hk, -⟩ := RHTable.get_some_slot_entry s.table x o h
  unfold ObjectStore.keys
  refine List.mem_filterMap.2 ⟨some e, ?_, ?_⟩
  · rw [← he]; exact Array.getElem_mem_toList _
  · simp only [Option.map_some, Option.some.injEq]; exact beq_iff_eq.1 hk

/-- Each id is listed once. -/
theorem ObjectStore.keys_nodup {s : ObjectStore} (hInv : s.invExt) : s.keys.Nodup := by
  unfold ObjectStore.keys
  apply List.pairwise_filterMap.2
  apply List.pairwise_iff_getElem.2
  intro i j hi hj hij b hb b' hb' e
  subst e
  have hiC : i < s.table.capacity := by
    rw [← s.table.hSlotsLen]; simpa using hi
  have hjC : j < s.table.capacity := by
    rw [← s.table.hSlotsLen]; simpa using hj
  rw [Array.getElem_toList] at hb hb'
  cases hI : s.table.slots[i] with
  | none => rw [hI] at hb; cases hb
  | some ei =>
    cases hJ : s.table.slots[j] with
    | none => rw [hJ] at hb'; cases hb'
    | some ej =>
      rw [hI] at hb; rw [hJ] at hb'
      simp only [Option.map_some, Option.some.injEq] at hb hb'
      have := hInv.2.2.1 i j hiC hjC ei ej hI hJ (by rw [hb, hb']; exact beq_self_eq_true _)
      omega

/-! ### Folds as lists -/

/-- A fold is the left fold of the listed objects, last listed first. -/
theorem ObjectStore.fold_eq_toList_reverse_foldl {γ : Type} (s : ObjectStore) (init : γ)
    (f : γ → SeLe4n.ObjId → KernelObject → γ) :
    s.fold init f = s.toList.reverse.foldl (fun acc p => f acc p.1 p.2) init :=
  SeLe4n.Model.fold_eq_toList_reverse_foldl s.table init f

/-- A fold whose step reads only the id, and whose steps commute, is the left
fold of any duplicate-free list of the stored ids. -/
theorem ObjectStore.fold_eq_foldl_of_keys {γ : Type} (s : ObjectStore) (hExt : s.invExt)
    (l : List SeLe4n.ObjId) (hl : l.Nodup) (hMem : ∀ k, k ∈ l ↔ s[k]? ≠ none)
    (f : γ → SeLe4n.ObjId → KernelObject → γ) (g : γ → SeLe4n.ObjId → γ)
    (hfg : ∀ acc k v, s[k]? = some v → f acc k v = g acc k)
    (comm : ∀ z x y, g (g z x) y = g (g z y) x) (init : γ) :
    s.fold init f = l.foldl g init :=
  SeLe4n.Model.fold_eq_foldl_of_keys s.table hExt l hl hMem f g hfg comm init

/-- A collecting fold lists exactly what some stored object yields. -/
theorem ObjectStore.mem_fold_elim_cons_iff {β : Type} (s : ObjectStore) (hExt : s.invExt)
    (g : SeLe4n.ObjId → KernelObject → Option β) (x : β) :
    x ∈ s.fold [] (fun acc k v => (g k v).elim acc (· :: acc)) ↔
      ∃ k v, s[k]? = some v ∧ g k v = some x :=
  SeLe4n.Model.mem_fold_elim_cons_iff s.table hExt g x

/-- Whatever a collecting fold lists, some object yielded (with no
well-formedness premise). -/
theorem ObjectStore.exists_of_mem_fold_elim_cons {β : Type} (s : ObjectStore)
    (g : SeLe4n.ObjId → KernelObject → Option β) (x : β)
    (h : x ∈ s.fold [] (fun acc k v => (g k v).elim acc (· :: acc))) :
    ∃ k v, g k v = some x :=
  SeLe4n.Model.exists_of_mem_fold_elim_cons s.table g x h

/-- A collecting fold whose step yields nothing lists nothing. -/
theorem ObjectStore.fold_elim_cons_eq_nil {β : Type} (s : ObjectStore)
    (g : SeLe4n.ObjId → KernelObject → Option β) (h : ∀ k v, g k v = none) :
    s.fold [] (fun acc k v => (g k v).elim acc (· :: acc)) = [] :=
  SeLe4n.Model.fold_elim_cons_eq_nil s.table g h

/-- Two stores holding the same ids hold as many objects. -/
theorem ObjectStore.size_eq_of_present_iff (s s' : ObjectStore) (hExt : s.invExt)
    (hExt' : s'.invExt) (h : ∀ k : SeLe4n.ObjId, s[k]? ≠ none ↔ s'[k]? ≠ none) : s.size = s'.size :=
  SeLe4n.Model.size_eq_of_present_iff s.table s'.table hExt hExt' h

/-! ### What a walk sees, slot by slot -/

/-- What a walk over the store sees through `view`, in its walking order: for
each slot, the id stored there and the view of its object.  Two stores with one
slot view fold alike under any step that reads only the view
(`fold_eq_foldl_slotView`). -/
def ObjectStore.slotView {δ : Type} (s : ObjectStore) (view : KernelObject → δ) :
    List (Option (SeLe4n.ObjId × δ)) :=
  s.table.slots.toList.map (Option.map fun e => (e.key, view e.value))

/-- An in-place update that keeps the view of the object it rewrites keeps the
slot view. -/
theorem ObjectStore.slotView_mapValueAt {δ : Type} (s : ObjectStore) (k : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) (view : KernelObject → δ)
    (h : ∀ v, s[k]? = some v → view (f v) = view v) :
    (s.mapValueAt k f).slotView view = s.slotView view := by
  cases hk : s[k]? with
  | none =>
    show ObjectStore.slotView ⟨s.table.mapValueAt k f⟩ view = _
    rw [RHTable.mapValueAt_of_get?_none hk]
  | some v =>
    obtain ⟨e, he, hev⟩ := RHTable.slot_of_get? hk
    unfold ObjectStore.slotView
    show (s.table.mapValueAt k f).slots.toList.map _ = _
    rw [RHTable.mapValueAt_slots]
    apply List.ext_getElem
    · simp
    · intro n h1 h2
      simp only [List.getElem_map, Array.getElem_toList, Array.getElem_modify]
      split
      · next hn =>
        subst hn
        have hlt : s.table.probe k < s.table.slots.size := by simpa using h2
        have : s.table.slots[s.table.probe k]'hlt = some e := by
          rw [Array.getElem?_eq_getElem hlt] at he
          exact Option.some.inj he
        rw [this]
        simp only [RHEntry.mapValue, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
        rw [hev]; exact h v hk
      · rfl

/-- A fold whose step reads only the view is the left fold of the slot view. -/
theorem ObjectStore.fold_eq_foldl_slotView {γ δ : Type} (s : ObjectStore)
    (view : KernelObject → δ) (g : γ → SeLe4n.ObjId → δ → γ) (init : γ) :
    s.fold init (fun acc k o => g acc k (view o)) =
      (s.slotView view).foldl (fun acc slot =>
        match slot with
        | some (k, d) => g acc k d
        | none => acc) init := by
  unfold ObjectStore.fold ObjectStore.slotView RHTable.fold
  rw [← Array.foldl_toList, List.foldl_map]
  congr 1
  funext acc slot
  cases slot <;> rfl

/-! ### In-place updates that change nothing -/

/-- An in-place update at an absent id changes nothing. -/
theorem ObjectStore.mapValueAt_of_getElem?_none {s : ObjectStore} {id : SeLe4n.ObjId}
    (h : s[id]? = none) (f : KernelObject → KernelObject) : s.mapValueAt id f = s :=
  congrArg ObjectStore.mk (RHTable.mapValueAt_of_get?_none h f)

/-- Two in-place updates agreeing on the present object are one update. -/
theorem ObjectStore.mapValueAt_congr {s : ObjectStore} {id : SeLe4n.ObjId} {v : KernelObject}
    (h : s[id]? = some v) {F G : KernelObject → KernelObject} (hv : F v = G v) :
    s.mapValueAt id F = s.mapValueAt id G :=
  congrArg ObjectStore.mk (RHTable.mapValueAt_congr h hv)

/-- The identity update changes nothing. -/
theorem ObjectStore.mapValueAt_id (s : ObjectStore) (k : SeLe4n.ObjId) : s.mapValueAt k id = s :=
  congrArg ObjectStore.mk (RHTable.mapValueAt_id s.table k)

/-- An update is the in-place update. -/
theorem ObjectStore.modify_eq_mapValueAt {s : ObjectStore} (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : s.modify id f = s.mapValueAt id f :=
  congrArg ObjectStore.mk (RHTable.modify_eq_mapValueAt id f)

/-- A fold that ors a test over the stored objects holds exactly when some
stored object passes it. -/
theorem ObjectStore.fold_or_false_iff (s : ObjectStore) (f : SeLe4n.ObjId → KernelObject → Bool)
    (hExt : s.invExt) :
    s.fold false (fun acc k v => acc || f k v) = true ↔ ∃ k v, s[k]? = some v ∧ f k v = true :=
  RHTable.fold_or_false_iff s.table f hExt

/-- A fold that ands a test over the stored objects, when it holds, holds of
each stored object. -/
theorem ObjectStore.fold_and_true_of_getElem? (s : ObjectStore)
    (f : SeLe4n.ObjId → KernelObject → Bool)
    (hFold : s.fold true (fun acc k v => acc && f k v) = true)
    {k : SeLe4n.ObjId} {v : KernelObject} (hGet : s[k]? = some v) : f k v = true :=
  RHTable.fold_and_true_of_get? s.table f hFold hGet

/-- A stored object is listed with its id. -/
theorem ObjectStore.toList_contains_of_getElem? (s : ObjectStore) (k : SeLe4n.ObjId)
    (v : KernelObject) (hExt : s.invExt) (h : s[k]? = some v) : (k, v) ∈ s.toList :=
  SeLe4n.Model.toList_contains_of_get s.table k v hExt h

/-- An id the store does not hold is listed with no object. -/
theorem ObjectStore.toList_absent_of_getElem?_none (s : ObjectStore) (k : SeLe4n.ObjId)
    (hExt : s.invExt) (h : s[k]? = none) (v : KernelObject) : (k, v) ∉ s.toList :=
  SeLe4n.Model.toList_absent_of_get_none s.table k hExt h v

/-- No two listed entries share an id. -/
theorem ObjectStore.toList_pairwise_keys_ne (s : ObjectStore) (hExt : s.invExt) :
    s.toList.Pairwise (fun a b => a.1 ≠ b.1) :=
  List.pairwise_map.mp (s.toList_keys_nodup hExt)

/-- A fold that ands a test holding of every stored object holds. -/
theorem ObjectStore.fold_and_true_of_forall_getElem? (s : ObjectStore)
    (f : SeLe4n.ObjId → KernelObject → Bool) (hExt : s.invExt)
    (h : ∀ k v, s[k]? = some v → f k v = true) :
    s.fold true (fun acc k v => acc && f k v) = true :=
  RHTable.fold_and_true_of_forall_get? s.table f hExt h

end SeLe4n.Model
