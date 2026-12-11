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

The store is still the Robin Hood table (WS-SX SX53.3 part 3.7.4.7).  The
proofs move onto this interface one directory at a time, and then an array
indexed by object id replaces the table underneath it; a reader or writer that
goes through the interface does not change when it does.

Until then `ObjectStore` is reducible and names no operation of its own, so
`s[id]?`, `s.insert` and `s.invExt` are the table's, and a proof not yet moved
still applies the table's lemmas.  (A reducible `ObjectStore.insert` of its
own would put a constant the table's rewrite lemmas do not match in front of
every write, breaking those proofs before they move.)
-/

namespace SeLe4n.Model

open SeLe4n.Kernel.RobinHood

/-- The kernel's object store: the objects by id. -/
abbrev ObjectStore := RHTable SeLe4n.ObjId KernelObject

/-- A lookup after a write to the same id reads the written object. -/
theorem ObjectStore.getElem?_insert_self (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hExt : s.invExt) : (s.insert id obj)[id]? = some obj :=
  RHTable.get_after_insert_eq s id obj hExt

/-- A lookup after a write to a different id reads what it read before. -/
theorem ObjectStore.getElem?_insert_ne (s : ObjectStore) {id id' : SeLe4n.ObjId} (obj : KernelObject)
    (hNe : id' ≠ id) (hExt : s.invExt) : (s.insert id obj)[id']? = s[id']? :=
  RHTable.get_after_insert_ne s id id' obj (fun h => hNe (eq_of_beq h).symm) hExt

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
  RHTable.insert_preserves_invExt s id obj hExt

/-- A write keeps the store well-formed with room to spare (`invExtK`: the
table's form of well-formedness that also carries its load bound). -/
theorem ObjectStore.invExtK_insert (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hK : s.invExtK) : (s.insert id obj).invExtK :=
  RHTable.insert_preserves_invExtK s id obj hK

/-- An update of a present object in place is the write of its new value. -/
theorem ObjectStore.modify_of_getElem? {s : ObjectStore} {id : SeLe4n.ObjId} {obj : KernelObject}
    (h : s[id]? = some obj) (f : KernelObject → KernelObject) :
    s.modify id f = s.insert id (f obj) :=
  RHTable.modify_of_get? h f

/-- An update of an absent id changes nothing. -/
theorem ObjectStore.modify_of_getElem?_none {s : ObjectStore} {id : SeLe4n.ObjId}
    (h : s[id]? = none) (f : KernelObject → KernelObject) : s.modify id f = s := by
  unfold RHTable.modify; rw [← RHTable_getElem?_eq_get?, h]

/-- Writing an id the object it already holds changes nothing. -/
theorem ObjectStore.insert_eq_self_of_getElem? {s : ObjectStore} {id : SeLe4n.ObjId}
    {obj : KernelObject} (h : s[id]? = some obj) : s.insert id obj = s := by
  rw [RHTable.insert_of_findsKey _ _ (RHTable.findsKey_of_get? h),
    RHTable.insertNoResize_eq_self_of_get? _ _ _ h]

/-- A lookup after an in-place update maps the updated id's object and reads
every other id unchanged. -/
theorem ObjectStore.getElem?_mapValueAt (s : ObjectStore) (id id' : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) :
    (s.mapValueAt id f)[id']? = if id == id' then s[id']?.map f else s[id']? :=
  RHTable.get?_mapValueAt s id id' f

/-- A lookup after a removal of the same id reads nothing. -/
theorem ObjectStore.getElem?_erase_self (s : ObjectStore) (id : SeLe4n.ObjId)
    (hExt : s.invExt) : (s.erase id)[id]? = none :=
  RHTable.get_after_erase_eq s id hExt

/-- An in-place update keeps the store well-formed. -/
theorem ObjectStore.invExt_mapValueAt (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) (hExt : s.invExt) : (s.mapValueAt id f).invExt :=
  RHTable.mapValueAt_invExt s id f hExt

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
  RHTable.insert_eq_mapValueAt_of_findsKey obj h

/-- An in-place update keeps every id found or not found as before. -/
theorem ObjectStore.findsKey_mapValueAt (s : ObjectStore) (id id' : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : (s.mapValueAt id f).findsKey id' = s.findsKey id' :=
  RHTable.findsKey_mapValueAt s id id' f

/-- Two in-place updates at different ids commute. -/
theorem ObjectStore.mapValueAt_comm (s : ObjectStore) {id id' : SeLe4n.ObjId}
    (f g : KernelObject → KernelObject) (hNe : id ≠ id') :
    (s.mapValueAt id' g).mapValueAt id f = (s.mapValueAt id f).mapValueAt id' g :=
  RHTable.mapValueAt_comm s f g hNe

/-- Two in-place updates at one id are the update by their composition. -/
theorem ObjectStore.mapValueAt_mapValueAt (s : ObjectStore) (id : SeLe4n.ObjId)
    (f g : KernelObject → KernelObject) :
    (s.mapValueAt id g).mapValueAt id f = s.mapValueAt id (f ∘ g) :=
  RHTable.mapValueAt_mapValueAt s id f g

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
  RHTable.capacity_le_insert s id obj

/-- A lower bound on the capacity survives a write. -/
theorem ObjectStore.le_capacity_insert {n : Nat} (s : ObjectStore) (id : SeLe4n.ObjId)
    (obj : KernelObject) (h : n ≤ s.capacity) : n ≤ (s.insert id obj).capacity :=
  RHTable.le_capacity_insert s id obj h

/-- A lower bound on the capacity survives an update. -/
theorem ObjectStore.le_capacity_modify {n : Nat} (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) (h : n ≤ s.capacity) : n ≤ (s.modify id f).capacity :=
  RHTable.le_capacity_modify s id f h

/-- An in-place update keeps the store's capacity. -/
theorem ObjectStore.mapValueAt_capacity (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : (s.mapValueAt id f).capacity = s.capacity := rfl

/-- An in-place update keeps the store's count. -/
theorem ObjectStore.mapValueAt_size (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : (s.mapValueAt id f).size = s.size := rfl

/-- A lookup after a removal of another id reads what it read before (while
the store has a free slot). -/
theorem ObjectStore.getElem?_erase_ne (s : ObjectStore) (id id' : SeLe4n.ObjId)
    (hNe : ¬(id == id') = true) (hExt : s.invExt) (hSize : s.size < s.capacity) :
    (s.erase id)[id']? = s[id']? :=
  RHTable.get_after_erase_ne s id id' hNe hExt hSize

/-- A removal keeps the store well-formed (while it has a free slot). -/
theorem ObjectStore.invExt_erase (s : ObjectStore) (id : SeLe4n.ObjId) (hExt : s.invExt)
    (hSize : s.size < s.capacity) : (s.erase id).invExt :=
  RHTable.erase_preserves_invExt s id hExt hSize

/-- A removal keeps a free slot free. -/
theorem ObjectStore.erase_size_lt_capacity (s : ObjectStore) (id : SeLe4n.ObjId)
    (hSize : s.size < s.capacity) : (s.erase id).size < (s.erase id).capacity :=
  RHTable.erase_size_lt_capacity s id hSize

/-! ### Folds over the stored objects -/

/-- A property every step keeps holds after a fold over the store. -/
theorem ObjectStore.fold_preserves {γ : Type} (s : ObjectStore) (init : γ)
    (f : γ → SeLe4n.ObjId → KernelObject → γ) (P : γ → Prop) (hInit : P init)
    (hStep : ∀ acc k v, P acc → P (f acc k v)) : P (s.fold init f) :=
  RHTable.fold_preserves s init f P hInit hStep

/-- A property every step at a stored object keeps holds after a fold over
the store. -/
theorem ObjectStore.fold_preserves_of_lookup {γ : Type} (s : ObjectStore) (init : γ)
    (f : γ → SeLe4n.ObjId → KernelObject → γ) (P : γ → Prop) (hExt : s.invExt)
    (hInit : P init) (hStep : ∀ acc k v, s[k]? = some v → P acc → P (f acc k v)) :
    P (s.fold init f) :=
  RHTable.fold_preserves_of_lookup s init f P hExt hInit hStep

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
  RHTable.fold_pointwise s init f Pre Q hExt hPreInit hPreStable hEstablish hStable k v hk

end SeLe4n.Model
