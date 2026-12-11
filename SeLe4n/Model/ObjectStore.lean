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

/-- A lookup after an in-place update maps the updated id's object and reads
every other id unchanged. -/
theorem ObjectStore.getElem?_mapValueAt (s : ObjectStore) (id id' : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) :
    (s.mapValueAt id f)[id']? = if id = id' then s[id']?.map f else s[id']? := by
  have h := RHTable.get?_mapValueAt s id id' f
  by_cases hEq : id = id'
  · subst hEq; simpa using h
  · have : (id == id') = false := by simpa using hEq
    simpa [hEq, this] using h

/-- A lookup after a removal of the same id reads nothing. -/
theorem ObjectStore.getElem?_erase_self (s : ObjectStore) (id : SeLe4n.ObjId)
    (hExt : s.invExt) : (s.erase id)[id]? = none :=
  RHTable.get_after_erase_eq s id hExt

/-- An in-place update keeps the store well-formed. -/
theorem ObjectStore.invExt_mapValueAt (s : ObjectStore) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) (hExt : s.invExt) : (s.mapValueAt id f).invExt :=
  RHTable.mapValueAt_invExt s id f hExt

end SeLe4n.Model
