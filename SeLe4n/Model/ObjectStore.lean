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

/-!
# The object store's interface

`SystemState.objects` has the type `ObjectStore`, and its readers and writers
use this interface: a lookup `s[id]?`, a write `s.insert id obj`, the store's
well-formedness `s.invExt`, and what a lookup reads after a write
(`getElem?_insert_self`, `getElem?_insert_ne`) and that a write keeps the
store well-formed (`invExt_insert`).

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

/-- A lookup after a write: the written object at its id, the old one elsewhere. -/
theorem ObjectStore.getElem?_insert (s : ObjectStore) (id id' : SeLe4n.ObjId) (obj : KernelObject)
    (hExt : s.invExt) :
    (s.insert id obj)[id']? = if id' = id then some obj else s[id']? := by
  by_cases h : id' = id
  · subst h; simp [ObjectStore.getElem?_insert_self s id' obj hExt]
  · simp [h, ObjectStore.getElem?_insert_ne s obj h hExt]

/-- A write keeps the store well-formed. -/
theorem ObjectStore.invExt_insert (s : ObjectStore) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hExt : s.invExt) : (s.insert id obj).invExt :=
  RHTable.insert_preserves_invExt s id obj hExt

end SeLe4n.Model
