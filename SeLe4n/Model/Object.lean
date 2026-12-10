-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.Object.Types
import SeLe4n.Model.Object.Structures
import SeLe4n.Model.Object.DerivationLinks
import SeLe4n.Model.Object.DerivationOrder
import SeLe4n.Model.ObjectSlots

/-! # Kernel Objects — Re-export Hub

Decomposed into:
- **Types**: Core data type definitions (Capability, IpcMessage,
  TCB, IntrusiveQueue, Endpoint, Notification, CNode basics, UntypedObject).
- **Structures**: Complex kernel object structures (PagePermissions, VSpaceRoot
  with lookup/map/unmap and overlap invariants, CNode with resolve/insert/remove
  and slot-uniqueness/count-bound proofs, KernelObject sum type).
- **DerivationLinks**: the derivation links each slot holds and the proofs that
  they encode the derivation tree.
- **DerivationOrder**: the derivation tree's preorder (seL4's mapping-database
  list) and how each tree operation moves it.
- **ObjectSlots** (`SeLe4n.Model.ObjectSlots`): the slot readers and writers
  over every object that holds capability slots, a CNode or a thread.
-/
