-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.RadixTree.Invariant
import SeLe4n.Model.Object.Structures

/-!
# Q4-D: the frozen CNode is its slot array

A CNode holds its slots in a fixed array of `2 ^ radixWidth` entries indexed by
slot (`CNode.cells`, seL4's `cte_t` array), and a `CNodeRadix` is the same
array: so the freeze of a CNode takes its slot array as it stands
(`freezeCNodeSlots`), and a slot below `2 ^ radixWidth` reads the same
capability from both (`lookup_freeze_cnode_slots_some`,
`lookup_freeze_cnode_slots_none`, in `SeLe4n.Model.FreezeProofs`).
-/

namespace SeLe4n.Kernel.RadixTree

open SeLe4n.Model

/-- WS-ZA ZA5.3: a CNode's slot array, read as the frozen radix tree: both are
`2 ^ radixWidth` entries indexed by slot. -/
def CNodeRadix.ofCNodeCells (cn : CNode) : CNodeRadix :=
  { radixWidth := cn.radixWidth, slots := cn.cells, hSlotSize := cn.cells_size }

-- ============================================================================
-- Q4-D10: freezeCNodeSlots — integration point for Q5
-- ============================================================================

/-- Convert a CNode's slot store to a flat radix array: the integration point
for Q5's freeze operation.  The CNode's slot array already is one, indexed by
slot, so the freeze takes it as it stands. -/
def freezeCNodeSlots (cn : CNode) : CNodeRadix :=
  CNodeRadix.ofCNodeCells cn

/-- `freezeCNodeSlots` preserves radix width from the source CNode. -/
theorem freezeCNodeSlots_radixWidth (cn : CNode) :
    (freezeCNodeSlots cn).radixWidth = cn.radixWidth := rfl

/-- `freezeCNodeSlots` produces a well-formed radix tree. -/
theorem freezeCNodeSlots_wf (cn : CNode) :
    (freezeCNodeSlots cn).WF :=
  (freezeCNodeSlots cn).wf_of_mk

/-- The freeze of an empty CNode holds no capability. -/
theorem freezeCNodeSlots_empty_lookup (rw : Nat) (slot : SeLe4n.Slot) :
    (freezeCNodeSlots (CNode.mk' rw)).lookup slot = none := by
  simp [freezeCNodeSlots, CNodeRadix.ofCNodeCells, CNodeRadix.lookup, CNode.mk',
    CNode.ofSlots, slotArrayOf, SeLe4n.UniqueSlotMap.get?_empty]

end SeLe4n.Kernel.RadixTree
