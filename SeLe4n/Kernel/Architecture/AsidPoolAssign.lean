-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.PageTeardownClears

/-!
# The ASID pool's assign

WS-SX SX53.2 part 3: seL4's `ARM_ASIDPool_Assign` (`decodeARMMMUInvocation`,
`arch/arm/64/kernel/vspace.c`).  An invocation of a pool capability, naming a
VSpace root capability as extra capability 0, gives the root the pool's first
free ASID.  seL4's checks, in its order: the root capability is a VSpace root's
and its root has no ASID (`seL4_InvalidCapability 1`); the pool's slot of the
pool table is taken (`seL4_FailedLookup`, the lookup fault `invalidRoot`); the
pool has a free entry, skipping ASID `0` (`seL4_DeleteFirst`, seLe4n's
`targetSlotOccupied`).  seL4 also refuses a pool capability whose pool is not
the table's (`seL4_InvalidCapability 0`); a pool is named by its slot here, so
the table's pool for the slot is the capability's and that check has nothing
to refuse.

The assign is the store of the root under the ASID: `storeObject` binds the
ASID to the root in the ASID table, as seL4's `performASIDPoolInvocation`
writes the pool's entry, and a root of `ASID.invalid` held no entry to unbind.
The root keeps its translations: a root no ASID names records no mapping epoch
and installs no table (`asidTableConsistent`), so its mappings are none a
capability made, and none of its tables leaves the address space unrecorded.
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- The root an assign names as extra capability 0: its argument capability
`0` (seL4's `decodeARMMMUInvocation` answers a root capability that is no
VSpace root's, or whose root already has an ASID, `invalidCapNumber = 1`). -/
def asidPoolAssignRootCapNumber : UInt64 := 1

/-- **Whether slot `slot` of the pool table is taken**: a slot past the table's
end is no pool's. -/
def asidPoolTaken (st : SystemState) (slot : Nat) : Bool :=
  if h : slot < asidPoolCount then st.asidPools.get ⟨slot, h⟩ else false

/-- **The `i`th entry of pool `slot`**: the ASID `slot * asidPoolSize + i`. -/
def asidPoolEntry (slot i : Nat) : SeLe4n.ASID :=
  SeLe4n.ASID.ofNat (slot * asidPoolSize + i)

/-- **Whether an ASID is free to assign**: not `ASID.invalid` (seL4 skips the
first entry of the pool at `0`) and bound to no root. -/
def asidFreeToAssign (st : SystemState) (a : SeLe4n.ASID) : Bool :=
  decide (a ≠ SeLe4n.ASID.invalid) && (st.asidTable[a]?).isNone

/-- **The first free entry of pool `slot`**, in index order as seL4's scan
takes it; `none` when every entry is bound or is `ASID.invalid`. -/
def asidPoolFreeAsid? (st : SystemState) (slot : Nat) : Option SeLe4n.ASID :=
  (List.range asidPoolSize).findSome? fun i =>
    if asidFreeToAssign st (asidPoolEntry slot i) then some (asidPoolEntry slot i) else none

/-- **What the first free entry is**: an ASID of the pool's own slot, not
`ASID.invalid`, bound to no root. -/
theorem asidPoolFreeAsid?_spec {st : SystemState} {slot : Nat} {a : SeLe4n.ASID}
    (h : asidPoolFreeAsid? st slot = some a) :
    a ≠ SeLe4n.ASID.invalid ∧ st.asidTable[a]? = none ∧ a.poolSlot = slot := by
  obtain ⟨i, hi, hf⟩ := List.exists_of_findSome?_eq_some h
  have hLt : i < asidPoolSize := List.mem_range.mp hi
  by_cases hF : asidFreeToAssign st (asidPoolEntry slot i) = true
  · rw [if_pos hF] at hf
    cases hf
    unfold asidFreeToAssign at hF
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hF
    refine ⟨hF.1, hF.2, ?_⟩
    unfold SeLe4n.ASID.poolSlot asidPoolEntry SeLe4n.ASID.ofNat
    have hPos : 0 < asidPoolSize := by decide
    simp only
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt hLt, Nat.zero_add]
  · rw [if_neg hF] at hf
    cases hf

/-- **seL4's checks of an assign, in its order**, answering the root and the
ASID it is given: the root capability names a VSpace root with no ASID
(`invalidCapability 1` otherwise), the pool's slot is taken (`failedLookup`,
`invalidRoot`, otherwise), and the pool has a free entry (`targetSlotOccupied`,
seL4's `DeleteFirst`, otherwise).  It reads the state and writes nothing. -/
@[inline] def asidPoolAssignChecks (slot : Nat) (rootId : SeLe4n.ObjId) (st : SystemState) :
    Except KernelError (VSpaceRoot × SeLe4n.ASID) :=
  match st.getVSpaceRoot? rootId with
  | some root =>
    if root.asid ≠ SeLe4n.ASID.invalid then .error (.invalidCapability asidPoolAssignRootCapNumber)
    else if !asidPoolTaken st slot then .error (.failedLookup false .invalidRoot)
    else match asidPoolFreeAsid? st slot with
      | none => .error .targetSlotOccupied
      | some a => .ok (root, a)
  | none => .error (.invalidCapability asidPoolAssignRootCapNumber)

/-- **What the checks answer**: the root is the object at the id, it has no
ASID, the pool's slot is taken, and the ASID is the pool's first free entry. -/
theorem asidPoolAssignChecks_ok {slot : Nat} {rootId : SeLe4n.ObjId} {st : SystemState}
    {root : VSpaceRoot} {a : SeLe4n.ASID}
    (h : asidPoolAssignChecks slot rootId st = .ok (root, a)) :
    st.objects[rootId]? = some (.vspaceRoot root) ∧ root.asid = SeLe4n.ASID.invalid ∧
      asidPoolTaken st slot = true ∧ asidPoolFreeAsid? st slot = some a := by
  unfold asidPoolAssignChecks at h
  split at h
  · rename_i r hR
    by_cases hV : r.asid ≠ SeLe4n.ASID.invalid
    · rw [if_pos hV] at h; cases h
    · rw [if_neg hV] at h
      cases hT : asidPoolTaken st slot
      · simp only [hT, Bool.not_false, ↓reduceIte] at h; cases h
      · simp only [hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hF : asidPoolFreeAsid? st slot with
        | none => rw [hF] at h; cases h
        | some a' =>
          rw [hF] at h
          cases h
          exact ⟨(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR, Classical.not_not.mp hV, rfl, rfl⟩
  · cases h

/-- **`ARM_ASIDPool_Assign`**: seL4's checks (`asidPoolAssignChecks`), then the
root stored under the pool's first free ASID, which binds it there. -/
def asidPoolAssign (slot : Nat) (rootId : SeLe4n.ObjId) : Kernel Unit := fun st =>
  match asidPoolAssignChecks slot rootId st with
  | .error e => .error e
  | .ok (root, a) => storeObject rootId (.vspaceRoot { root with asid := a }) st

/-- **What a successful assign consists of**: the checks' root and ASID, and
the root's store under the ASID. -/
theorem asidPoolAssign_ok {slot : Nat} {rootId : SeLe4n.ObjId} {st st' : SystemState}
    (h : asidPoolAssign slot rootId st = .ok ((), st')) :
    ∃ (root : VSpaceRoot) (a : SeLe4n.ASID),
      asidPoolAssignChecks slot rootId st = .ok (root, a) ∧
      storeObject rootId (.vspaceRoot { root with asid := a }) st = .ok ((), st') := by
  unfold asidPoolAssign at h
  cases hC : asidPoolAssignChecks slot rootId st with
  | error e => rw [hC] at h; cases h
  | ok p =>
    obtain ⟨root, a⟩ := p
    rw [hC] at h
    exact ⟨root, a, rfl, h⟩

/-- **The assign's ASID table**: the table with the ASID bound to the root. -/
theorem asidPoolAssign_store_asidTable {st st' : SystemState} {rootId : SeLe4n.ObjId}
    {root : VSpaceRoot} {a : SeLe4n.ASID}
    (hObj : st.objects[rootId]? = some (.vspaceRoot root))
    (hInv : root.asid = SeLe4n.ASID.invalid) (hValid : a ≠ SeLe4n.ASID.invalid)
    (hS : storeObject rootId (.vspaceRoot { root with asid := a }) st = .ok ((), st')) :
    st'.asidTable = st.asidTable.insert a rootId := by
  unfold storeObject at hS; cases hS
  have hk : storeKeepsAsid st rootId (.vspaceRoot { root with asid := a }) = false := by
    simp only [storeKeepsAsid, hObj, hInv, Bool.and_eq_false_iff]
    left
    simp only [beq_eq_false_iff_ne]
    exact fun h => hValid h.symm
  simp only [hk, hObj, hInv, Bool.false_eq_true, ↓reduceIte, asidTableUnbind_invalid]
  exact asidTableBind_of_ne rootId hValid
