-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.AsidPoolAssign
import SeLe4n.Kernel.Capability.Operations

/-!
# The ASID control's MakePool

WS-SX SX53.2 part 6: seL4's `ARM_ASIDControl_MakePool`
(`decodeARMMMUInvocation` and `performASIDControlInvocation`,
`arch/arm/64/kernel/vspace.c`).  An invocation of the ASID-control capability,
naming an untyped capability as extra capability 0 and a CNode root as extra
capability 1, makes an ASID pool from the untyped's memory, issues a capability
to it into the slot the root names by an index and a depth, and puts it in a
free slot of the pool table.  seL4's checks, in its order:

1. the pool table has a free slot (`seL4_DeleteFirst`, seLe4n's
   `targetSlotOccupied`, otherwise);
2. the untyped capability names a non-device untyped of exactly
   `2 ^ asidPoolBits` bytes (`seL4_InvalidCapability 1` otherwise);
3. the untyped capability's slot has no derivation child (seL4's
   `ensureNoChildren`, `seL4_RevokeFirst`, seLe4n's `revocationRequired`);
4. the root, index and depth name a slot (seL4's `lookupTargetSlot`, its own
   refusals);
5. that slot is empty (seL4's `ensureEmptySlot`, `seL4_DeleteFirst`).

Then seLe4n's label rule (D88): the pool takes the first free slot of the slots
the untyped's label owns (`ObjIdPool.asidSlotBase`, `asidSlotCount`, of the id
range the untyped lies in), and a label whose slots are all taken is refused
`seL4_DeleteFirst` while other labels' slots are free.  seL4's ABI names no
slot, so no input seL4 accepts is answered differently except where the
untyped's label has no free slot.

The writes are seL4's: the untyped capability's free index set to its region's
size (no carve may follow from it, `MAX_FREE_INDEX`), the pool capability
inserted as a derivation child of the untyped capability's slot (`cteInsert`),
and the pool's binding array put in its slot of the table
(`armKSASIDTable[i] = pool`).  The pool is no object: its array lives in the
table (`AsidPoolTable`), built fresh with every entry empty
(`AsidPoolTable.freshPool`), which is seL4's `memzero` of the frame its array
occupies, so the untyped records no child.
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- The untyped a MakePool names as extra capability 0: its argument
capability `0` (seL4's `decodeARMMMUInvocation` answers an untyped capability
that is no 4 KiB non-device untyped's `invalidCapNumber = 1`). -/
def asidControlUntypedCapNumber : UInt64 := 1

/-- **Whether slot `k` of the pool table is free for a pool**: in the table and
holding no pool. -/
@[inline] def asidPoolSlotFree (st : SystemState) (k : Nat) : Bool :=
  decide (k < asidPoolCount) && !asidPoolTaken st k

/-- **The first free slot among `i`, `i + 1`, …**, `n` of them, as a word:
`asidPoolCount` when none is free.  A loop on two counters, so a scan builds
nothing. -/
def asidFreeSlotLoop (st : SystemState) : Nat → Nat → Nat
  | _, 0 => asidPoolCount
  | i, n + 1 => if asidPoolSlotFree st i then i else asidFreeSlotLoop st (i + 1) n

/-- **What the scan answers**: a free slot from `i` on, before `i + n`, or
`asidPoolCount`. -/
theorem asidFreeSlotLoop_spec (st : SystemState) :
    ∀ (n i : Nat), asidFreeSlotLoop st i n = asidPoolCount ∨
      (asidPoolSlotFree st (asidFreeSlotLoop st i n) = true ∧ i ≤ asidFreeSlotLoop st i n ∧
        asidFreeSlotLoop st i n < i + n)
  | 0, _ => .inl rfl
  | n + 1, i => by
    unfold asidFreeSlotLoop
    split
    · next h => exact .inr ⟨h, Nat.le_refl _, by omega⟩
    · rcases asidFreeSlotLoop_spec st n (i + 1) with h | ⟨hF, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨hF, by omega, by omega⟩

/-- A free slot is a slot of the table. -/
theorem asidPoolSlotFree_lt {st : SystemState} {k : Nat} (h : asidPoolSlotFree st k = true) :
    k < asidPoolCount := by
  unfold asidPoolSlotFree at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- **A slot the scan answers below `asidPoolCount` is free and in its range.** -/
theorem asidFreeSlotLoop_lt {st : SystemState} {n i : Nat}
    (h : asidFreeSlotLoop st i n < asidPoolCount) :
    asidPoolSlotFree st (asidFreeSlotLoop st i n) = true ∧ i ≤ asidFreeSlotLoop st i n ∧
      asidFreeSlotLoop st i n < i + n := by
  rcases asidFreeSlotLoop_spec st n i with e | h'
  · rw [e] at h; exact absurd h (Nat.lt_irrefl _)
  · exact h'

/-- **Whether the pool table has a free slot**, seL4's scan of `armKSASIDTable`
(`for i < nASIDPools && armKSASIDTable[i]`). -/
@[inline] def asidTableHasFreeSlot (st : SystemState) : Bool :=
  decide (asidFreeSlotLoop st 0 asidPoolCount < asidPoolCount)

/-- **WS-SX SX53.2 part 6 (D88): the first free slot of the untyped's label**:
the first free slot of the ASID slots the pool whose id range holds the
untyped `untypedId` owns (`ObjIdPool.asidSlotBase`, `asidSlotCount`), or
`asidPoolCount` when no range holds the untyped or none of its label's slots is
free. -/
def asidLabelFreeSlot (st : SystemState) (untypedId : SeLe4n.ObjId) : Nat :=
  match poolIndexOf? st.idPools untypedId with
  | some k =>
    match st.idPools[k]? with
    | some p => asidFreeSlotLoop st p.asidSlotBase p.asidSlotCount
    | none => asidPoolCount
  | none => asidPoolCount

/-- **`asidLabelFreeSlot` as compiled**: the word walk's pool read in place, so
neither an index `Option` nor a pool `Option` is built. -/
@[inline] def asidLabelFreeSlotCode (st : SystemState) (untypedId : SeLe4n.ObjId) : Nat :=
  let k := poolIndexWord st.idPools untypedId st.idPools.size 0
  if hk : k < st.idPools.size then
    asidFreeSlotLoop st st.idPools[k].asidSlotBase st.idPools[k].asidSlotCount
  else asidPoolCount

@[csimp] theorem asidLabelFreeSlot_eq_code : @asidLabelFreeSlot = @asidLabelFreeSlotCode := by
  funext st u
  unfold asidLabelFreeSlot asidLabelFreeSlotCode
  rw [poolIndexOf?_eq_word]
  by_cases hk : poolIndexWord st.idPools u st.idPools.size 0 < st.idPools.size
  · simp only [if_pos hk, dif_pos hk, Array.getElem?_eq_getElem hk]
  · simp only [if_neg hk, dif_neg hk]

/-- **What the label's slot is**: a free slot of the table, among the ASID
slots of a pool whose id range holds the untyped. -/
theorem asidLabelFreeSlot_spec {st : SystemState} {untypedId : SeLe4n.ObjId}
    (h : asidLabelFreeSlot st untypedId < asidPoolCount) :
    ∃ (k : Nat) (p : ObjIdPool), st.idPools[k]? = some p ∧ p.holds untypedId = true ∧
      p.asidSlotBase ≤ asidLabelFreeSlot st untypedId ∧
      asidLabelFreeSlot st untypedId < p.asidSlotBase + p.asidSlotCount ∧
      asidPoolSlotFree st (asidLabelFreeSlot st untypedId) = true := by
  unfold asidLabelFreeSlot at h ⊢
  split at h
  · next k hk =>
    split at h
    · next p hp =>
      have hHold : p.holds untypedId = true := by
        unfold poolIndexOf? at hk
        rw [Array.findIdx?_eq_some_iff_getElem] at hk
        obtain ⟨hlt, hh, -⟩ := hk
        rw [Array.getElem?_eq_getElem hlt] at hp
        cases hp; exact hh
      obtain ⟨hF, h1, h2⟩ := asidFreeSlotLoop_lt h
      exact ⟨k, p, hp, hHold, h1, h2, hF⟩
    · exact absurd h (Nat.lt_irrefl _)
  · exact absurd h (Nat.lt_irrefl _)

/-- **Whether the capability names an untyped MakePool can take**: a
non-device untyped of exactly `asidPoolBytes` (seL4's `cap_untyped_cap`,
`capBlockSize == seL4_ASIDPoolBits`, not `capIsDevice`). -/
@[inline] def asidPoolUntypedAdmitted (st : SystemState) (cap : Capability) : Bool :=
  match cap.target with
  | .object u =>
    match st.getUntyped? u with
    | some ut => ut.regionSize == asidPoolBytes && !ut.isDevice
    | none => false
  | _ => false

/-- **The slot the root, index and depth name**, seL4's `lookupTargetSlot` on
the capability in extra capability 1's slot: an empty root slot is
`seL4_FailedLookup` with `invalidRoot`, as `lookupSlotForCNodeOp` answers any
capability that is no CNode's. -/
@[inline] def asidControlDstSlot (rootCap? : Option Capability) (index : SeLe4n.CPtr)
    (depth : Nat) (st : SystemState) : Except KernelError CSpaceAddr :=
  match rootCap? with
  | none => .error (.failedLookup false .invalidRoot)
  | some rootCap => lookupSlotForCNodeOp false rootCap index depth st

/-- **seL4's checks of a MakePool, in its order, then the label rule** (D88),
answering the destination slot and the pool-table slot: the table has a free
slot (`targetSlotOccupied`, seL4's `DeleteFirst`, otherwise), the untyped
capability in `parent` names a 4 KiB non-device untyped (`invalidCapability 1`
otherwise), its slot has no derivation child (`revocationRequired`, seL4's
`RevokeFirst`, otherwise), the root names a slot (`asidControlDstSlot`, its
refusals), the slot is empty (`cspaceDstRefusal`, `targetSlotOccupied`), and the
untyped's label has a free slot (`asidLabelFreeSlot`, `targetSlotOccupied`
otherwise).  It reads the state and writes nothing. -/
def asidControlMakePoolChecks (parent : CSpaceAddr) (rootCap? : Option Capability)
    (index : SeLe4n.CPtr) (depth : Nat) (st : SystemState) :
    Except KernelError (CSpaceAddr × Nat) :=
  if !asidTableHasFreeSlot st then .error .targetSlotOccupied else
  match SystemState.lookupSlotCap st parent with
  | none => .error (.invalidCapability asidControlUntypedCapNumber)
  | some cap =>
    if !asidPoolUntypedAdmitted st cap then .error (.invalidCapability asidControlUntypedCapNumber)
    else if hasCdtChildren st parent then .error .revocationRequired
    else
      match asidControlDstSlot rootCap? index depth st with
      | .error e => .error e
      | .ok dst =>
        match cspaceDstRefusal dst st with
        | .error e => .error e
        | .ok () =>
          match cap.target with
          | .object u =>
            if asidLabelFreeSlot st u < asidPoolCount then .ok (dst, asidLabelFreeSlot st u)
            else .error .targetSlotOccupied
          | _ => .error (.invalidCapability asidControlUntypedCapNumber)

/-- **The pool table with a pool made in slot `k`**, out of line, so the state
is handed over and the table written in place (`AsidPoolTable.makePool`,
seL4's `armKSASIDTable[i] = pool`). -/
@[noinline] def withAsidPoolMade (st : SystemState) (k : Nat) : SystemState :=
  { st with asidPools := st.asidPools.makePool k }

/-- **A MakePool's writes**, seL4's `performASIDControlInvocation`: the pool
capability inserted into `dst` as a derivation child of `parent`
(`cspaceInstallPerform`, `cteInsert`), the untyped capability's free index set
to its region's size (`setCapFreeIndex`, seL4's `MAX_FREE_INDEX`), and the pool
put in slot `k` of the table (`withAsidPoolMade`).  seL4 writes the free index
before the insert; the two writes name different slots (`dst` is empty and
`parent` holds the untyped capability), so their order is not observable, and
this order is the mint's (`cspaceMintPerform`), whose frame lemmas it reuses. -/
def asidControlMakePoolPerform (parent dst : CSpaceAddr) (k : Nat) (st : SystemState) :
    SystemState :=
  withAsidPoolMade
    (setCapFreeIndex (cspaceInstallPerform parent dst (Capability.asidPoolOf k) .retype st)
      parent asidPoolBytes) k

/-- **`ARM_ASIDControl_MakePool`**: seL4's checks and the label rule
(`asidControlMakePoolChecks`), then the writes (`asidControlMakePoolPerform`). -/
def asidControlMakePool (parent : CSpaceAddr) (rootCap? : Option Capability)
    (index : SeLe4n.CPtr) (depth : Nat) : Kernel Unit := fun st =>
  match asidControlMakePoolChecks parent rootCap? index depth st with
  | .error e => .error e
  | .ok (dst, k) => .ok ((), asidControlMakePoolPerform parent dst k st)

/-- **What a successful MakePool consists of**: the checks' slots, and the
writes. -/
theorem asidControlMakePool_ok {parent : CSpaceAddr} {rootCap? : Option Capability}
    {index : SeLe4n.CPtr} {depth : Nat} {st st' : SystemState}
    (h : asidControlMakePool parent rootCap? index depth st = .ok ((), st')) :
    ∃ dst k, asidControlMakePoolChecks parent rootCap? index depth st = .ok (dst, k) ∧
      st' = asidControlMakePoolPerform parent dst k st := by
  unfold asidControlMakePool at h
  cases hC : asidControlMakePoolChecks parent rootCap? index depth st with
  | error e => rw [hC] at h; cases h
  | ok p =>
    obtain ⟨dst, k⟩ := p
    rw [hC] at h
    cases h
    exact ⟨dst, k, rfl, rfl⟩

/-- **What the checks answer**: the untyped capability in `parent` names a
4 KiB non-device untyped `u` whose slot has no derivation child; `dst` is the
slot the root names, an admitted destination; and `k` is a free slot of the
table among the ASID slots of a pool whose id range holds `u`. -/
theorem asidControlMakePoolChecks_ok {parent : CSpaceAddr} {rootCap? : Option Capability}
    {index : SeLe4n.CPtr} {depth : Nat} {st : SystemState} {dst : CSpaceAddr} {k : Nat}
    (h : asidControlMakePoolChecks parent rootCap? index depth st = .ok (dst, k)) :
    ∃ (cap : Capability) (u : SeLe4n.ObjId) (ut : UntypedObject),
      SystemState.lookupSlotCap st parent = some cap ∧ cap.target = .object u ∧
      st.getUntyped? u = some ut ∧ ut.regionSize = asidPoolBytes ∧ ut.isDevice = false ∧
      hasCdtChildren st parent = false ∧
      asidControlDstSlot rootCap? index depth st = .ok dst ∧
      cspaceDstAdmitted dst st = true ∧
      k = asidLabelFreeSlot st u ∧ k < asidPoolCount := by
  unfold asidControlMakePoolChecks at h
  by_cases hF : asidTableHasFreeSlot st = true
  · simp only [hF, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hL : SystemState.lookupSlotCap st parent with
    | none => rw [hL] at h; cases h
    | some cap =>
      rw [hL] at h
      simp only at h
      by_cases hU : asidPoolUntypedAdmitted st cap = true
      · simp only [hU, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hC : hasCdtChildren st parent = true
        · simp only [hC, ↓reduceIte] at h; cases h
        · simp only [hC, Bool.false_eq_true, ↓reduceIte] at h
          cases hD : asidControlDstSlot rootCap? index depth st with
          | error e => rw [hD] at h; cases h
          | ok d =>
            rw [hD] at h
            simp only at h
            cases hR : cspaceDstRefusal d st with
            | error e => rw [hR] at h; cases h
            | ok _ =>
              rw [hR] at h
              simp only at h
              unfold asidPoolUntypedAdmitted at hU
              cases hT : cap.target with
              | object u =>
                rw [hT] at h hU
                simp only at hU
                cases hG : st.getUntyped? u with
                | none => rw [hG] at hU; cases hU
                | some ut =>
                  rw [hG] at hU
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
                    Bool.not_true] at hU
                  by_cases hK : asidLabelFreeSlot st u < asidPoolCount
                  · simp only [hK, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    exact ⟨cap, u, ut, rfl, hT, hG, hU.1, hU.2, by simpa using hC, rfl,
                      (cspaceDstRefusal_eq_ok_iff _ _).1 hR, rfl, hK⟩
                  · simp only [hK, ↓reduceIte] at h; cases h
              | _ => all_goals (rw [hT] at h; cases h)
      · simp only [hU, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hF, Bool.not_false, ↓reduceIte] at h; cases h

/-- `withAsidPoolMade` writes the pool table alone. -/
@[simp] theorem withAsidPoolMade_objects (st : SystemState) (k : Nat) :
    (withAsidPoolMade st k).objects = st.objects := rfl

@[simp] theorem withAsidPoolMade_scheduler (st : SystemState) (k : Nat) :
    (withAsidPoolMade st k).scheduler = st.scheduler := rfl

@[simp] theorem withAsidPoolMade_machine (st : SystemState) (k : Nat) :
    (withAsidPoolMade st k).machine = st.machine := rfl

@[simp] theorem withAsidPoolMade_asidPools (st : SystemState) (k : Nat) :
    (withAsidPoolMade st k).asidPools = st.asidPools.makePool k := rfl

/-- **A successful MakePool, step by step**: the checks' facts, the pool
capability's insert into the admitted destination (`cspaceInsertSlot`), its
derivation edge, the untyped capability's free-index write, and the table
write. -/
theorem asidControlMakePool_ok_decompose {parent : CSpaceAddr}
    {rootCap? : Option Capability} {index : SeLe4n.CPtr} {depth : Nat} {st st' : SystemState}
    (h : asidControlMakePool parent rootCap? index depth st = .ok ((), st')) :
    ∃ (cap : Capability) (u : SeLe4n.ObjId) (ut : UntypedObject) (dst : CSpaceAddr) (k : Nat)
      (st2 : SystemState),
      SystemState.lookupSlotCap st parent = some cap ∧ cap.target = .object u ∧
      st.getUntyped? u = some ut ∧ ut.regionSize = asidPoolBytes ∧ ut.isDevice = false ∧
      hasCdtChildren st parent = false ∧
      asidControlDstSlot rootCap? index depth st = .ok dst ∧
      cspaceDstAdmitted dst st = true ∧
      k = asidLabelFreeSlot st u ∧ k < asidPoolCount ∧ st.asidPools.taken k = false ∧
      cspaceInsertSlot dst (Capability.asidPoolOf k) st = .ok ((), st2) ∧
      st' = withAsidPoolMade
        (setCapFreeIndex (st2.cdtAddChild parent dst .retype) parent asidPoolBytes) k := by
  obtain ⟨dst, k, hC, rfl⟩ := asidControlMakePool_ok h
  obtain ⟨cap, u, ut, hL, hT, hG, hR, hDev, hCh, hD, hA, hK, hLt⟩ :=
    asidControlMakePoolChecks_ok hC
  have hFree : st.asidPools.taken k = false := by
    obtain ⟨-, -, -, -, -, -, hS⟩ := asidLabelFreeSlot_spec (hK ▸ hLt)
    unfold asidPoolSlotFree asidPoolTaken at hS
    rw [hK]; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hS; exact hS.2
  exact ⟨cap, u, ut, dst, k, _, hL, hT, hG, hR, hDev, hCh, hD, hA, hK, hLt, hFree,
    cspaceInsertSlot_of_admitted hA _, rfl⟩

-- ============================================================================
-- The compiled MakePool: the checks as one word, the writes in place
-- ============================================================================

/-- **The pool-table slot a MakePool through `parent` takes**: the first free
slot of the label of the untyped `parent`'s capability names
(`asidLabelFreeSlot`), or `asidPoolCount` when `parent` holds no capability
to an object. -/
@[inline] def asidControlMakePoolSlot (parent : CSpaceAddr) (st : SystemState) : Nat :=
  match SystemState.lookupSlotCap st parent with
  | some cap =>
    match cap.target with
    | .object u => asidLabelFreeSlot st u
    | _ => asidPoolCount
  | none => asidPoolCount

/-- **The checks of a MakePool whose slots are resolved, as one word**, read
before any write: the table has a free slot, `parent` holds a capability to a
4 KiB non-device untyped with no derivation child whose label has a free slot,
and `dst` is an admitted destination.  An admitted MakePool is its writes
(`asidControlMakePoolChecks_of_admitted`). -/
@[inline] def asidControlMakePoolAdmitted (parent dst : CSpaceAddr) (st : SystemState) : Bool :=
  asidTableHasFreeSlot st &&
  (match SystemState.lookupSlotCap st parent with
   | some cap =>
     asidPoolUntypedAdmitted st cap && !hasCdtChildren st parent &&
       decide (asidControlMakePoolSlot parent st < asidPoolCount)
   | none => false) &&
  cspaceDstAdmitted dst st

/-- **An admitted MakePool's checks answer its destination and its slot.** -/
theorem asidControlMakePoolChecks_of_admitted {parent dst : CSpaceAddr}
    {rootCap? : Option Capability} {index : SeLe4n.CPtr} {depth : Nat} {st : SystemState}
    (hD : asidControlDstSlot rootCap? index depth st = .ok dst)
    (hA : asidControlMakePoolAdmitted parent dst st = true) :
    asidControlMakePoolChecks parent rootCap? index depth st =
      .ok (dst, asidControlMakePoolSlot parent st) := by
  unfold asidControlMakePoolAdmitted at hA
  simp only [Bool.and_eq_true] at hA
  obtain ⟨⟨hF, hP⟩, hDst⟩ := hA
  unfold asidControlMakePoolChecks
  simp only [hF, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hL : SystemState.lookupSlotCap st parent with
  | none => rw [hL] at hP; cases hP
  | some cap =>
    rw [hL] at hP
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at hP
    obtain ⟨⟨hU, hC⟩, hK⟩ := hP
    simp only [hU, hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hD,
      (cspaceDstRefusal_eq_ok_iff dst st).2 hDst]
    unfold asidControlMakePoolSlot at hK ⊢
    simp only [hL] at hK ⊢
    cases hT : cap.target with
    | object u =>
      simp only [hT] at hK
      simp only [hK, ↓reduceIte]
    | _ => simp only [hT] at hK; exact absurd hK (Nat.lt_irrefl _)

/-- **A MakePool's writes on its slots' words**, the pool-table slot read
first, before any write (`asidControlMakePoolSlot`), so the live arm builds no
address record ahead of the writes. -/
def asidControlMakePoolPerformAt (parentCnode : SeLe4n.ObjId) (parentSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  let k := asidControlMakePoolSlot ⟨parentCnode, parentSlot⟩ st
  asidControlMakePoolPerform ⟨parentCnode, parentSlot⟩ ⟨dstCnode, dstSlot⟩ k st

/-- `asidControlMakePoolAdmitted` on the slots' words. -/
def asidControlMakePoolAdmittedAt (parentCnode : SeLe4n.ObjId) (parentSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (st : SystemState) : Bool :=
  asidControlMakePoolAdmitted ⟨parentCnode, parentSlot⟩ ⟨dstCnode, dstSlot⟩ st

end SeLe4n.Kernel.Architecture
