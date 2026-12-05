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
import SeLe4n.Kernel.Lifecycle.Operations.RetypeWindow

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

WS-SX SX53.2 part 8: the pool is an object of its own, carved through the
retype window (`untypedRetypeWindow`, one object of `CarveRequest.asidPool`),
so the model's checks of every carve follow seL4's: the id range the untyped
lies in has a free id for it, the id lies in the physical address space, and
the kernel heap holds the pool (`untypedRetypeWindowRefusal`).  An untyped
seL4's checks admit passes the window's own checks of it: it is 4 KiB, holds
no child, and is not device memory.

The pool takes the table's first free slot, as seL4's does
(`asidControlPoolSlot`).  The pick is global, and no label rule scopes it: the
ASID-control capability authorises every ASID, so under l4v's `pas_refined` its
holder's label is every pool slot's label (`asidControlConfined`), and a
confined deployment's root task, the initialiser, drops or confines the
capability before it hands the system over.

The writes are seL4's: the pool object carved from the untyped at the first
free id of its range, its binding array built fresh with every entry empty
(`AsidPoolTable.freshPool`, seL4's `memzero` of the pool), the untyped's free
index advanced past it, which for a 4 KiB untyped is its region's size (no carve
may follow from it, `MAX_FREE_INDEX`), the pool capability inserted as a
derivation child of the untyped capability's slot (`cteInsert`), and the pool
object named in its slot of the table (`armKSASIDTable[i] = pool`).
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

/-- **A slot the scan answers below `asidPoolCount` is free and in its range.** -/
theorem asidFreeSlotLoop_lt {st : SystemState} {n i : Nat}
    (h : asidFreeSlotLoop st i n < asidPoolCount) :
    asidPoolSlotFree st (asidFreeSlotLoop st i n) = true ∧ i ≤ asidFreeSlotLoop st i n ∧
      asidFreeSlotLoop st i n < i + n := by
  rcases asidFreeSlotLoop_spec st n i with e | h'
  · rw [e] at h; exact absurd h (Nat.lt_irrefl _)
  · exact h'

/-- **The pool-table slot a MakePool takes**, or `asidPoolCount` when the
table is full: seL4's scan of `armKSASIDTable` for its first empty slot
(`for i < nASIDPools && armKSASIDTable[i]`), global, as seL4's is.  The one
place the slot rule lives, so the checks, the compiled arm and every proof read
it through this name.  The pick is global because the ASID-control capability
authorises every ASID: its holder's label is every pool slot's label
(`asidControlConfined`, l4v's `pas_refined` with `acap_asid'`), so no label
rule is needed to keep a pool in its maker's label. -/
def asidControlPoolSlot (st : SystemState) : Nat :=
  asidFreeSlotLoop st 0 asidPoolCount

/-- **Whether the pool table has a free slot**, seL4's scan of `armKSASIDTable`
(`for i < nASIDPools && armKSASIDTable[i]`). -/
@[inline] def asidTableHasFreeSlot (st : SystemState) : Bool :=
  decide (asidControlPoolSlot st < asidPoolCount)

/-- **The slot the scan picks is free.** -/
theorem asidControlPoolSlot_free {st : SystemState} (h : asidControlPoolSlot st < asidPoolCount) :
    asidPoolTaken st (asidControlPoolSlot st) = false := by
  obtain ⟨hS, -, -⟩ := asidFreeSlotLoop_lt h
  unfold asidPoolSlotFree at hS
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hS
  exact hS.2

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

/-- **seL4's checks of a MakePool, in its order** (`decodeARMMMUInvocation`'s
`ARMASIDControlMakePool` case), answering the destination slot and the
pool-table slot: the table has a free slot (`targetSlotOccupied`, seL4's
`DeleteFirst`, otherwise), the untyped capability in `parent` names a 4 KiB
non-device untyped (`invalidCapability 1` otherwise), its slot has no derivation
child (`revocationRequired`, seL4's `RevokeFirst`, otherwise), the root names a
slot (`asidControlDstSlot`, its refusals), and the slot is empty
(`cspaceDstRefusal`, `targetSlotOccupied`); the pool takes the table's first
free slot (`asidControlPoolSlot`).  WS-SX SX53.2 part 8: then the window's
checks of the pool's carve (`untypedRetypeWindowRefusal`).  It reads the state
and writes nothing. -/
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
          match untypedRetypeWindowRefusal st parent dst (.asidPool (asidControlPoolSlot st)) 1 with
          | some e => .error e
          | none => .ok (dst, asidControlPoolSlot st)

/-- **The id the pool object takes**: the first free id of the range the
untyped in `parent` lies in (`windowObjId`), read at the state the MakePool is
handed, the id the window's carve stores the pool at. -/
@[inline] def asidControlPoolObjId (st : SystemState) (parent : CSpaceAddr) : SeLe4n.ObjId :=
  windowObjId st.idPools (windowUntypedId st parent) 0

/-- **The pool table with pool object `oid` in slot `k`**, out of line, so the
state is handed over and the table written in place
(`AsidPoolTable.makePool`, seL4's `armKSASIDTable[i] = pool`). -/
@[noinline] def withAsidPoolMade (st : SystemState) (k : Nat) (oid : SeLe4n.ObjId) : SystemState :=
  { st with asidPools := st.asidPools.makePool k oid }

/-- **A MakePool's writes**, seL4's `performASIDControlInvocation`: the pool
object carved from the untyped in `parent` through the retype window
(`untypedRetypeWindowResult` of one `CarveRequest.asidPool`): the object stored
at the first free id of the untyped's range, recorded as the untyped's child,
the untyped capability's free index advanced past it (its region's size, seL4's
`MAX_FREE_INDEX`), the pool capability inserted into `dst` as a derivation child
of `parent` (`cteInsert`), and the id drawn; then the pool object named in slot
`k` of the table (`withAsidPoolMade`). -/
def asidControlMakePoolPerform (parent dst : CSpaceAddr) (k : Nat) (st : SystemState) :
    SystemState :=
  withAsidPoolMade (untypedRetypeWindowResult parent dst (.asidPool k) 1 st) k
    (asidControlPoolObjId st parent)

/-- **`ARM_ASIDControl_MakePool`**: seL4's checks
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
slot the root names, an admitted destination; and `k` is the table's first free
slot. -/
theorem asidControlMakePoolChecks_ok {parent : CSpaceAddr} {rootCap? : Option Capability}
    {index : SeLe4n.CPtr} {depth : Nat} {st : SystemState} {dst : CSpaceAddr} {k : Nat}
    (h : asidControlMakePoolChecks parent rootCap? index depth st = .ok (dst, k)) :
    ∃ (cap : Capability) (u : SeLe4n.ObjId) (ut : UntypedObject),
      SystemState.lookupSlotCap st parent = some cap ∧ cap.target = .object u ∧
      st.getUntyped? u = some ut ∧ ut.regionSize = asidPoolBytes ∧ ut.isDevice = false ∧
      hasCdtChildren st parent = false ∧
      asidControlDstSlot rootCap? index depth st = .ok dst ∧
      cspaceDstAdmitted dst st = true ∧
      k = asidControlPoolSlot st ∧ k < asidPoolCount ∧
      untypedRetypeWindowRefusal st parent dst (.asidPool k) 1 = none := by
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
              cases hW : untypedRetypeWindowRefusal st parent d (.asidPool (asidControlPoolSlot st)) 1
                with
              | some e => rw [hW] at h; cases h
              | none =>
              rw [hW] at h
              simp only at h
              unfold asidPoolUntypedAdmitted at hU
              cases hT : cap.target with
              | object u =>
                rw [hT] at hU
                simp only at hU
                cases hG : st.getUntyped? u with
                | none => rw [hG] at hU; cases hU
                | some ut =>
                  rw [hG] at hU
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
                    Bool.not_true] at hU
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact ⟨cap, u, ut, rfl, hT, hG, hU.1, hU.2, by simpa using hC, rfl,
                    (cspaceDstRefusal_eq_ok_iff _ _).1 hR, rfl,
                    by simpa [asidTableHasFreeSlot] using hF, hW⟩
              | _ => all_goals (rw [hT] at hU; cases hU)
      · simp only [hU, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hF, Bool.not_false, ↓reduceIte] at h; cases h

/-- `withAsidPoolMade` writes the pool table alone. -/
@[simp] theorem withAsidPoolMade_objects (st : SystemState) (k : Nat) (oid : SeLe4n.ObjId) :
    (withAsidPoolMade st k oid).objects = st.objects := rfl

@[simp] theorem withAsidPoolMade_scheduler (st : SystemState) (k : Nat) (oid : SeLe4n.ObjId) :
    (withAsidPoolMade st k oid).scheduler = st.scheduler := rfl

@[simp] theorem withAsidPoolMade_machine (st : SystemState) (k : Nat) (oid : SeLe4n.ObjId) :
    (withAsidPoolMade st k oid).machine = st.machine := rfl

@[simp] theorem withAsidPoolMade_asidPools (st : SystemState) (k : Nat) (oid : SeLe4n.ObjId) :
    (withAsidPoolMade st k oid).asidPools = st.asidPools.makePool k oid := rfl

/-- `withAsidPoolMade` writes nothing but the pool table. -/
theorem withAsidPoolMade_eq (st : SystemState) (k : Nat) (oid : SeLe4n.ObjId) :
    withAsidPoolMade st k oid = { st with asidPools := st.asidPools.makePool k oid } := rfl

/-- **A successful MakePool, step by step**: the checks' facts, an admitted
window of one pool (`untypedRetypeWindowRefusal`), whose result is the pool's
carve (`untypedRetypeWindowResult`), and the table write naming the pool
object. -/
theorem asidControlMakePool_ok_decompose {parent : CSpaceAddr}
    {rootCap? : Option Capability} {index : SeLe4n.CPtr} {depth : Nat} {st st' : SystemState}
    (h : asidControlMakePool parent rootCap? index depth st = .ok ((), st')) :
    ∃ (cap : Capability) (u : SeLe4n.ObjId) (ut : UntypedObject) (dst : CSpaceAddr) (k : Nat),
      SystemState.lookupSlotCap st parent = some cap ∧ cap.target = .object u ∧
      st.getUntyped? u = some ut ∧ ut.regionSize = asidPoolBytes ∧ ut.isDevice = false ∧
      hasCdtChildren st parent = false ∧
      asidControlDstSlot rootCap? index depth st = .ok dst ∧
      cspaceDstAdmitted dst st = true ∧
      k = asidControlPoolSlot st ∧ k < asidPoolCount ∧ asidPoolTaken st k = false ∧
      untypedRetypeWindowRefusal st parent dst (.asidPool k) 1 = none ∧
      st' = withAsidPoolMade (untypedRetypeWindowResult parent dst (.asidPool k) 1 st) k
        (asidControlPoolObjId st parent) := by
  obtain ⟨dst, k, hC, rfl⟩ := asidControlMakePool_ok h
  obtain ⟨cap, u, ut, hL, hT, hG, hR, hDev, hCh, hD, hA, hK, hLt, hW⟩ :=
    asidControlMakePoolChecks_ok hC
  have hFree : asidPoolTaken st k = false := hK ▸ asidControlPoolSlot_free (hK ▸ hLt)
  exact ⟨cap, u, ut, dst, k, hL, hT, hG, hR, hDev, hCh, hD, hA, hK, hLt, hFree, hW, rfl⟩

-- ============================================================================
-- The compiled MakePool: the checks as one word, the writes in place
-- ============================================================================

/-- **The checks of a MakePool whose slots are resolved, as one word**, read
before any write: the table has a free slot, `parent` holds a capability to a
4 KiB non-device untyped with no derivation child, `dst` is an admitted
destination, and (WS-SX SX53.2 part 8) the window admits the pool's carve, read
off its words (`untypedRetypeWindowRefusalCode` at the pool's kind code `10`).
An admitted MakePool is its writes (`asidControlMakePoolChecks_of_admitted`). -/
@[inline] def asidControlMakePoolAdmitted (parent dst : CSpaceAddr) (st : SystemState) : Bool :=
  asidTableHasFreeSlot st &&
  (match SystemState.lookupSlotCap st parent with
   | some cap => asidPoolUntypedAdmitted st cap && !hasCdtChildren st parent
   | none => false) &&
  cspaceDstAdmitted dst st &&
  (untypedRetypeWindowRefusalCode st parent dst 10 (asidControlPoolSlot st) 1).isNone

/-- The window's refusal of the pool's carve, read off its words, is the
window's refusal of the request. -/
theorem asidControlPoolWindowRefusal_eq (st : SystemState) (parent dst : CSpaceAddr) (k : Nat) :
    untypedRetypeWindowRefusalCode st parent dst 10 k 1 =
      untypedRetypeWindowRefusal st parent dst (.asidPool k) 1 :=
  untypedRetypeWindowRefusalCode_eq_req st parent dst (.ofNat 0) SeLe4n.Kernel.Concurrency.bootCoreId (.asidPool k) 1

/-- **An admitted MakePool's checks answer its destination and its slot.** -/
theorem asidControlMakePoolChecks_of_admitted {parent dst : CSpaceAddr}
    {rootCap? : Option Capability} {index : SeLe4n.CPtr} {depth : Nat} {st : SystemState}
    (hD : asidControlDstSlot rootCap? index depth st = .ok dst)
    (hA : asidControlMakePoolAdmitted parent dst st = true) :
    asidControlMakePoolChecks parent rootCap? index depth st =
      .ok (dst, asidControlPoolSlot st) := by
  unfold asidControlMakePoolAdmitted at hA
  simp only [Bool.and_eq_true] at hA
  obtain ⟨⟨⟨hF, hP⟩, hDst⟩, hWin⟩ := hA
  rw [asidControlPoolWindowRefusal_eq, Option.isNone_iff_eq_none] at hWin
  unfold asidControlMakePoolChecks
  simp only [hF, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hL : SystemState.lookupSlotCap st parent with
  | none => rw [hL] at hP; cases hP
  | some cap =>
    rw [hL] at hP
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hP
    obtain ⟨hU, hC⟩ := hP
    simp only [hU, hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hD,
      (cspaceDstRefusal_eq_ok_iff dst st).2 hDst, hWin]

/-- **The refusal of a MakePool whose slots are resolved**, read in place: the
first of seL4's checks that fails, in its order (`asidControlMakePoolChecks`),
on the untyped's slot `parent` and the destination `dst` the walks resolved.
It builds no `Except`, no slot pair and no capability `Option`, so a refused
MakePool allocates nothing; it is the checks' refusal whenever the admission
fails (`asidControlMakePoolChecks_of_refused`). -/
@[inline] def asidControlMakePoolRefusal (parent dst : CSpaceAddr) (st : SystemState) :
    KernelError :=
  if !asidTableHasFreeSlot st then .targetSlotOccupied else
  match SystemState.lookupSlotCap st parent with
  | none => .invalidCapability asidControlUntypedCapNumber
  | some cap =>
    if !asidPoolUntypedAdmitted st cap then .invalidCapability asidControlUntypedCapNumber
    else if hasCdtChildren st parent then .revocationRequired
    else if cspaceDstAdmitted dst st then
      -- WS-SX SX53.2 part 8: the window's refusal of the pool's carve, read off
      -- its words; an admitted window is no refusal and is not reached here.
      match untypedRetypeWindowRefusalCode st parent dst 10 (asidControlPoolSlot st) 1 with
      | some e => e
      | none => .targetSlotOccupied
    else
      -- `cspaceDstRefusal`'s refusals, read in place: the destination is not
      -- admitted, so an addressable slot of a CNode is occupied.
      match st.getCNode? dst.cnode with
      | some cn => if !cn.slotAddressable dst.slot then .invalidArgument 0 else .targetSlotOccupied
      | none => .objectNotFound

/-- **A refused MakePool's checks answer its refusal**: with the destination
resolved, a MakePool the admission refuses is refused by the checks with
`asidControlMakePoolRefusal`. -/
theorem asidControlMakePoolChecks_of_refused {parent dst : CSpaceAddr}
    {rootCap? : Option Capability} {index : SeLe4n.CPtr} {depth : Nat} {st : SystemState}
    (hD : asidControlDstSlot rootCap? index depth st = .ok dst)
    (hA : asidControlMakePoolAdmitted parent dst st = false) :
    asidControlMakePoolChecks parent rootCap? index depth st =
      .error (asidControlMakePoolRefusal parent dst st) := by
  unfold asidControlMakePoolAdmitted at hA
  unfold asidControlMakePoolChecks asidControlMakePoolRefusal
  cases hF : asidTableHasFreeSlot st with
  | false => rfl
  | true =>
    simp only [hF, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hA ⊢
    cases hL : SystemState.lookupSlotCap st parent with
    | none => rfl
    | some cap =>
      rw [hL] at hA
      simp only at hA ⊢
      cases hU : asidPoolUntypedAdmitted st cap with
      | false => rfl
      | true =>
        simp only [hU, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hA ⊢
        cases hC : hasCdtChildren st parent with
        | true => rfl
        | false =>
          simp only [hC, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hD]
            at hA ⊢
          cases hDA : cspaceDstAdmitted dst st with
          | true =>
            simp only [hDA, Bool.true_and, ↓reduceIte, (cspaceDstRefusal_eq_ok_iff dst st).2 hDA,
              asidControlPoolWindowRefusal_eq] at hA ⊢
            cases hW : untypedRetypeWindowRefusal st parent dst
                (.asidPool (asidControlPoolSlot st)) 1 with
            | none => simp [hW] at hA
            | some e => simp
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            unfold cspaceDstAdmitted at hDA
            unfold cspaceDstRefusal
            cases hN : st.getCNode? dst.cnode with
            | none => rfl
            | some cn =>
              simp only [hN] at hDA ⊢
              cases hS : cn.slotAddressable dst.slot <;> cases hK : cn.lookup dst.slot <;>
                simp_all

/-- **A MakePool's writes on its slots' words**, the pool-table slot read
first, before any write (`asidControlPoolSlot`), so the live arm builds no
address record ahead of the writes. -/
def asidControlMakePoolPerformAt (parentCnode : SeLe4n.ObjId) (parentSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  let k := asidControlPoolSlot st
  asidControlMakePoolPerform ⟨parentCnode, parentSlot⟩ ⟨dstCnode, dstSlot⟩ k st

/-- WS-SX SX53.2 part 8: **a MakePool's writes as compiled**: the pool-table
slot and the pool's id read first, then the window's carve of the pool read off
its words (`untypedRetypeWindowResultCode` at kind code `10` and the slot as its
size word), so no request is built, and the table write
(`asidControlMakePoolPerformAt_eq_code`). -/
def asidControlMakePoolPerformCode (parentCnode : SeLe4n.ObjId) (parentSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  let k := asidControlPoolSlot st
  let oid := asidControlPoolObjId st ⟨parentCnode, parentSlot⟩
  withAsidPoolMade
    (untypedRetypeWindowResultCode parentCnode parentSlot dstCnode dstSlot 10 k (.ofNat 0) SeLe4n.Kernel.Concurrency.bootCoreId 1
      st) k oid

@[csimp] theorem asidControlMakePoolPerformAt_eq_code :
    @asidControlMakePoolPerformAt = @asidControlMakePoolPerformCode := by
  funext pc ps dc ds st
  unfold asidControlMakePoolPerformAt asidControlMakePoolPerformCode asidControlMakePoolPerform
  dsimp only
  rw [show untypedRetypeWindowResultCode pc ps dc ds 10 (asidControlPoolSlot st) (.ofNat 0) SeLe4n.Kernel.Concurrency.bootCoreId 1 st
      = untypedRetypeWindowResult ⟨pc, ps⟩ ⟨dc, ds⟩ (.asidPool (asidControlPoolSlot st)) 1 st from
    untypedRetypeWindowResultCode_eq ⟨pc, ps⟩ ⟨dc, ds⟩ (.ofNat 0) SeLe4n.Kernel.Concurrency.bootCoreId
      (.asidPool (asidControlPoolSlot st)) 1 st]

/-- `asidControlMakePoolRefusal` on the slots' words. -/
def asidControlMakePoolRefusalAt (parentCnode : SeLe4n.ObjId) (parentSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (st : SystemState) : KernelError :=
  asidControlMakePoolRefusal ⟨parentCnode, parentSlot⟩ ⟨dstCnode, dstSlot⟩ st

/-- `asidControlMakePoolAdmitted` on the slots' words. -/
def asidControlMakePoolAdmittedAt (parentCnode : SeLe4n.ObjId) (parentSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (st : SystemState) : Bool :=
  asidControlMakePoolAdmitted ⟨parentCnode, parentSlot⟩ ⟨dstCnode, dstSlot⟩ st

end SeLe4n.Kernel.Architecture
