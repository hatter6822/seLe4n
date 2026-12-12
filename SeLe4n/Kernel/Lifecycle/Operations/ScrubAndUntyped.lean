-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.Operations.CleanupPreservation
import SeLe4n.Model.Object.Unshare

/-!
AN4-G.5 (LIF-M05) child module extracted from
`SeLe4n.Kernel.Lifecycle.Operations`. Contains the untyped-memory model
(`objectTypeAllocSize`, `requiresPageAlignment`, `allocationBasePageAligned`),
the object-identifier address-space guard, the carve (`untypedRetypeObject`)
definition, and the complete preservation / soundness theorem cluster
that witnesses its capacity-gated, fresh-id-allocating, and
sequentially-atomic behaviour.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- WS-F2: Untyped Memory Model — the carve's untyped stage
-- ============================================================================

/-- WS-F2: The smallest allocation a kernel object type can be carved in — the
floor the carve (`untypedRetypeObject`) holds every carve to (`untypedAllocSizeTooSmall`).

WS-ZA ZA5.4 part 14: the kernel kinds are seL4's AArch64 MCS object sizes
(`getObjectSize`, `libsel4/sel4_arch_include/aarch64/sel4/sel4_arch/constants.h`):
a thread `2 ^ seL4_TCBBits` (11), an endpoint `2 ^ seL4_EndpointBits` (4), a
notification `2 ^ seL4_NotificationBits` (6 under MCS), a reply
`2 ^ seL4_ReplyBits` (5), and for the two kinds whose size the caller names, the
least it may name: a CNode of one radix bit (`2 ^ (1 + seL4_SlotBits)`) and a
scheduling context of `2 ^ seL4_MinSchedContextBits` (7).  A carve's own size is
`CarveRequest.size`, which is never below these. -/
def objectTypeAllocSize : KernelObjectType → Nat
  | .tcb => 2 ^ 11
  | .endpoint => 2 ^ 4
  | .notification => 2 ^ 6
  | .cnode => 2 ^ (1 + 5)
  | .vspaceRoot => 4096
  | .untyped => 4096
  | .schedContext => 2 ^ 7
  | .reply => 2 ^ 5
  -- WS-BP BP7.1: a frame is one page of the memory it is carved from.
  | .frame => SeLe4n.pageBytes
  -- WS-BP BP7.1 (`v0.36.12`): so is a page table.
  | .pageTable => SeLe4n.pageBytes
  -- WS-SX SX53.2 part 8: an ASID pool is seL4's 4 KiB object (`asidPoolBytes`).
  | .asidPool => 4096

/-- S5-G: Predicate for object types that require page-aligned allocation bases.
VSpace roots back page-table structures on ARM64, a page table is one, and a
frame is itself a page a mapping names by address, so their backing memory must
start on a 4KB page boundary. This matches seL4's alignment requirement for
page-table objects (seL4_PageTableObject, seL4_VSpaceObject).  A child untyped is
not here: it is aligned to its own size (`requiresSizeAlignment`), as seL4's
`alignUp(freeRef, 2^b)`, which is a page or more (`minUntypedSizeBits`). -/
def requiresPageAlignment : KernelObjectType → Bool
  | .vspaceRoot => true
  -- WS-BP BP7.1: a frame is mapped by address, and a mapping names a page.
  | .frame => true
  -- WS-BP BP7.1 (`v0.36.12`): a table descriptor names a page.
  | .pageTable => true
  | _ => false

/-- WS-ZA ZA5.4 part 14: **the kinds aligned to their own size**, as seL4's
`Untyped_Retype` places every object at a multiple of its size
(`alignUp(freeRef, objectSize)` in `decodeUntypedInvocation`): the kernel
objects — a thread, an endpoint, a notification, a reply, a CNode and a
scheduling context — and a child untyped of `2^b` bytes.  A CNode is aligned to its size and not to a page, as in
seL4, so a CNode of one radix bit is 64 bytes on a 64-byte boundary.

The carve is at the invoked capability's free index rounded up to that
multiple (`alignedCarveIndex`), as seL4's `alignUp(freeRef, objectSize)`: a
misaligned free index is skipped over, never refused. -/
def requiresSizeAlignment : KernelObjectType → Bool
  | .tcb => true
  | .endpoint => true
  | .notification => true
  | .cnode => true
  | .schedContext => true
  | .reply => true
  -- WS-ZA ZA5.4 part 14: a child untyped of `2^b` bytes on a multiple of
  -- `2^b`, as seL4 (`alignUp(freeRef, 2^b)`); `b ≥ 12`, so it is on a page.
  | .untyped => true
  | .vspaceRoot => false
  | .frame => false
  | .pageTable => false
  -- WS-SX SX53.2 part 8: an ASID pool on a multiple of its 4 KiB, as seL4's.
  | .asidPool => true

/-- S5-G: Check whether the untyped allocation base at free index `idx`
(`regionBase + idx`) is page-aligned. Returns `true` when alignment is satisfied.
The index is the invoked capability's (`Capability.freeIndex`, seL4's
`capFreeIndex`), not the object's. -/
def allocationBasePageAligned (ut : UntypedObject) (idx : Nat) : Bool :=
  (ut.regionBase.toNat + idx) % 4096 == 0

/-- WS-ZA ZA5.4 part 14: **is the base at free index `idx` aligned as a carve of
`size` bytes of kind `ty` must be?**  On a page for the page kinds
(`requiresPageAlignment`), on a multiple of its own size for the kernel kinds
(`requiresSizeAlignment`), and anywhere otherwise.  The one alignment question
the carve asks before it writes. -/
def carveBaseAligned (ty : KernelObjectType) (size : Nat) (ut : UntypedObject) (idx : Nat) :
    Bool :=
  if requiresPageAlignment ty then allocationBasePageAligned ut idx
  else if requiresSizeAlignment ty then (ut.regionBase.toNat + idx) % size == 0
  else true

/-- WS-ZA ZA5.4 part 14: **the boundary a carve of `size` bytes of kind `ty`
starts on** — a page for the page kinds, the object's own size for the kernel
kinds, and any byte otherwise.  The one owner of the alignment unit:
`carveBaseAligned` asks whether a base is on it and `alignedCarveIndex` rounds
up to it. -/
def carveAlignment (ty : KernelObjectType) (size : Nat) : Nat :=
  if requiresPageAlignment ty then 4096
  else if requiresSizeAlignment ty then size
  else 1

/-- `n` rounded up to a multiple of `a` (`n` itself when `a` is `0`). -/
def alignUpNat (n a : Nat) : Nat :=
  if a = 0 then n else (n + a - 1) / a * a

theorem le_alignUpNat (n a : Nat) : n ≤ alignUpNat n a := by
  unfold alignUpNat
  split
  · exact Nat.le_refl n
  · rename_i ha
    have hpos : 0 < a := Nat.pos_of_ne_zero ha
    have h := Nat.lt_div_mul_add (a := n + a - 1) hpos
    omega

theorem alignUpNat_mod (n a : Nat) (ha : a ≠ 0) : alignUpNat n a % a = 0 := by
  simp [alignUpNat, ha, Nat.mul_mod_left]

/-- WS-ZA ZA5.4 part 14: **the free index a carve is made at** — the invoked
capability's index `idx`, rounded up so the base `regionBase + idx` is on the
carve's boundary (`carveAlignment`), as seL4's `decodeUntypedInvocation` hands
`invokeUntyped_Retype` the `alignUp(freeRef, objectSize)` base.  The bytes
skipped are left free and are never handed out by this capability, as in seL4. -/
def alignedCarveIndex (ty : KernelObjectType) (size : Nat) (ut : UntypedObject) (idx : Nat) :
    Nat :=
  alignUpNat (ut.regionBase.toNat + idx) (carveAlignment ty size) - ut.regionBase.toNat

theorem le_alignedCarveIndex (ty : KernelObjectType) (size : Nat) (ut : UntypedObject)
    (idx : Nat) : idx ≤ alignedCarveIndex ty size ut idx := by
  have := le_alignUpNat (ut.regionBase.toNat + idx) (carveAlignment ty size)
  unfold alignedCarveIndex; omega

/-- **The rounded index is aligned**, for every kind and every capability index —
which is why the carve asks no alignment question of the caller. -/
theorem carveBaseAligned_alignedCarveIndex (ty : KernelObjectType) (size : Nat)
    (ut : UntypedObject) (idx : Nat) (hSize : requiresSizeAlignment ty = true → size ≠ 0) :
    carveBaseAligned ty size ut (alignedCarveIndex ty size ut idx) = true := by
  have hle := le_alignUpNat (ut.regionBase.toNat + idx) (carveAlignment ty size)
  have hEq : ut.regionBase.toNat + alignedCarveIndex ty size ut idx =
      alignUpNat (ut.regionBase.toNat + idx) (carveAlignment ty size) := by
    unfold alignedCarveIndex; omega
  unfold carveBaseAligned allocationBasePageAligned
  rw [hEq]
  by_cases hP : requiresPageAlignment ty = true
  · have h := alignUpNat_mod (ut.regionBase.toNat + idx) (carveAlignment ty size)
      (by simp [carveAlignment, hP])
    have hc : carveAlignment ty size = 4096 := by simp [carveAlignment, hP]
    simp only [carveAlignment, hP, ↓reduceIte] at h
    simp [hP, hc, h]
  · by_cases hS : requiresSizeAlignment ty = true
    · have h := alignUpNat_mod (ut.regionBase.toNat + idx) (carveAlignment ty size)
        (by simp [carveAlignment, hP, hS, hSize hS])
      have hc : carveAlignment ty size = size := by simp [carveAlignment, hP, hS]
      simp only [carveAlignment, hP, hS, Bool.false_eq_true, ↓reduceIte] at h
      simp [hP, hS, hc, h]
    · simp [hP, hS]

/-- A page kind's carve base is aligned exactly when it is on a page. -/
theorem carveBaseAligned_of_page {ty : KernelObjectType} (h : requiresPageAlignment ty = true)
    (size : Nat) (ut : UntypedObject) (idx : Nat) :
    carveBaseAligned ty size ut idx = allocationBasePageAligned ut idx := by
  simp [carveBaseAligned, h]

-- ============================================================================
-- The object identifier's extent stays inside the physical address space
-- ============================================================================

/-- The largest extent any object kind has: a page. -/
def maxObjectAllocSize : Nat := SeLe4n.pageBytes

theorem objectTypeAllocSize_le_max (ty : KernelObjectType) :
    objectTypeAllocSize ty ≤ maxObjectAllocSize := by
  cases ty <;> simp [objectTypeAllocSize, maxObjectAllocSize, SeLe4n.pageBytes]

/-- Whether every extent `[childId × size, + size)` an identifier names (`size`
the `objectTypeAllocSize` of any kind) lies inside the machine's physical
address space: `(childId + 1) × maxObjectAllocSize ≤ 2 ^ width`,
compared as `childId < 2 ^ width / maxObjectAllocSize` so a refused identifier
is never multiplied out.  An object is memory, so its extent is a physical
range; an extent past the address width names no memory. -/
def objectIdInAddressSpace (ms : MachineState) (childId : SeLe4n.ObjId) : Bool :=
  childId.toNat < 2 ^ ms.physicalAddressWidth / maxObjectAllocSize

theorem objectIdInAddressSpace_extent (ms : MachineState) (childId : SeLe4n.ObjId)
    (h : objectIdInAddressSpace ms childId = true) (ty : KernelObjectType) :
    childId.toNat * objectTypeAllocSize ty + objectTypeAllocSize ty ≤
      2 ^ ms.physicalAddressWidth := by
  have hPos : 0 < maxObjectAllocSize := by simp [maxObjectAllocSize, SeLe4n.pageBytes]
  have hLt : childId.toNat < 2 ^ ms.physicalAddressWidth / maxObjectAllocSize := by
    simpa [objectIdInAddressSpace] using h
  have hLe : (childId.toNat + 1) * maxObjectAllocSize ≤ 2 ^ ms.physicalAddressWidth :=
    (Nat.le_div_iff_mul_le hPos).mp hLt
  have hTy : (childId.toNat + 1) * objectTypeAllocSize ty ≤ 2 ^ ms.physicalAddressWidth :=
    Nat.le_trans (Nat.mul_le_mul_left _ (objectTypeAllocSize_le_max ty)) hLe
  rw [Nat.succ_mul] at hTy
  exact hTy

/-- WS-ZA ZA5.4 part 41: **the free index a carve through `authority` starts
from** — seL4's `decodeUntypedInvocation`: a capability with no derivation child
(`hasCdtChildren`, seL4's `ensureNoChildren`) is treated as reset, so the carve
starts at 0; one with a child starts at its own free index (`capFreeIndex`).  The
carve then rounds it up to its boundary (`alignedCarveIndex`). -/
@[inline] def retypeFreeIndex (st : SystemState) (authority : CSpaceAddr) (cap : Capability) :
    Nat :=
  if hasCdtChildren st authority then cap.freeIndex else 0

/-- WS-ZA ZA5.4 part 41: **the reset's refusal, asked by the carve** — a carve
through a capability with no derivation child resets the untyped (seL4 resets
inside `Untyped_Retype`; the model has no separate reset since WS-SX SX7.1), and
the reset refuses while the untyped's child list still records a carved object:
an object can outlive its last capability, and a carve from 0 would hand its
memory out again. -/
@[inline] def retypeResetAdmitted (st : SystemState) (authority : CSpaceAddr)
    (ut : UntypedObject) : Bool :=
  hasCdtChildren st authority || ut.children.isEmpty

/-- With the reset admitted, the carve starts either at the capability's index or
at 0 over an untyped that records no child. -/
theorem retypeFreeIndex_cases {st : SystemState} {authority : CSpaceAddr} {cap : Capability}
    {ut : UntypedObject} (h : retypeResetAdmitted st authority ut = true) :
    (hasCdtChildren st authority = true ∧ retypeFreeIndex st authority cap = cap.freeIndex) ∨
    (hasCdtChildren st authority = false ∧ ut.children = [] ∧
      retypeFreeIndex st authority cap = 0) := by
  unfold retypeResetAdmitted at h
  unfold retypeFreeIndex
  cases hC : hasCdtChildren st authority
  · rw [hC, Bool.false_or] at h
    exact Or.inr ⟨rfl, List.isEmpty_iff.mp h, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- WS-ZA ZA5.4: **the untyped once `size` bytes are carved from it for
`childId` at free index `idx`** — `UntypedObject.allocate`'s record, total. -/
@[inline] def _root_.SeLe4n.Model.UntypedObject.allocated (ut : UntypedObject) (idx : Nat)
    (childId : SeLe4n.ObjId) (size : Nat) : UntypedObject :=
  { ut with
      children := { objId := childId, offset := idx, size := size } :: ut.children }

theorem _root_.SeLe4n.Model.UntypedObject.allocate_eq_allocated (ut : UntypedObject) (idx : Nat)
    (childId : SeLe4n.ObjId) (size : Nat) (h : ut.canAllocate idx size = true) :
    ut.allocate idx childId size = some (ut.allocated idx childId size, idx) := by
  unfold UntypedObject.allocate UntypedObject.allocated
  rw [if_pos h]

/-- WS-ZA ZA5.4: the state a store leaves — `storeObject` never refuses. -/
@[inline] def storedState (id : SeLe4n.ObjId) (obj : KernelObject) (st : SystemState) :
    SystemState :=
  match storeObject id obj st with
  | .ok ((), st') => st'
  | .error _ => st

theorem storeObject_eq_storedState (id : SeLe4n.ObjId) (obj : KernelObject) (st : SystemState) :
    storeObject id obj st = .ok ((), storedState id obj st) := rfl

/-- WS-ZA ZA5.4: `storedState` as compiled: `storeObjectImpl`'s branches read as
states, so the store's result is never built. -/
@[inline] def storedStateImpl (id : SeLe4n.ObjId) (obj : KernelObject) (st : SystemState) :
    SystemState :=
  if storeLeavesIndexAndTypes st id obj.objectType then withObjectInserted st id obj
  else if storeIsFresh st id then storeFresh st id obj
  else match storeObjectImpl id obj st with
    | .ok ((), st') => st'
    | .error _ => st

@[csimp] theorem storedState_eq_impl : @storedState = @storedStateImpl := by
  funext id obj st
  unfold storedState storedStateImpl
  rw [storeObject_eq_impl]
  unfold storeObjectImpl
  by_cases h1 : storeLeavesIndexAndTypes st id obj.objectType = true
  · simp only [h1, ↓reduceIte, withObjectInserted]
  · by_cases h2 : storeIsFresh st id = true
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

/-- WS-ZA ZA5.4: whether no child of the list is recorded at `childId`, read
entry by entry, so no predicate closure is built. -/
def childrenNameNone (childId : SeLe4n.ObjId) : List UntypedChild → Bool
  | [] => true
  | c :: cs => if c.objId == childId then false else childrenNameNone childId cs

theorem childrenNameNone_eq (childId : SeLe4n.ObjId) (cs : List UntypedChild) :
    childrenNameNone childId cs = !cs.any (fun c => c.objId == childId) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold childrenNameNone
    by_cases h : (c.objId == childId) = true
    · simp [h]
    · simp [h, ih]

/-- WS-ZA ZA5.4: **the carve's refusals** for an untyped `ut` at
`untypedId`, the authority capability `authCap` already read from the slot
`authCnode`/`authSlot`, read before any write; the carve is at the index it
starts from (`retypeFreeIndex`: `authCap`'s free index, or 0 through a slot with
no derivation child) rounded up to the carve's boundary (`alignedCarveIndex`).
The new object enters as its type `ty` alone, so the check builds no object, and
the slot as its two words, so no slot reference is built. -/
def untypedStageAdmitted (st : SystemState) (authCnode : SeLe4n.ObjId)
    (authSlot : SeLe4n.Slot) (authCap : Capability)
    (untypedId childId : SeLe4n.ObjId) (ty : KernelObjectType) (size : Nat)
    (ut : UntypedObject) : Bool :=
  !(ut.isDevice && !ty.deviceBackable) &&
  objectIdInAddressSpace st.machine childId &&
  !decide (size < objectTypeAllocSize ty) &&
  lifecycleRetypeAuthority authCap untypedId &&
  retypeResetAdmitted st { cnode := authCnode, slot := authSlot } ut &&
  ut.canAllocate (alignedCarveIndex ty size ut
    (retypeFreeIndex st { cnode := authCnode, slot := authSlot } authCap)) size

/-- WS-ZA ZA5.4: **the carve's writes**: the child recorded in the
untyped at free index `idx`, the new object stored at its id, and the authority
capability's free index advanced past it in its slot. -/
@[inline] def untypedStageWrites (authority : CSpaceAddr) (idx : Nat)
    (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject) (size : Nat) (ut : UntypedObject) (st : SystemState) :
    SystemState :=
  setCapFreeIndex
    (storedState childId newObj (storedState untypedId (.untyped (ut.allocated idx childId size)) st))
    authority (idx + size)

/-- WS-SX SX53.1 part 5: **a carve's child id is fresh at `st`**: it names no
object, no interrupt node, and no child the untyped the capability in
`authority` names records.  The window proves it of every carve it makes from its
refusal and the store's bookkeeping (`RetypeWindowFrame.carveIdFresh`); the
proofs of a carve read it here, not off the carve's own checks. -/
def carveIdFresh (st : SystemState) (authority : CSpaceAddr) (childId : SeLe4n.ObjId) : Prop :=
  st.objects[childId]? = none ∧
    isIrqNodeObjId InterruptLineSet.capacity childId = false ∧
    ∀ (cap : Capability) (untypedId : SeLe4n.ObjId) (ut : UntypedObject),
      SystemState.lookupSlotCap st authority = some cap → cap.target = .object untypedId →
      st.getUntyped? untypedId = some ut → childrenNameNone childId ut.children = true

/-- WS-SX SX53.1: **the untyped stage of a carve** — what a carve does to the
untyped and the invoked capability before it scrubs and installs: the authority
slot `authority` holds `authCap`, the untyped `ut` is at `untypedId`, the stage's
checks admit it (`untypedStageAdmitted`), the child id is fresh
(`carveIdFresh`), and `st'` is the stage's writes
(`untypedStageWrites`) at the index the carve starts from rounded up to the
carve's boundary.  A relation the proofs read, not a transition: the carve
(`untypedRetypeObject`) is the only path that makes these writes, at the id the
window draws from its untyped's range. -/
def UntypedStage (authority : CSpaceAddr) (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject) (allocSize : Nat) (st st' : SystemState) : Prop :=
  ∃ (authCap : Capability) (ut : UntypedObject),
    SystemState.lookupSlotCap st authority = some authCap ∧
    st.getObject? untypedId = some (.untyped ut) ∧
    untypedStageAdmitted st authority.cnode authority.slot authCap untypedId childId
      newObj.objectType allocSize ut = true ∧
    carveIdFresh st authority childId ∧
    st' = untypedStageWrites authority
      (alignedCarveIndex newObj.objectType allocSize ut (retypeFreeIndex st authority authCap))
      untypedId childId newObj allocSize ut st

/-- The stage's checks, one by one. -/
theorem untypedStageAdmitted_parts {st : SystemState} {authority : CSpaceAddr}
    {authCap : Capability} {untypedId childId : SeLe4n.ObjId} {ty : KernelObjectType}
    {size : Nat} {ut : UntypedObject}
    (hA : untypedStageAdmitted st authority.cnode authority.slot authCap untypedId childId
      ty size ut = true) :
    (ut.isDevice = false ∨ ty.deviceBackable = true) ∧
      objectIdInAddressSpace st.machine childId = true ∧
      ¬(size < objectTypeAllocSize ty) ∧
      lifecycleRetypeAuthority authCap untypedId = true ∧
      retypeResetAdmitted st authority ut = true ∧
      ut.canAllocate (alignedCarveIndex ty size ut (retypeFreeIndex st authority authCap))
        size = true := by
  unfold untypedStageAdmitted at hA
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.and_eq_false_iff, Bool.not_eq_false'] at hA
  obtain ⟨⟨⟨⟨⟨hDev, hAddr⟩, hSize⟩, hAuth⟩, hReset⟩, hCan⟩ := hA
  refine ⟨?_, hAddr, hSize, hAuth, hReset, hCan⟩
  cases hD : ut.isDevice
  · exact Or.inl rfl
  · rcases hDev with h | h
    · rw [hD] at h; cases h
    · exact Or.inr h

/-- AJ2-D (M-09): **allocation freshness** — the stage's child id names no
object before the stage: every new object is created at a previously empty id,
so two typed ids of one number cannot both name live objects. -/
theorem untypedStage_childId_fresh
    (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject)
    (allocSize : Nat)
    (st st' : SystemState)
    (hOk : UntypedStage authority untypedId childId newObj allocSize st st') :
    st.objects[childId]?.isSome = false := by
  obtain ⟨_, _, _, _, _, ⟨hF, _⟩, _⟩ := hOk
  rw [hF]; rfl

/-- WS-ZA ZA6.32: **the stage's child is no interrupt node**: a fresh child id
is none of the nodes' reserved ids. -/
theorem untypedStage_childId_notIrqNode
    (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject)
    (allocSize : Nat)
    (st st' : SystemState)
    (hOk : UntypedStage authority untypedId childId newObj allocSize st st') :
    isIrqNodeObjId InterruptLineSet.capacity childId = false := by
  obtain ⟨_, _, _, _, _, ⟨_, hN, _⟩, _⟩ := hOk
  exact hN

/-- WS-F2: **the stage as its constituent steps.**  WS-ZA ZA5.4 part 13: the
carve is at the authority capability's free index, and its last step advances
that index in the authority's slot; part 14: that index rounded up to the
carve's boundary (`alignedCarveIndex`); part 41: the index the carve starts
from is `retypeFreeIndex` (0 through a capability with no derivation child). -/
theorem untypedStage_ok_decompose
    (st st' : SystemState)
    (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject)
    (allocSize : Nat)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    ∃ ut ut' cap stLookup stUt offset stCh,
      st.objects[untypedId]? = some (.untyped ut) ∧
      (ut.isDevice = false ∨ newObj.objectType.deviceBackable = true) ∧
      ¬(allocSize < objectTypeAllocSize newObj.objectType) ∧
      cspaceLookupSlot authority st = .ok (cap, stLookup) ∧
      lifecycleRetypeAuthority cap untypedId = true ∧
      ut.allocate (alignedCarveIndex newObj.objectType allocSize ut
        (retypeFreeIndex st authority cap)) childId allocSize = some (ut', offset) ∧
      storeObject untypedId (.untyped ut') stLookup = .ok ((), stUt) ∧
      storeObject childId newObj stUt = .ok ((), stCh) ∧
      st' = setCapFreeIndex stCh authority
        (alignedCarveIndex newObj.objectType allocSize ut (retypeFreeIndex st authority cap) +
          allocSize) := by
  obtain ⟨cap, ut, hLk, hUt, hA, -, rfl⟩ := hStep
  obtain ⟨hDev, _, hSize, hAuth, _, hCan⟩ := untypedStageAdmitted_parts hA
  have hLkS : cspaceLookupSlot authority st = .ok (cap, st) := by
    unfold cspaceLookupSlot; rw [hLk]
  exact ⟨ut, _, cap, st, _, _, _, hUt, hDev, hSize, hLkS, hAuth,
    UntypedObject.allocate_eq_allocated ut _ childId allocSize hCan,
    storeObject_eq_storedState _ _ _, storeObject_eq_storedState _ _ _, rfl⟩

/-- AN4-G.4 (LIF-M04): **retype atomicity under sequential semantics.**
The carve's untyped stage performs three mutations back-to-back: the
child's record in the parent (`storeObject untypedId (.untyped ut')`), the
fresh-object store (`storeObject childId newObj`) that materialises the child,
and the advance of the authority capability's free index
(`setCapFreeIndex`). In Lean's deterministic evaluation, these steps
collapse into a single indivisible transition from caller's perspective — there
is no observable intermediate state between them, so the three stores are
atomic at the model layer.

This witness discharges the "retype atomicity" obligation at the
sequential semantic level. On real hardware (SMP / preemption-capable
AArch64) the same atomicity must be re-established by a critical section
around the carve; the obligation is tracked for AN9-D (HAL
bracket) and AN12-B (SMP inventory confirmation — recorded as a post-1.0
hardening candidate; registered in `docs/REGISTERED_DEBT.md`
(Registered debt index, C.1)). -/
theorem untypedStage_atomicity_under_sequential_semantics
    (st st' : SystemState)
    (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject)
    (allocSize : Nat)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    -- Atomicity witness: between the pre-state `st` and the post-state
    -- `st'`, there is exactly one observable transition — even though the
    -- implementation performs the record, the child store and the index
    -- advance as three sequential stores. The intermediate state `stUt` is
    -- existentially bound and never visible to the caller. The
    -- `storeObject childId newObj stUt = .ok ((), st')` conjunct witnesses
    -- that `stUt → st'` is the final child-store step; the fact that
    -- `stUt` is reachable from `st` via the record is recorded
    -- by the decomposition theorem invoked internally. -/
    ∃ stUt stCh idx, storeObject childId newObj stUt = .ok ((), stCh) ∧
      st' = setCapFreeIndex stCh authority idx := by
  obtain ⟨_, _, _, _, stUt, _, stCh, _, _, _, _, _, _, _, hStoreChild, hIdx⟩ :=
    untypedStage_ok_decompose st st' authority untypedId childId newObj allocSize hStep
  exact ⟨stUt, stCh, _, hStoreChild, hIdx⟩

/-- WS-ZA ZA5.4 part 41: **a successful carve passed the reset's refusal** — the
authority slot has a derivation child, or the untyped records no carved object.
So a carve from 0 (`retypeFreeIndex` through a childless slot) is made over an
untyped that records nothing. -/
theorem untypedStage_ok_resetAdmitted
    (st st' : SystemState) (authority : CSpaceAddr) (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject) (allocSize : Nat)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    ∃ ut, st.objects[untypedId]? = some (.untyped ut) ∧
      retypeResetAdmitted st authority ut = true := by
  obtain ⟨_, ut, _, hUt, hA, _, _⟩ := hStep
  exact ⟨ut, hUt, (untypedStageAdmitted_parts hA).2.2.2.2.1⟩

/- Local lifecycle transition helper lemmas (M4-A step 4).
These theorems keep preservation scripts focused on invariant obligations rather than
repeating transition case analysis. -/

theorem cspaceLookupSlot_ok_state_eq
    (st : SystemState)
    (addr : CSpaceAddr)
    (cap : Capability)
    (st' : SystemState)
    (hLookup : cspaceLookupSlot addr st = .ok (cap, st')) :
    st' = st := by
  unfold cspaceLookupSlot at hLookup
  cases hCap : SystemState.lookupSlotCap st addr with
  | none =>
      -- AN10-residual (R1): destructure on the typed helper.
      cases hCN : st.getCNode? addr.cnode with
      | none => simp [hCap, hCN] at hLookup
      | some _ => simp [hCap, hCN] at hLookup
  | some cap' =>
      simp [hCap] at hLookup
      exact hLookup.2.symm




/-- WS-ZA ZA5.4 part 13: **the carve's untyped stage as three stores**
from the state it was handed — the untyped's record, the child, and the
authority's CNode with the capability holding its advanced free index — for the
proofs that carry an invariant store by store.  The authority's CNode is the one
the lookup read, untouched by the first two stores (an untyped and a fresh id
are not it). -/
theorem untypedStage_ok_stores
    (st st' : SystemState)
    (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId)
    (newObj : KernelObject)
    (allocSize : Nat)
    (hObjInv : st.objects.invExt)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    ∃ ut ut' cap stUt offset stCh cn,
      st.objects[untypedId]? = some (.untyped ut) ∧
      (ut.isDevice = false ∨ newObj.objectType.deviceBackable = true) ∧
      ¬(allocSize < objectTypeAllocSize newObj.objectType) ∧
      cspaceLookupSlot authority st = .ok (cap, st) ∧
      lifecycleRetypeAuthority cap untypedId = true ∧
      ut.allocate (alignedCarveIndex newObj.objectType allocSize ut
        (retypeFreeIndex st authority cap)) childId allocSize = some (ut', offset) ∧
      st.objects[authority.cnode]? = some (.cnode cn) ∧
      cn.lookup authority.slot = some cap ∧
      authority.cnode ≠ untypedId ∧ authority.cnode ≠ childId ∧
      storeObject untypedId (.untyped ut') st = .ok ((), stUt) ∧
      storeObject childId newObj stUt = .ok ((), stCh) ∧
      stCh.objects[authority.cnode]? = some (.cnode cn) ∧
      storeObject authority.cnode
        (.cnode (cn.insert authority.slot (cap.withFreeIndex
          (alignedCarveIndex newObj.objectType allocSize ut (retypeFreeIndex st authority cap) +
            allocSize)))) stCh
        = .ok ((), st') := by
  have hFresh := untypedStage_childId_fresh authority untypedId childId newObj allocSize
    st st' hStep
  obtain ⟨ut, ut', cap, stL, stUt, offset, stCh, hObj, hDev, hSz, hLk, hAuth, hAlloc, hU, hC,
    rfl⟩ := untypedStage_ok_decompose st st' authority untypedId childId newObj allocSize hStep
  have hStL : stL = st := cspaceLookupSlot_ok_state_eq st authority cap stL hLk
  subst hStL
  have hL : SystemState.lookupSlotCap stL authority = some cap := by
    unfold cspaceLookupSlot at hLk
    cases hq : SystemState.lookupSlotCap stL authority with
    | none => rw [hq] at hLk; exfalso; revert hLk; dsimp only; split <;> simp
    | some c =>
      rw [hq] at hLk
      simp only [Except.ok.injEq, Prod.mk.injEq] at hLk
      rw [hLk.1]
  unfold SystemState.lookupSlotCap SystemState.lookupCNode at hL
  cases hO : stL.objects[authority.cnode]? with
  | none => rw [hO] at hL; cases hL
  | some o =>
    rw [hO] at hL
    cases o with
    | cnode cn =>
      have hNeU : authority.cnode ≠ untypedId := by
        intro h; rw [h, hObj] at hO; cases hO
      have hNeC : authority.cnode ≠ childId := by
        intro h; rw [← h, hO] at hFresh; cases hFresh
      have hInvU := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hU
      have hOCh : stCh.objects[authority.cnode]? = some (.cnode cn) := by
        rw [storeObject_objects_ne _ _ _ _ _ hNeC hInvU hC,
          storeObject_objects_ne _ _ _ _ _ hNeU hObjInv hU, hO]
      refine ⟨ut, ut', cap, stUt, offset, stCh, cn, hObj, hDev, hSz, hLk, hAuth, hAlloc, rfl, hL,
        hNeU, hNeC, hU, hC, hOCh, ?_⟩
      rw [← CNode.setFreeIndex_of_lookup hL]
      exact setCapFreeIndex_eq_storeObject hOCh
    | _ => cases hL

-- ============================================================================
-- WS-BP BP7.1 (`v0.36.5`): the untyped carve that mints frames
-- ============================================================================

/-- **WS-BP BP7.1: the frame an untyped's next page would be.**

The page at free index `idx` — `regionBase + idx`, the invoked capability's
index (`Capability.freeIndex`) — carrying the untyped's own device flag.  One definition, read by the carve that
creates the frame and by every statement about which memory it names, so the
two cannot describe different pages.  seL4's `Untyped_Retype` places a frame at
the untyped's free pointer the same way; a device untyped yields a device frame,
which is how a driver is handed MMIO.  Inlined, so a caller that reads only the
page's base or kind builds no frame record (WS-ZA ZA5.4). -/
@[inline] def untypedNextFrame (ut : UntypedObject) (idx : Nat) : FrameObject :=
  { base := SeLe4n.PAddr.ofNat (ut.regionBase.toNat + idx)
    isDevice := ut.isDevice }

/-- **WS-BP BP7.1: the capability a carve hands back for a frame.**  Read,
write and grant — the rights a frame capability's holder can exercise (map
readable, map writable, hand the frame on).  `.retype` is absent because a
frame is not retyped; its memory returns to its untyped once its last
capability is deleted, and the next carve through the then childless untyped
capability resets it (`retypeFreeIndex`). -/
def frameCapability (frameId : SeLe4n.ObjId) : Capability :=
  { target := .object frameId
    rights := AccessRightSet.ofList [.read, .write, .grant] }

/-- **WS-BP BP7.1: the memory write a carve performs.**  A RAM frame's page is
zeroed before any capability to it exists, so the memory a thread is handed
reveals nothing that was there before — firmware scratch, boot data, a previous
owner.  A **device** frame is not touched: its page is MMIO, where a store is a
command to a device rather than a scrub. -/
def carveZeroFrame (st : SystemState) (frame : FrameObject) : SystemState :=
  if frame.isDevice then st
  else { st with
          machine := SeLe4n.zeroMemoryRange st.machine frame.base SeLe4n.pageBytes
          -- WS-BP BP7.2: the same scrub, owed to physical memory.
          physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained
            (SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage frame.base)
          physicalWritesDrained := false }

/-- **WS-BP BP7.1 slice 4 (`v0.36.8`): the size bounds of a carved untyped**, as
a power of two.  The lower bound is one page, the primitive's own
`objectTypeAllocSize .untyped` minimum: a child is placed on a multiple of its
own size (`requiresSizeAlignment .untyped`), so a child of a page or more is on
a page, and every frame carved from it can be.  The upper bound is seL4's
`seL4_MaxUntypedBits` on AArch64 (`47`), which no physical region on the first
hardware target approaches; above it the size is not a region any carve could
satisfy, and a caller asking for one is refused at the decode rather than by the
region check. -/
def minUntypedSizeBits : Nat := 12
def maxUntypedSizeBits : Nat := 47

/-- **WS-BP BP7.1 slice 4 (`v0.36.8`): the child untyped a carve of `2 ^ sizeBits`
bytes would be.**

The region at free index `idx` — `[regionBase + idx,
regionBase + idx + 2 ^ sizeBits)` — of the parent's memory kind, with its
**parent stamped** (`parent := some parentId`) and nothing carved from it yet.
The stamp is what the carve's AN6-C.2 contract asks every caller
carving an `.untyped` child to perform, and what the transitive
`untypedAncestorRegionsDisjoint` walk reads.  The carve is the only way a
live state acquires a child untyped, so this is the only child untyped a live
state can hold.  One definition, read by the carve and by every statement
about which memory the child owns. -/
def untypedNextChild (ut : UntypedObject) (idx : Nat) (parentId : SeLe4n.ObjId)
    (sizeBits : Nat) : UntypedObject :=
  { regionBase := SeLe4n.PAddr.ofNat (ut.regionBase.toNat + idx)
    regionSize := 2 ^ sizeBits
    isDevice := ut.isDevice
    parent := some parentId }

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **WS-BP BP7.1 slice 4: the capability a carve hands back for a child
untyped.**  Read, write and retype — the rights the boot hands the root task for
its own untypeds (`rpi5RootTaskUntypeds`), so a carved untyped is exactly as
usable as a boot one.  Carving from the child asks no right of this
capability (`lifecycleRetypeAuthority` asks only that it name the untyped, as
seL4's `decodeUntypedInvocation` asks none). -/
def untypedCapability (untypedId : SeLe4n.ObjId) : Capability :=
  { target := .object untypedId
    rights := AccessRightSet.ofList [.read, .write, .retype] }

/-- **WS-ZA ZA5.4 part 14: the capability a carve hands back for a kernel
object** — seL4's `seL4_AllRights` (read, write, grant and grant-reply), the
rights `createNewObjects` gives every capability it makes.  `.retype` is not a
right in seL4 and here authorises only an invocation of an untyped, so a kernel
object's capability does not carry it. -/
def kernelObjectRights : AccessRightSet := AccessRightSet.ofList [.read, .write, .grant, .grantReply]

/-- The capability a carve hands back for a kernel object it made: the object,
with `kernelObjectRights`. -/
def kernelObjectCapability (childId : SeLe4n.ObjId) : Capability :=
  { target := .object childId, rights := kernelObjectRights }

/-- seL4's AArch64 CNode slot size, `seL4_SlotBits`: a CNode of `r` radix bits is
`2 ^ (r + cnodeSlotBits)` bytes. -/
def cnodeSlotBits : Nat := 5

/-- The CNode radix a carve accepts: at least one bit (seL4 refuses a
zero-size CNode), and small enough that the CNode is no larger than the largest
untyped (`maxUntypedSizeBits`). -/
def minCNodeRadixBits : Nat := 1
def maxCNodeRadixBits : Nat := maxUntypedSizeBits - cnodeSlotBits

/-- The largest radix the carve accepts is within the CSpace depth bound, so a
CNode request the decode builds carries its bound (`CarveRequest.cnode`). -/
theorem maxCNodeRadixBits_le_maxCSpaceDepth : maxCNodeRadixBits ≤ maxCSpaceDepth := by decide

/-- The scheduling-context sizes a carve accepts, as powers of two: from seL4's
`seL4_MinSchedContextBits` (7) to the largest untyped. -/
def minSchedContextSizeBits : Nat := 7

/-- **WS-ZA ZA5.4 part 14: the thread a carve makes** — seL4's `createObject`
for `seL4_TCBObject`: inactive, at priority 0 with maximum controlled priority 0,
in the creating core's current domain (`ksCurDomain`) and with the creating
core as its affinity (`getCurrentCPUIndex`), no fault handler, no bound
notification, no scheduling context, and all three space slots empty
(`tcbCTable`, `tcbVTable` and `tcbBuffer` hold null capabilities).  Its identity is the id it
is stored at. -/
def carvedTcb (childId : SeLe4n.ObjId) (domain : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) : TCB :=
  { tid := SeLe4n.ThreadId.ofObjId childId
    priority := SeLe4n.Priority.ofNat 0
    maxControlledPriority := SeLe4n.Priority.ofNat 0
    domain := domain
    cpuAffinity := some core
    ipcBuffer := SeLe4n.VAddr.ofNat 0
    spaceSpare := Squash.mk carvedTcbSpareCells }

/-- **WS-ZA ZA5.4 part 14: the CNode a carve makes** — `2 ^ radixBits` empty
slots, no guard, resolving exactly its radix bits: the CNode seL4's
`createObject` makes for `seL4_CapTableObject`, whose capability carries guard
size 0. -/
def carvedCNode (radixBits : Nat) : CNode :=
  CNode.ofSlots radixBits []

/-- **WS-BP BP7.1 slice 4 (`v0.36.8`), every kind since WS-ZA ZA5.4 part 14:
what a carve can make.**

The four kinds an untyped's memory backs *as memory*: a frame (one page a thread
maps), a child untyped (a sub-region it carves from in turn), and — since slice 4b
(`v0.36.10`) and `v0.36.12` — a VSpace root and an intermediate page table, each
one page of translation table.  Since part 14 also every kernel object, as
seL4's `Untyped_Retype` makes them (decided by Adam, 2026-10-21: "carve every
kind"): a thread, an endpoint, a notification, a CNode of a chosen radix, a
reply and a scheduling context of a chosen size, each of seL4's size
(`CarveRequest.size`) and on a multiple of it (`requiresSizeAlignment`).  A
request is built only by the syscall arm's decode (`carveRequestOf?`), which
bounds the sizes the caller names and supplies what the creating core decides;
every other guard — authority, capacity, fresh id, device rule, alignment,
region — is the carve primitive's. -/
inductive CarveRequest where
  | frame
  | untyped (sizeBits : Nat)
  /-- **WS-BP BP7.1 slice 4b (`v0.36.10`)**: a VSpace root — one page, its
      top-level translation table.  WS-SX SX53.2 part 4: carved unassigned
      (`ASID.invalid`), as seL4's `Untyped_Retype` makes a VSpace object with no
      ASID; it is given one by `ARM_ASIDPool_Assign`. -/
  | vspaceRoot
  /-- **WS-BP BP7.1 (`v0.36.12`)**: an intermediate translation table — one page,
      installed into an address space by `.pageTableMap`. -/
  | pageTable
  /-- **WS-ZA ZA5.4 part 14**: a thread (`carvedTcb`), in the domain of the
      core that carves it and with that core as its affinity. -/
  | tcb (domain : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)
  /-- An endpoint with both queues empty. -/
  | endpoint
  /-- A notification, idle, with no waiter and no pending badge. -/
  | notification
  /-- A CNode of `2 ^ radixBits` empty slots (`carvedCNode`).  WS-ZA ZA5.4
      part 17: the request carries the proof that its radix is within
      `maxCSpaceDepth`, so a carved CNode is depth-consistent by construction;
      the proof is erased, so the constructor holds the radix alone. -/
  | cnode (radixBits : Nat) (bounded : radixBits ≤ maxCSpaceDepth)
  /-- A reply with no caller and no stack link. -/
  | reply
  /-- A scheduling context of `2 ^ sizeBits` bytes, with no budget and no
      bound thread. -/
  | schedContext (sizeBits : Nat)
  /-- **WS-SX SX53.2 part 8**: an ASID pool for pool-table slot `slot`, its
      binding array fresh with every entry empty — the object seL4's
      `ARM_ASIDControl_MakePool` makes of a 4 KiB untyped.  Only the MakePool
      asks for one (`asidControlMakePool`); the retype decode makes none. -/
  | asidPool (slot : Nat)
  deriving Repr, DecidableEq

/-- **WS-BP BP7.1 (`v0.36.12`): the page table a carve makes** — installed
nowhere, on the page at the free index, the same page
`untypedNextFrame` names.  WS-ZA ZA5.4: with its own slot cell
(`PageTableObject.slotCell`), built from the page's address so that it is the
table's own and not the default's shared constant: the cell is part of the
table's memory, carved with it, and its first install writes over it. -/
def untypedNextPageTable (ut : UntypedObject) (idx : Nat) : PageTableObject :=
  { base := (untypedNextFrame ut idx).base
    slotCell := Squash.mk [⟨0, 0, SeLe4n.ObjId.ofNat (untypedNextFrame ut idx).base.toNat⟩] }

/-- **WS-BP BP7.1 (`v0.36.12`): the capability a carve hands back for a page
table.**  Read and write — `.pageTableMap` and `.pageTableUnmap` ask `.write`.
`.retype` is absent: a table's page returns to its untyped through the reset. -/
def pageTableCapability (tableId : SeLe4n.ObjId) : Capability :=
  { target := .object tableId
    rights := AccessRightSet.ofList [.read, .write] }

/-- **WS-BP BP7.1 slice 4b (`v0.36.10`): the VSpace root a carve makes** — no
mappings, and its **table base the page at the
untyped's free index**, the same page `untypedNextFrame` names, so the root owns
exactly one page its untyped owned.  seL4's VSpace object is that page.
WS-SX SX53.2 part 4: the root is unassigned (`ASID.invalid`), as seL4 carves a
VSpace object; `ARM_ASIDPool_Assign` gives it an ASID. -/
def untypedNextVSpaceRoot (ut : UntypedObject) (idx : Nat) : VSpaceRoot :=
  { asid := SeLe4n.ASID.invalid, mappings := {}, tableBase := some (untypedNextFrame ut idx).base }

/-- **WS-BP BP7.1 slice 4b: the capability a carve hands back for a VSpace
root.**  Read and write — the rights `.vspaceMap` and `.vspaceUnmap` ask of an
address-space capability.  `.retype` is absent: a root's page returns to its
untyped through the reset. -/
def vspaceRootCapability (rootId : SeLe4n.ObjId) : Capability :=
  { target := .object rootId
    rights := AccessRightSet.ofList [.read, .write] }

/-- The type of the object a request carves, read without building it
(`CarveRequest.object_objectType`).  WS-ZA ZA5.4. -/
def CarveRequest.objectType : CarveRequest → KernelObjectType
  | .frame => .frame
  | .untyped _ => .untyped
  | .vspaceRoot => .vspaceRoot
  | .pageTable => .pageTable
  | .tcb _ _ => .tcb
  | .endpoint => .endpoint
  | .notification => .notification
  | .cnode _ _ => .cnode
  | .reply => .reply
  | .schedContext _ => .schedContext
  | .asidPool _ => .asidPool

/-- The object a request carves out of `ut` (stored at `untypedId`) at free
index `idx`, to be stored at `childId`.  A kernel object carries the id it is
stored at as its own identity (`KernelObject.embeddedIdentityMatches`). -/
noncomputable def CarveRequest.object (untypedId childId : SeLe4n.ObjId) (ut : UntypedObject) (idx : Nat) :
    CarveRequest → KernelObject
  | .frame => .frame (untypedNextFrame ut idx)
  | .untyped b => .untyped (untypedNextChild ut idx untypedId b)
  | .vspaceRoot => .vspaceRoot (untypedNextVSpaceRoot ut idx)
  | .pageTable => .pageTable (untypedNextPageTable ut idx)
  | .tcb dom core => .tcb (carvedTcb childId dom core)
  | .endpoint => .endpoint (Endpoint.ofQueues {} {})
  | .notification => .notification ({ state := .idle } : Notification)
  | .cnode r _ => .cnode (carvedCNode r)
  | .reply => .reply (SeLe4n.Kernel.Reply.empty (SeLe4n.ReplyId.ofObjId childId))
  | .schedContext _ =>
      .schedContext (SeLe4n.Kernel.SchedContext.empty (SeLe4n.SchedContextId.ofObjId childId))
  | .asidPool k => .asidPool { slot := k, entries := AsidPoolTable.freshPool asidPoolSize }

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- `CarveRequest.object` as compiled: the endpoint and the notification, built
from constant fields alone, are closed terms the compiler would hold as one
shared static value, so the first in-place write to a carved one (a receive's
queue end, a wait's) would copy it; each is given its own cells where it is
built (`KernelObject.unshareFresh`).  A thread is too: its record is built from
the carve's operands, but its space slots, their links and their spare records
are constants, so the thread's first space set would copy the slot and link
arrays and could not write over a shared record.  A VSpace root is too: its
mapping and epoch tables are the empty table, a constant, so its first map
copied both slot arrays and built its translation's cells; given its own
tables and a spare cell for each of their slots, as the boot gives every root
it stores, no map into it allocates until a table resizes.  Every other kind is
built from the carve's operands, so its cells are already its own. -/
def CarveRequest.objectImpl (untypedId childId : SeLe4n.ObjId) (ut : UntypedObject) (idx : Nat) :
    CarveRequest → KernelObject
  | .frame => .frame (untypedNextFrame ut idx)
  | .untyped b => .untyped (untypedNextChild ut idx untypedId b)
  | .vspaceRoot => (KernelObject.vspaceRoot (untypedNextVSpaceRoot ut idx)).unshareFresh
  | .pageTable => .pageTable (untypedNextPageTable ut idx)
  | .tcb dom core => (KernelObject.tcb (carvedTcb childId dom core)).unshareFresh
  | .endpoint => (KernelObject.endpoint (Endpoint.ofQueues {} {})).unshareFresh
  | .notification =>
      (KernelObject.notification ({ state := .idle } : Notification)).unshareFresh
  | .cnode r _ => .cnode (carvedCNode r)
  | .reply => .reply (SeLe4n.Kernel.Reply.empty (SeLe4n.ReplyId.ofObjId childId))
  | .schedContext _ =>
      .schedContext (SeLe4n.Kernel.SchedContext.empty (SeLe4n.SchedContextId.ofObjId childId))
  | .asidPool k => .asidPool { slot := k, entries := AsidPoolTable.freshPool asidPoolSize }

@[csimp] theorem CarveRequest.object_eq_impl :
    @CarveRequest.object = @CarveRequest.objectImpl := by
  funext untypedId childId ut idx req
  cases req <;> rfl

theorem CarveRequest.object_objectType (untypedId childId : SeLe4n.ObjId) (ut : UntypedObject)
    (idx : Nat) (req : CarveRequest) :
    (req.object untypedId childId ut idx).objectType = req.objectType := by
  cases req <;> rfl

/-- A carved object carries the id it is stored at: the runtime half of the
agreement the boot enforces with `embeddedIdentitiesMatchSlots`. -/
theorem CarveRequest.object_embeddedIdentityMatches (untypedId childId : SeLe4n.ObjId)
    (ut : UntypedObject) (idx : Nat) (req : CarveRequest) :
    (req.object untypedId childId ut idx).embeddedIdentityMatches childId = true := by
  cases req <;> simp [CarveRequest.object, KernelObject.embeddedIdentityMatches, carvedTcb,
    SeLe4n.Kernel.Reply.empty, SeLe4n.Kernel.SchedContext.empty]

/-- The bytes a request takes from the parent's region: a page for the page
kinds, `2 ^ b` for a child untyped, and seL4's `getObjectSize` for a kernel
object (`objectTypeAllocSize` for the fixed-size ones). -/
def CarveRequest.size : CarveRequest → Nat
  | .frame => SeLe4n.pageBytes
  | .untyped b => 2 ^ b
  | .vspaceRoot => SeLe4n.pageBytes
  | .pageTable => SeLe4n.pageBytes
  | .tcb _ _ => objectTypeAllocSize .tcb
  | .endpoint => objectTypeAllocSize .endpoint
  | .notification => objectTypeAllocSize .notification
  | .cnode r _ => 2 ^ (r + cnodeSlotBits)
  | .reply => objectTypeAllocSize .reply
  | .schedContext b => 2 ^ b
  | .asidPool _ => objectTypeAllocSize .asidPool

/-- The rights of the capability a request hands back (`CarveRequest.capability_eq`),
so the capability is written into its slot as fields.  WS-ZA ZA5.4. -/
def CarveRequest.rights : CarveRequest → AccessRightSet
  | .frame => AccessRightSet.ofList [.read, .write, .grant]
  | .untyped _ => AccessRightSet.ofList [.read, .write, .retype]
  | .vspaceRoot => AccessRightSet.ofList [.read, .write]
  | .pageTable => AccessRightSet.ofList [.read, .write]
  | .tcb _ _ => kernelObjectRights
  | .endpoint => kernelObjectRights
  | .notification => kernelObjectRights
  | .cnode _ _ => kernelObjectRights
  | .reply => kernelObjectRights
  | .schedContext _ => kernelObjectRights
  -- WS-SX SX53.2 part 8: the pool capability's `.write` (`Capability.asidPoolOf`).
  | .asidPool _ => AccessRightSet.ofList [.write]

/-- WS-SX SX53.2 part 8, part 9: **the target of the capability a request hands
back**: the carved object, as an object capability, or for a pool as seL4's
`ASIDPoolCap` naming the pool object (`Capability.asidPoolOf`). -/
def CarveRequest.target (childId : SeLe4n.ObjId) : CarveRequest → CapTarget
  | .asidPool _ => .asidPool childId
  | _ => .object childId

/-- The capability a request hands back for the carved object: the memory
kinds' own (`frameCapability`, `untypedCapability`, `vspaceRootCapability`,
`pageTableCapability`) and, for a kernel object, `kernelObjectRights` to it. -/
def CarveRequest.capability (childId : SeLe4n.ObjId) : CarveRequest → Capability
  | .frame => frameCapability childId
  | .untyped _ => untypedCapability childId
  | .vspaceRoot => vspaceRootCapability childId
  | .pageTable => pageTableCapability childId
  | .tcb _ _ => kernelObjectCapability childId
  | .endpoint => kernelObjectCapability childId
  | .notification => kernelObjectCapability childId
  | .cnode _ _ => kernelObjectCapability childId
  | .reply => kernelObjectCapability childId
  | .schedContext _ => kernelObjectCapability childId
  | .asidPool _ => Capability.asidPoolOf childId

theorem CarveRequest.capability_eq (childId : SeLe4n.ObjId) (req : CarveRequest) :
    req.capability childId = { target := req.target childId, rights := req.rights } := by
  cases req <;> rfl

/-- A request's capability names the carved object: as an object capability,
or (a pool) as a pool capability. -/
theorem CarveRequest.target_cases (childId : SeLe4n.ObjId) (req : CarveRequest) :
    req.target childId = .object childId ∨ req.target childId = .asidPool childId := by
  cases req <;> simp [CarveRequest.target]

/-- A request whose capability is a pool capability carves a pool, which is no
untyped. -/
theorem CarveRequest.object_untyped?_of_asidPool (untypedId childId : SeLe4n.ObjId)
    (ut : UntypedObject) (idx : Nat) {req : CarveRequest}
    (h : req.target childId = .asidPool childId) :
    (req.object untypedId childId ut idx).untyped? = none := by
  cases req <;> first | rfl | simp [CarveRequest.target] at h

/-- The memory write a request performs.  A RAM frame's page is zeroed before
any capability to it exists (`carveZeroFrame`).  A child untyped writes nothing:
its memory is handed out only through its own carves, and each frame carve
zeroes its page, so scrubbing here would scrub twice — and a device child's
memory is MMIO, where a store is a command.  Every scrub is also recorded as a
physical write (WS-BP BP7.2), since the model's memory is not the machine's.  A
VSpace root's page is zeroed too
(slice 4b): a zeroed table page is a table of invalid descriptors, so a PE told
to walk it translates nothing — and a device untyped cannot back a root at all
(`KernelObjectType.deviceBackable`), so the page is always RAM. -/
def CarveRequest.scrub (st : SystemState) (ut : UntypedObject) (idx : Nat) :
    CarveRequest → SystemState
  | .frame => carveZeroFrame st (untypedNextFrame ut idx)
  | .untyped _ => st
  -- WS-ZA ZA5.4 part 14: a kernel object is the store's record, never mapped:
  -- no capability names its memory as memory, so nothing a thread can read
  -- is written.  Its memory returns through the reset, and a frame carved
  -- from it later zeroes its own page.
  | .tcb _ _ | .endpoint | .notification | .cnode _ _ | .reply | .schedContext _ => st
  -- WS-SX SX53.2 part 8: a pool too: its array is built fresh, every entry
  -- empty (`AsidPoolTable.freshPool`), which is seL4's `memzero` of the pool.
  | .asidPool _ => st
  | .vspaceRoot =>
      { st with
          machine := SeLe4n.zeroMemoryRange st.machine (untypedNextFrame ut idx).base SeLe4n.pageBytes
          physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained
            (SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage (untypedNextFrame ut idx).base)
          physicalWritesDrained := false }
  -- WS-BP BP7.1 (`v0.36.12`): a table page is zeroed for the root's reason — a
  -- zeroed table holds only invalid descriptors.
  | .pageTable =>
      { st with
          machine := SeLe4n.zeroMemoryRange st.machine (untypedNextFrame ut idx).base SeLe4n.pageBytes
          physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained
            (SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage (untypedNextFrame ut idx).base)
          physicalWritesDrained := false }

/-- WS-ZA ZA5.4 part 14: **the free index a request is carved at**: the index
`idx` the carve starts from (`retypeFreeIndex`, part 41) rounded up to the request's boundary
(`alignedCarveIndex` at the request's kind and size).  The object is built at
it, the scrub zeroes from it, and the untyped stage records the child at it. -/
def CarveRequest.carveIndex (req : CarveRequest) (ut : UntypedObject) (idx : Nat) : Nat :=
  alignedCarveIndex req.objectType req.size ut idx

-- ============================================================================
-- The kernel heap's capacity, checked before a carve writes anything
-- ============================================================================

/-- Bytes of kernel heap a carve may need beyond its own objects: the
transient cells the syscall's commit, return and settlement build around it. -/
def retypeHeapReserveBytes : Nat := 64 * 1024

/-- Bytes of kernel heap a carved fixed-size object takes, over-approximated:
the object's record and cells together with the store's bookkeeping for it —
its object-table, index-set and type-table entries, its index row, the
untyped's child record and the capability written for it.  A frame, a child
untyped, a table page and a VSpace root are records in the store, not the
memory they name, so they take this too. -/
def carvedObjectHeapBytes : Nat := 1024

/-- WS-SX SX53.3 part 3.1: **the kernel heap's page**, the HAL arena's 4 KiB
granule (`lean_heap::PAGE_SIZE`). -/
noncomputable def kernelHeapPageBytes : Nat := 4096

/-- WS-SX SX53.3 part 3.1: **the largest small object the kernel heap serves
from a size class** (`lean_heap::MAX_SMALL_OBJECT_SIZE`, `lean.h`'s
`LEAN_MAX_SMALL_OBJECT_SIZE`). -/
noncomputable def kernelHeapMaxSmallBytes : Nat := 4096

/-- WS-SX SX53.3 part 3.1: **the size quantum of the heap's small classes**
(`lean_heap::OBJECT_SIZE_DELTA`, `LEAN_OBJECT_SIZE_DELTA`). -/
noncomputable def kernelHeapSizeQuantum : Nat := 8

/-- WS-SX SX53.3 part 3.1: **the bytes the kernel heap takes for a request of
`n` bytes**, as `lean_heap::Heap::alloc` serves it: the next multiple of the
quantum when that fits a small class, otherwise a run of whole pages.  The one
place a carve's charge for an object larger than a small class is derived. -/
noncomputable def kernelHeapCellBytes (n : Nat) : Nat :=
  let c := (max n 1 + kernelHeapSizeQuantum - 1) / kernelHeapSizeQuantum * kernelHeapSizeQuantum
  if c ≤ kernelHeapMaxSmallBytes then c
  else (n + kernelHeapPageBytes - 1) / kernelHeapPageBytes * kernelHeapPageBytes

/-- WS-SX SX53.3 part 3.1: **the header of a Lean scalar array**
(`lean_sarray_object`: the object header, its size and its capacity, a word
each), which a `ByteArray`'s heap cell holds before its bytes. -/
noncomputable def scalarArrayHeaderBytes : Nat := 24

/-- WS-SX SX53.3 part 3.1: **the heap a table's entry array takes**
(`PageTableObject.tableEntryBytes`): its header and its bytes, served by the
heap as a run of whole pages (`tableEntriesHeapBytes_eq`: three pages). -/
noncomputable def tableEntriesHeapBytes : Nat :=
  kernelHeapCellBytes (scalarArrayHeaderBytes + tableEntryArrayBytes)

theorem tableEntriesHeapBytes_eq : tableEntriesHeapBytes = 12288 := by
  unfold tableEntriesHeapBytes kernelHeapCellBytes scalarArrayHeaderBytes tableEntryArrayBytes
    kernelHeapSizeQuantum kernelHeapMaxSmallBytes kernelHeapPageBytes tableEntryCount
    tableEntryBytes
  decide

/-- Bytes a carved thread takes, over-approximated: its record, register file,
FP/SIMD context, space slots and their spare records. -/
def carvedTcbHeapBytes : Nat := 8 * 1024

/-- Bytes a carved VSpace root takes, over-approximated: its record and the
store's bookkeeping (`carvedObjectHeapBytes`), its own mapping and epoch tables,
and a spare translation cell and a spare epoch cell for each of their slots
(`KernelObject.unshareFresh`), with the arrays that hold them. -/
def carvedVSpaceRootHeapBytes : Nat := 17408

/-- WS-SX SX53.3 part 3.1: the root's charge is its record and bookkeeping, its
flat tables and their spare cells, and its top-level entry array
(`tableEntriesHeapBytes`); the literal is that sum. -/
theorem carvedVSpaceRootHeapBytes_eq :
    carvedVSpaceRootHeapBytes = carvedObjectHeapBytes + 4 * 1024 + tableEntriesHeapBytes := by
  rw [tableEntriesHeapBytes_eq]; rfl

/-- WS-SX SX53.3 part 3.1: **bytes a carved page table takes**: its record and
the store's bookkeeping (`carvedObjectHeapBytes`) and its entry array
(`tableEntriesHeapBytes`, the heap's run for it). -/
noncomputable def carvedPageTableHeapBytes : Nat := carvedObjectHeapBytes + tableEntriesHeapBytes

theorem carvedPageTableHeapBytes_eq : carvedPageTableHeapBytes = 13312 := by
  unfold carvedPageTableHeapBytes; rw [tableEntriesHeapBytes_eq]; rfl

/-- WS-SX SX53.2 part 8: **bytes a carved ASID pool takes**, over-approximated:
its record and the store's bookkeeping (`carvedObjectHeapBytes`), its pool
record, and its binding array (`AsidPoolTable.freshPool`, a word per entry and
the array's header). -/
def carvedAsidPoolHeapBytes : Nat := carvedObjectHeapBytes + 9 * 1024

/-- Bytes each slot of a carved CNode takes, over-approximated: its cell, its
link and occupancy words and its spare capability record with that record's
`some` cell and target. -/
def cnodeSlotHeapBytes : Nat := 256

/-- Bytes per slot of the object store's array the heap holds while the store
grows, over-approximated: the slot's pointer word, the run of empty slots the
growth appends (`ObjectStore.grow`) and the buffers the append reallocates as it
pushes them, with the array's header. -/
def storeSlotHeapBytes : Nat := 64

/-- **The heap an insert at `id` into the object store `t` takes for its
growth**: the grown array, `grownCapacity` slots, when the write does not fit
the store as it is (`ObjectStore.fits`: the id past the capacity, or no free
slot left after it), and nothing otherwise. -/
def storeInsertGrowHeapBytes (t : SeLe4n.Model.ObjectStore) (id : SeLe4n.ObjId) : Nat :=
  if t.fits id then 0 else t.grownCapacity id * storeSlotHeapBytes

/-- WS-UC UC3: **a boot-sized store's insert takes no growth heap**: on a store
at least the boot capacity, holding at most `maxObjects` objects, an insert at
an id below `maxObjects` (what every id a deployed boot stores is,
`SystemState.objectIndexBounded`, and every id a window draws,
`idPoolsPlaced.windowObjId_lt`) fits, so the growth term is 0. -/
theorem storeInsertGrowHeapBytes_objects_eq_zero {st : SystemState} (hP : st.tablesPresized)
    (hS : st.objects.size ≤ SeLe4n.Model.maxObjects) {id : SeLe4n.ObjId}
    (hId : id.toNat < SeLe4n.Model.maxObjects) : storeInsertGrowHeapBytes st.objects id = 0 := by
  unfold storeInsertGrowHeapBytes
  have := hP.objectsBootSized
  unfold SeLe4n.Model.bootTableCapacity at this; unfold SeLe4n.Model.maxObjects at hS hId
  cases hF : st.objects.fits id with
  | true => rfl
  | false =>
    have := SeLe4n.Model.ObjectStore.capacity_le_of_fits_eq_false hF
    exact absurd this (by simp only [SeLe4n.ObjId.toNat] at hId; omega)

/-- The bytes of kernel heap the object a request carves takes: a CNode's
scale with its slot count, every other kind's are fixed. -/
def CarveRequest.objectHeapBytes : CarveRequest → Nat
  | .tcb _ _ => carvedTcbHeapBytes
  | .cnode r _ => carvedObjectHeapBytes + cnodeSlotHeapBytes * 2 ^ r
  | .vspaceRoot => carvedVSpaceRootHeapBytes
  -- `carvedPageTableHeapBytes`, as a literal (`objectHeapBytes_pageTable`)
  | .pageTable => 13312
  | .asidPool _ => carvedAsidPoolHeapBytes
  | _ => carvedObjectHeapBytes

/-- A page table's charge is `carvedPageTableHeapBytes`, its record and its
entry array's heap run. -/
theorem CarveRequest.objectHeapBytes_pageTable :
    CarveRequest.pageTable.objectHeapBytes = carvedPageTableHeapBytes :=
  carvedPageTableHeapBytes_eq.symm

/-- **What a carve needs of the kernel heap**, over-approximated: the reserve,
the carved object, and the grown object store, when the store's insert at the
child's id `childId` would grow it.  WS-SX SX53.2 part 4: a carved VSpace root is unassigned, so its
store inserts nothing into the ASID table.  WS-UC UC2: the index set and the type table are ghost state, so
no insert into them allocates. -/
def CarveRequest.heapBytes (st : SystemState) (req : CarveRequest) (childId : SeLe4n.ObjId) :
    Nat :=
  retypeHeapReserveBytes + req.objectHeapBytes
    + storeInsertGrowHeapBytes st.objects childId

/-- **Can the kernel heap hold what the carve makes?**  The request's bytes
(`CarveRequest.heapBytes`) against the heap's free bytes the syscall entry
read (`MachineState.kernelHeapFreeBytes`).  A carve the heap cannot hold is
refused before any write, as seL4's `Untyped_Retype` answers
`seL4_NotEnoughMemory`: the Lean runtime cannot recover from a failed
allocation (`lean_heap::heap_halt`), so a carve that ran out of heap would
halt the system instead of answering its caller. -/
def CarveRequest.heapAdmitted (st : SystemState) (req : CarveRequest) (childId : SeLe4n.ObjId) :
    Bool :=
  decide (req.heapBytes st childId ≤ st.machine.kernelHeapFreeBytes)

/-- WS-ZA ZA5.4: **every refusal of `untypedRetypeObject`**, read from the state
it is handed: the kernel heap's capacity for what the carve makes
(`CarveRequest.heapAdmitted`), the untyped capability in `src` naming an
untyped, the destination slot, and the carve's checks.  Admission is their
conjunction; which refusal a refused carve answers is
`untypedRetypeRefusalWith`'s order, where the heap comes last. -/
@[inline] def untypedRetypeAdmittedAt (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (req : CarveRequest) : Bool :=
  req.heapAdmitted st childId &&
  match SystemState.lookupSlotCap st src with
  | some utCap =>
    match utCap.target with
    | .object untypedId =>
      match st.getUntyped? untypedId with
      | some ut =>
        cspaceDstAdmitted dst st &&
        untypedStageAdmitted st src.cnode src.slot utCap untypedId childId req.objectType
          req.size ut
      | none => false
    | _ => false
  | none => false

/-- WS-ZA ZA5.4: **`untypedRetypeObject`'s writes**: the carve, the scrub, the
capability written into the destination slot, and its derivation edge. -/
def untypedRetypePerformAt (src dst : CSpaceAddr) (childId : SeLe4n.ObjId)
    (req : CarveRequest) (st : SystemState) : SystemState :=
  match SystemState.lookupSlotCap st src with
  | some utCap =>
    match utCap.target with
    | .object untypedId =>
      match st.getUntyped? untypedId with
      | some ut =>
        let idx := req.carveIndex ut (retypeFreeIndex st src utCap)
        let st1 := untypedStageWrites src idx untypedId childId
          (req.object untypedId childId ut idx) req.size ut st
        ((req.scrub st1 ut idx).storeCNodeWith dst.cnode
          (·.insert dst.slot (req.capability childId))).cdtAddChild src dst .retype
      | none => st
    | _ => st
  | none => st

/-- `cspaceDstRefusal`, inlined, so its caller reads the destination's two
words and builds no slot reference. -/
@[inline] def untypedRetypeDstRefusal (dst : CSpaceAddr) (st : SystemState) :
    Except KernelError Unit :=
  match st.getCNode? dst.cnode with
  | some cn =>
      if !cn.slotAddressable dst.slot then .error (.invalidArgument 0)
      else
        match cn.lookup dst.slot with
        | some _ => .error .targetSlotOccupied
        | none => .ok ()
  | none => .error .objectNotFound

theorem untypedRetypeDstRefusal_eq (dst : CSpaceAddr) (st : SystemState) :
    untypedRetypeDstRefusal dst st = cspaceDstRefusal dst st := rfl

/-- **The bytes an untyped has left for a retype** through the capability
`utCap` in slot `src`: its region past the free index the carve starts from
(`retypeFreeIndex`) — seL4's `memoryLeft`, the payload of
`seL4_NotEnoughMemory`.  It is the one owner of that payload: the
region-exhausted refusal and the heap refusal of the carve and of the window
all answer it, so a refusal tells its caller only what the caller's own
untyped holds, never the kernel heap's free bytes, which every security label
shares and the information-flow projection omits. -/
@[inline] def untypedMemoryLeft (st : SystemState) (src : CSpaceAddr)
    (utCap : Capability) (ut : UntypedObject) : UInt64 :=
  (ut.regionSize - retypeFreeIndex st src utCap).toUInt64

/-- **The refusal `untypedRetypeObject` answers**, read from the checks'
results in the specification's order, without building the request or
running the carve: the issuing slot's, the destination's, the untyped stage's,
then the heap's (`heapOk`) last, as the window asks it
(`untypedRetypeWindowRefusalWith`) and as seL4's `decodeUntypedInvocation`
checks the capability before the memory.  Every result is a word or a shared
constant.  A heap refusal answers the issuing untyped's own bytes left
(`untypedMemoryLeft`), never the heap's free bytes.  An admitted carve has no refusal, and reads
`illegalState` here (`untypedRetypeObject_refused` holds only for a refused
one). -/
@[inline] def untypedRetypeRefusalWith (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (heapOk : Bool) (ty : KernelObjectType)
    (size : Nat) : KernelError :=
  match SystemState.lookupSlotCap st src with
  | none =>
    match st.getCNode? src.cnode with
    | some _ => .invalidCapability 0
    | none => .objectNotFound
  | some utCap =>
    match utCap.target with
    | .object untypedId =>
      match st.getUntyped? untypedId with
      | none => .untypedTypeMismatch
      | some ut =>
        match untypedRetypeDstRefusal dst st with
        | .error e => e
        | .ok () =>
          if ut.isDevice && !ty.deviceBackable then .untypedDeviceRestriction
          else if !objectIdInAddressSpace st.machine childId then .addressOutOfBounds
          else if size < objectTypeAllocSize ty then .untypedAllocSizeTooSmall
          else if !retypeResetAdmitted st src ut then .revocationRequired
          else if !ut.canAllocate (alignedCarveIndex ty size ut (retypeFreeIndex st src utCap)) size then
            .untypedRegionExhausted (untypedMemoryLeft st src utCap ut)
          else if !heapOk then .untypedRegionExhausted (untypedMemoryLeft st src utCap ut)
          else .illegalState
    | _ => .invalidCapability 0

/-- **WS-BP BP7.1 (`v0.36.5`, generalized at slice 4, `v0.36.8`): carve one object
out of an untyped the caller holds — seL4's `Untyped_Retype`.**

`src` is the slot of the untyped capability the syscall was invoked on, `childId`
the object id the carved object takes, `dst` the empty slot its capability goes
to, and `req` what is carved — a frame, or a child untyped of `2 ^ b` bytes.
The kernel heap must also hold what the carve makes
(`CarveRequest.heapAdmitted`; `untypedRegionExhausted` with the untyped's own
bytes left otherwise, seL4's `seL4_NotEnoughMemory`), asked after every other
check.  Four steps, and every refusal commits nothing:

1. **The carve** is the untyped stage (`untypedStageAdmitted`, `untypedStageWrites`) at `req.object untypedId childId ut idx` and
   `req.size` bytes, where `idx` is the index the carve starts from
   (`retypeFreeIndex`: the invoked capability's free index while its slot has a
   derivation child, and 0 otherwise, as seL4's `decodeUntypedInvocation`
   resets a capability with no child) rounded up — so the
   authority check (`lifecycleRetypeAuthority`: the capability names this untyped;
   seL4's `decodeUntypedInvocation` asks no right of it), the capacity check, the
   device rule (a device untyped backs memory-backed kinds only), page alignment,
   the minimum size, the reset's refusal of an untyped that still records a
   carved object, and the advance of the capability's free index in its slot
   are the primitive's own, not a second copy.  The carved object's base is the
   rounded index before the advance, which is the offset `allocate` records for the
   child.
2. **The scrub** (`req.scrub`): a RAM frame's page is zeroed; a child untyped is
   not written.
3. **The capability**: `req.capability childId` is written into `dst`, which
   must be an empty slot its CNode can address — `cspaceInsertSlot`'s refusals
   (`cspaceDstRefusal`), asked of the state the retype was handed, before the
   carve writes anything, as seL4's `decodeUntypedInvocation` checks the
   destination slots before `invokeUntyped` (WS-ZA ZA5.4: every check precedes
   every write, so the writes are made in place).
4. **The derivation**: the new capability is recorded as a CDT child of the
   untyped capability (`DerivationOp.retype`), so revoking the untyped
   capability reaches it — the edge every other install path records.

This is the only path that creates an object on a live state, of every kind:
the boot refuses configured frames and requires every boot untyped pristine,
so every object a live transition creates was carved from an untyped by a
holder of a capability to it.

*Tombstone:* `untypedRetypeFrame` (`v0.36.5`–`v0.36.7`) was this operation at
`req = .frame`; it is deleted rather than kept beside the general carve. -/
def untypedRetypeObject (src : CSpaceAddr) (childId : SeLe4n.ObjId)
    (dst : CSpaceAddr) (req : CarveRequest) : Kernel Unit :=
  fun st =>
    if untypedRetypeAdmittedAt st src dst childId req then
      .ok ((), untypedRetypePerformAt src dst childId req st)
    else
      .error (untypedRetypeRefusalWith st src dst childId (req.heapAdmitted st childId)
        req.objectType req.size)

/-- WS-ZA ZA5.4: **an admitted carve is its writes.** -/
theorem untypedRetypeObject_of_admitted {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st : SystemState}
    (hA : untypedRetypeAdmittedAt st src dst childId req = true) :
    untypedRetypeObject src childId dst req st =
      .ok ((), untypedRetypePerformAt src dst childId req st) := by
  unfold untypedRetypeObject; rw [if_pos hA]

/-- **A refused carve answers `untypedRetypeRefusalWith`**, and writes
nothing: the compiled dispatch answers it without decoding the invocation
again. -/
theorem untypedRetypeObject_refused {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st : SystemState}
    (hA : untypedRetypeAdmittedAt st src dst childId req = false) :
    untypedRetypeObject src childId dst req st =
      .error (untypedRetypeRefusalWith st src dst childId (req.heapAdmitted st childId)
        req.objectType req.size) := by
  unfold untypedRetypeObject; rw [if_neg (by rw [hA]; decide)]

/-- **A carve through a capability that names no untyped is refused with
`untypedTypeMismatch`**, whatever the kernel heap holds —
the guarantee `retypeFromUntyped_error_typeMismatch` gave the retired
transition, restated over the carve. -/
theorem untypedRetypeObject_refused_typeMismatch {src dst : CSpaceAddr}
    {childId untypedId : SeLe4n.ObjId} {req : CarveRequest} {st : SystemState}
    {cap : Capability}
    (hLk : SystemState.lookupSlotCap st src = some cap)
    (hTgt : cap.target = .object untypedId)
    (hNotUt : st.getUntyped? untypedId = none) :
    untypedRetypeObject src childId dst req st = .error .untypedTypeMismatch := by
  rw [untypedRetypeObject_refused (by simp [untypedRetypeAdmittedAt, hLk, hTgt, hNotUt])]
  simp [untypedRetypeRefusalWith, hLk, hTgt, hNotUt]

/-- **A carve whose size is below its kind's allocation size is refused with
`untypedAllocSizeTooSmall`**, once every earlier check passes and whatever the
kernel heap holds — the guarantee
`retypeFromUntyped_error_allocSizeTooSmall` gave the retired transition,
restated over the carve. -/
theorem untypedRetypeObject_refused_allocSizeTooSmall {src dst : CSpaceAddr}
    {childId untypedId : SeLe4n.ObjId} {req : CarveRequest} {st : SystemState}
    {cap : Capability} {ut : UntypedObject}
    (hLk : SystemState.lookupSlotCap st src = some cap)
    (hTgt : cap.target = .object untypedId)
    (hUt : st.getUntyped? untypedId = some ut)
    (hDst : untypedRetypeDstRefusal dst st = .ok ())
    (hDev : (ut.isDevice && !req.objectType.deviceBackable) = false)
    (hExt : objectIdInAddressSpace st.machine childId = true)
    (hSmall : req.size < objectTypeAllocSize req.objectType) :
    untypedRetypeObject src childId dst req st = .error .untypedAllocSizeTooSmall := by
  rw [untypedRetypeObject_refused (by
    simp [untypedRetypeAdmittedAt, untypedStageAdmitted, hLk, hTgt, hUt, hSmall])]
  simp [untypedRetypeRefusalWith, hLk, hTgt, hUt, hDst, hDev, hExt, hSmall]

/-- **A carve the untyped's free region cannot hold is refused with
`untypedRegionExhausted`**, carrying the bytes left past the authority's free
index, once every earlier check passes and whatever the kernel heap holds —
the guarantee
`retypeFromUntyped_error_regionExhausted` gave the retired transition,
restated over the carve. -/
theorem untypedRetypeObject_refused_regionExhausted {src dst : CSpaceAddr}
    {childId untypedId : SeLe4n.ObjId} {req : CarveRequest} {st : SystemState}
    {cap : Capability} {ut : UntypedObject}
    (hLk : SystemState.lookupSlotCap st src = some cap)
    (hTgt : cap.target = .object untypedId)
    (hUt : st.getUntyped? untypedId = some ut)
    (hDst : untypedRetypeDstRefusal dst st = .ok ())
    (hDev : (ut.isDevice && !req.objectType.deviceBackable) = false)
    (hExt : objectIdInAddressSpace st.machine childId = true)
    (hSize : ¬ req.size < objectTypeAllocSize req.objectType)
    (hReset : retypeResetAdmitted st src ut = true)
    (hFull : ut.canAllocate (alignedCarveIndex req.objectType req.size ut
      (retypeFreeIndex st src cap)) req.size = false) :
    untypedRetypeObject src childId dst req st =
      .error (.untypedRegionExhausted (untypedMemoryLeft st src cap ut)) := by
  rw [untypedRetypeObject_refused (by
    simp [untypedRetypeAdmittedAt, untypedStageAdmitted, hLk, hTgt, hUt, hFull])]
  simp [untypedRetypeRefusalWith, hLk, hTgt, hUt, hDst, hDev, hExt, hSize, hReset,
    hFull]

theorem objectTypeAllocSize_pos (ty : KernelObjectType) : 0 < objectTypeAllocSize ty := by
  cases ty <;> simp [objectTypeAllocSize, SeLe4n.pageBytes]

/-- **WS-BP BP7.1; WS-ZA ZA5.4 part 14**: a successful carve is made on its
boundary — a page for the page kinds, a multiple of its own size for a kernel
object — at the authority capability's free index rounded up
(`alignedCarveIndex`), as seL4's `alignUp(freeRef, objectSize)`.  It is what
makes the base of a carved frame a page a descriptor can name. -/
theorem untypedStage_ok_aligned
    (st st' : SystemState) (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId) (newObj : KernelObject) (allocSize : Nat)
    (ut : UntypedObject) (cap : Capability)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    carveBaseAligned newObj.objectType allocSize ut
      (alignedCarveIndex newObj.objectType allocSize ut (retypeFreeIndex st authority cap)) = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hSz, _⟩ :=
    untypedStage_ok_decompose st st' authority untypedId childId newObj allocSize hStep
  have hPos := objectTypeAllocSize_pos newObj.objectType
  exact carveBaseAligned_alignedCarveIndex _ _ _ _ (fun _ => by omega)

theorem untypedStage_ok_pageAligned
    (st st' : SystemState) (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId) (newObj : KernelObject) (allocSize : Nat)
    (ut : UntypedObject) (cap : Capability)
    (hReq : requiresPageAlignment newObj.objectType = true)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    allocationBasePageAligned ut
      (alignedCarveIndex newObj.objectType allocSize ut (retypeFreeIndex st authority cap)) = true := by
  rw [← carveBaseAligned_of_page hReq allocSize]
  exact untypedStage_ok_aligned st st' authority untypedId childId newObj allocSize ut cap
    hStep

/-- **WS-ZA ZA5.4 part 14**: a successful carve of a kernel kind is based on a
multiple of the carve's size — seL4's placement of every object — at the
capability's index rounded up, never below it. -/
theorem untypedStage_ok_sizeAligned
    (st st' : SystemState) (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId) (newObj : KernelObject) (allocSize : Nat)
    (ut : UntypedObject) (cap : Capability)
    (hReq : requiresSizeAlignment newObj.objectType = true)
    (hStep : UntypedStage authority untypedId childId newObj allocSize st st') :
    (ut.regionBase.toNat + alignedCarveIndex newObj.objectType allocSize ut (retypeFreeIndex st authority cap))
        % allocSize = 0 ∧
      (retypeFreeIndex st authority cap) ≤ alignedCarveIndex newObj.objectType allocSize ut (retypeFreeIndex st authority cap) := by
  have h := untypedStage_ok_aligned st st' authority untypedId childId newObj allocSize ut cap
    hStep
  have hNp : requiresPageAlignment newObj.objectType = false := by
    revert hReq; cases newObj.objectType <;> simp [requiresSizeAlignment, requiresPageAlignment]
  exact ⟨by simpa [carveBaseAligned, hNp, hReq] using h, le_alignedCarveIndex _ _ _ _⟩


/-- **WS-BP BP7.1 slice 4**: a request's scrub moves no object... -/
@[simp] theorem CarveRequest.scrub_objects (st : SystemState) (ut : UntypedObject) (idx : Nat)
    (req : CarveRequest) : (req.scrub st ut idx).objects = st.objects := by
  cases req <;> simp only [CarveRequest.scrub, carveZeroFrame] <;> (try split) <;> rfl

/-- ...and none of the bookkeeping ghosts. -/
theorem CarveRequest.scrub_ghostsKept (st : SystemState) (ut : UntypedObject) (idx : Nat)
    (req : CarveRequest) : SystemState.ghostsKept (req.scrub st ut idx) st := by
  cases req <;> simp only [CarveRequest.scrub, carveZeroFrame] <;> (try split) <;>
    exact ⟨rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, fun h => ⟨h, fun _ => rfl⟩⟩

/-- ...and no scheduler state. -/
@[simp] theorem CarveRequest.scrub_scheduler (st : SystemState) (ut : UntypedObject) (idx : Nat)
    (req : CarveRequest) : (req.scrub st ut idx).scheduler = st.scheduler := by
  cases req <;> simp only [CarveRequest.scrub, carveZeroFrame] <;> (try split) <;> rfl

/-- ...and no core's resident thread: the scrub writes memory alone. -/
@[simp] theorem CarveRequest.scrub_residentCode (st : SystemState) (ut : UntypedObject) (idx : Nat)
    (req : CarveRequest) :
    (req.scrub st ut idx).machine.residentCode = st.machine.residentCode := by
  cases req <;> simp only [CarveRequest.scrub, carveZeroFrame] <;> (try split) <;> rfl

/-- **WS-ZA ZA5.4: what a successful carve writes** — `untypedRetypeObject`
read back on the state it was handed: the destination admitted there, the
carve, and the capability written into the destination slot over the scrubbed
state (`storeCNodeWith`), then its derivation edge.  Needs no invariant, so the
in-place form is proven equal to it unconditionally. -/
theorem untypedRetypeObject_ok_writes
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (req : CarveRequest)
    (st st' : SystemState)
    (hIdFresh : carveIdFresh st src childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    ∃ (utCap : Capability) (untypedId : SeLe4n.ObjId) (ut : UntypedObject)
      (st1 : SystemState),
      cspaceLookupSlot src st = .ok (utCap, st) ∧
      utCap.target = .object untypedId ∧
      st.getUntyped? untypedId = some ut ∧
      cspaceDstAdmitted dst st = true ∧
      UntypedStage src untypedId childId (req.object untypedId childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))) req.size st st1 ∧
      st' = ((req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).storeCNodeWith dst.cnode
        (·.insert dst.slot (req.capability childId))).cdtAddChild src dst .retype := by
  unfold untypedRetypeObject at hStep
  split at hStep
  · next hA =>
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
    subst hStep
    unfold untypedRetypeAdmittedAt at hA
    simp only [Bool.and_eq_true] at hA
    obtain ⟨_, hRest⟩ := hA
    cases hL : SystemState.lookupSlotCap st src with
    | none => rw [hL] at hRest; cases hRest
    | some utCap =>
      rw [hL] at hRest
      dsimp only at hRest
      cases hT : utCap.target with
      | object untypedId =>
        rw [hT] at hRest
        dsimp only at hRest
        cases hU : st.getUntyped? untypedId with
        | none => rw [hU] at hRest; cases hRest
        | some ut =>
          rw [hU] at hRest
          simp only [Bool.and_eq_true] at hRest
          obtain ⟨hD, hR⟩ := hRest
          have hUt : st.getObject? untypedId = some (.untyped ut) :=
            (SystemState.getUntyped?_eq_some_iff st untypedId ut).mp hU
          have hLkS : cspaceLookupSlot src st = .ok (utCap, st) := by
            unfold cspaceLookupSlot; rw [hL]
          refine ⟨utCap, untypedId, ut, untypedStageWrites src
            (req.carveIndex ut (retypeFreeIndex st src utCap)) untypedId childId
            (req.object untypedId childId ut (req.carveIndex ut (retypeFreeIndex st src utCap)))
            req.size ut st, hLkS, hT, hU, hD,
            ⟨utCap, ut, hL, hUt, by rw [CarveRequest.object_objectType]; exact hR, hIdFresh, ?_⟩, ?_⟩
          · rw [CarveRequest.object_objectType]; rfl
          · unfold untypedRetypePerformAt
            simp only [hL, hT, hU]
      | _ => rw [hT] at hRest; cases hRest
  · cases hStep

/-- **WS-BP BP7.1: what a successful carve consists of** — the four steps of
`untypedRetypeObject`, read back.  The capability lookup returns the state it
was given, so every later step runs from `st` itself.  One owner for the case
analysis, so the invariant proofs that consume a carve read these equations
rather than re-running the operation's `match`.  The destination checked
before the carve is still admitted after it — the carve writes the untyped and
a fresh id, neither of them a CNode — so the write is `cspaceInsertSlot`'s. -/
theorem untypedRetypeObject_ok_decompose
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (req : CarveRequest)
    (st st' : SystemState) (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st src childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    ∃ (utCap : Capability) (untypedId : SeLe4n.ObjId) (ut : UntypedObject)
      (st1 st2 : SystemState),
      cspaceLookupSlot src st = .ok (utCap, st) ∧
      utCap.target = .object untypedId ∧
      st.getUntyped? untypedId = some ut ∧
      UntypedStage src untypedId childId (req.object untypedId childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))) req.size st st1 ∧
      cspaceInsertSlot dst (req.capability childId) (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap)))
        = .ok ((), st2) ∧
      st' = st2.cdtAddChild src dst .retype := by
  obtain ⟨utCap, untypedId, ut, st1, hLk, hTgt, hUt, hD, hRt, rfl⟩ :=
    untypedRetypeObject_ok_writes src dst childId req st st' hIdFresh hStep
  have hFresh := untypedStage_childId_fresh src untypedId childId _ _ st st1 hRt
  obtain ⟨_, _, _, stL, stUt, _, stCh, _, _, _, hLkR, _, _, hStUt, hStCh, hIdx⟩ :=
    untypedStage_ok_decompose st st1 src untypedId childId _ _ hRt
  rw [cspaceLookupSlot_ok_state_eq st src _ stL hLkR] at hStUt
  have hObjU : st.objects[untypedId]? = some (.untyped ut) :=
    (SystemState.getUntyped?_eq_some_iff st untypedId ut).mp hUt
  have hInvUt := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hStUt
  have hInvCh := storeObject_preserves_objects_invExt _ _ _ _ hInvUt hStCh
  have hDCh : cspaceDstAdmitted dst stCh = true := by
    unfold cspaceDstAdmitted at hD ⊢
    cases hC : st.getCNode? dst.cnode with
    | none => rw [hC] at hD; cases hD
    | some cn =>
      have hObjC : st.objects[dst.cnode]? = some (.cnode cn) :=
        (SystemState.getCNode?_eq_some_iff st dst.cnode cn).mp hC
      have hNeU : dst.cnode ≠ untypedId := by
        intro h; rw [h, hObjU] at hObjC; cases hObjC
      have hNeC : dst.cnode ≠ childId := by
        intro h; rw [h] at hObjC; rw [hObjC] at hFresh; cases hFresh
      have hC1 : stCh.getCNode? dst.cnode = some cn := by
        rw [SystemState.getCNode?_eq_some_iff,
          storeObject_objects_ne _ _ _ _ _ hNeC hInvUt hStCh,
          storeObject_objects_ne _ _ _ _ _ hNeU hObjInv hStUt, hObjC]
      rw [hC] at hD; rw [hC1]; exact hD
  have hD1 : cspaceDstAdmitted dst st1 = true := by
    rw [hIdx]; exact setCapFreeIndex_preserves_dstAdmitted hInvCh hDCh
  have hD' : cspaceDstAdmitted dst (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))) = true := by
    have hG : (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).getCNode? dst.cnode = st1.getCNode? dst.cnode := by
      unfold SystemState.getCNode?; rw [CarveRequest.scrub_objects]
    unfold cspaceDstAdmitted at hD1 ⊢; rw [hG]; exact hD1
  exact ⟨utCap, untypedId, ut, st1, _, hLk, hTgt, hUt, hRt,
    cspaceInsertSlot_of_admitted hD' _, rfl⟩

/-- **A successful carve fit the kernel heap**: the request's bytes were within
the heap's free bytes the entry read (`CarveRequest.heapAdmitted`). -/
theorem untypedRetypeObject_ok_heapAdmitted
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (req : CarveRequest)
    (st st' : SystemState)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    req.heapAdmitted st childId = true := by
  unfold untypedRetypeObject at hStep
  split at hStep
  · next hA =>
    unfold untypedRetypeAdmittedAt at hA
    simp only [Bool.and_eq_true] at hA
    exact hA.1
  · cases hStep

/-- **A carve's refusal reads the kernel heap's free bytes only through its
admission bit** `heapOk`: two states that differ only in the heap's free bytes
answer the same refusal for the same bit, so the count itself never reaches the
caller.  What remains is the one bit, refused by the heap or not (CC-9,
`acceptedCovertChannel_heapAdmission`). -/
theorem untypedRetypeRefusalWith_heapFree (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (heapOk : Bool) (ty : KernelObjectType) (size free : Nat) :
    untypedRetypeRefusalWith
        { st with machine := { st.machine with kernelHeapFreeBytes := free } }
        src dst childId heapOk ty size =
      untypedRetypeRefusalWith st src dst childId heapOk ty size := rfl

/-- **A carve the kernel heap cannot hold is refused last**, with
`untypedRegionExhausted` (seL4's `seL4_NotEnoughMemory`), once every other
check passes: the issuing capability names an untyped, the destination is an
empty addressable slot, and the device, address, size, reset and region checks
admit the carve — as the window asks the heap after every other check, and as
seL4's `decodeUntypedInvocation` checks the capability before the memory.  The
payload is the untyped's own bytes left (`untypedMemoryLeft`, seL4's
`memoryLeft`), never the kernel heap's free bytes, which every security label
shares. -/
theorem untypedRetypeObject_heapRefused {src dst : CSpaceAddr}
    {childId untypedId : SeLe4n.ObjId} {req : CarveRequest} {st : SystemState}
    {cap : Capability} {ut : UntypedObject}
    (hLk : SystemState.lookupSlotCap st src = some cap)
    (hTgt : cap.target = .object untypedId)
    (hUt : st.getUntyped? untypedId = some ut)
    (hDst : untypedRetypeDstRefusal dst st = .ok ())
    (hDev : (ut.isDevice && !req.objectType.deviceBackable) = false)
    (hExt : objectIdInAddressSpace st.machine childId = true)
    (hSize : ¬ req.size < objectTypeAllocSize req.objectType)
    (hReset : retypeResetAdmitted st src ut = true)
    (hRoom : ut.canAllocate (alignedCarveIndex req.objectType req.size ut
      (retypeFreeIndex st src cap)) req.size = true)
    (hHeap : req.heapAdmitted st childId = false) :
    untypedRetypeObject src childId dst req st =
      .error (.untypedRegionExhausted (untypedMemoryLeft st src cap ut)) := by
  rw [untypedRetypeObject_refused (by simp [untypedRetypeAdmittedAt, hHeap])]
  simp [untypedRetypeRefusalWith, hLk, hTgt, hUt, hDst, hDev, hExt, hSize, hReset, hRoom,
    hHeap]

/-- **The heap refusal leaves the state as it was**: answered in the state the
carve was handed (`RefusalCarrying.ofKernel`, the form the dispatcher answers
its caller from), so no object, slot, derivation edge or memory changed. -/
theorem untypedRetypeObject_heapRefused_stateUnchanged {src dst : CSpaceAddr}
    {childId untypedId : SeLe4n.ObjId} {req : CarveRequest} {st : SystemState}
    {cap : Capability} {ut : UntypedObject}
    (hLk : SystemState.lookupSlotCap st src = some cap)
    (hTgt : cap.target = .object untypedId)
    (hUt : st.getUntyped? untypedId = some ut)
    (hDst : untypedRetypeDstRefusal dst st = .ok ())
    (hDev : (ut.isDevice && !req.objectType.deviceBackable) = false)
    (hExt : objectIdInAddressSpace st.machine childId = true)
    (hSize : ¬ req.size < objectTypeAllocSize req.objectType)
    (hReset : retypeResetAdmitted st src ut = true)
    (hRoom : ut.canAllocate (alignedCarveIndex req.objectType req.size ut
      (retypeFreeIndex st src cap)) req.size = true)
    (hHeap : req.heapAdmitted st childId = false) :
    RefusalCarrying.ofKernel (untypedRetypeObject src childId dst req) st =
      .error (.untypedRegionExhausted (untypedMemoryLeft st src cap ut), st) := by
  unfold RefusalCarrying.ofKernel
  rw [untypedRetypeObject_heapRefused hLk hTgt hUt hDst hDev hExt hSize hReset hRoom hHeap]

/-- **Two heap refusals that differ only in the heap's free bytes answer the
same**: whenever the carve is refused by the heap in both states, its refusal
agrees — whatever else the states hold, so no check before the heap's reads
the count either. -/
theorem untypedRetypeObject_heapRefused_heapFree
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (req : CarveRequest)
    (st : SystemState) (free : Nat) (hHeap : req.heapAdmitted st childId = false)
    (hHeap' : req.heapAdmitted
      { st with machine := { st.machine with kernelHeapFreeBytes := free } } childId = false) :
    untypedRetypeObject src childId dst req
        { st with machine := { st.machine with kernelHeapFreeBytes := free } } =
      untypedRetypeObject src childId dst req st := by
  have hA : ∀ s : SystemState, req.heapAdmitted s childId = false →
      untypedRetypeAdmittedAt s src dst childId req = false := by
    intro s h; unfold untypedRetypeAdmittedAt; simp only [h, Bool.false_and]
  rw [untypedRetypeObject_refused (hA _ hHeap'), untypedRetypeObject_refused (hA _ hHeap),
    hHeap', hHeap]
  exact congrArg Except.error
    (untypedRetypeRefusalWith_heapFree st src dst childId false req.objectType req.size free)

/-- **WS-BP BP7.1: the carved frame's page is inside its untyped, on a page
boundary, and of its untyped's memory kind.**  The whole of what "memory is
authority" asks of a carve: the frame names one page the untyped owned
(`[regionBase, regionBase + regionSize)`), a descriptor can name it, and a
device untyped cannot be turned into RAM or the reverse. -/
theorem untypedNextFrame_of_retype_ok
    (st st' : SystemState) (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId) (ut : UntypedObject) (cap : Capability)
    (hObj : st.objects[untypedId]? = some (.untyped ut))
    (hLk : cspaceLookupSlot authority st = .ok (cap, st))
    (hStep : UntypedStage authority untypedId childId
      (.frame (untypedNextFrame ut (alignedCarveIndex .frame SeLe4n.pageBytes ut (retypeFreeIndex st authority cap)))) SeLe4n.pageBytes st st') :
    ut.regionBase.toNat ≤ (untypedNextFrame ut (alignedCarveIndex .frame SeLe4n.pageBytes ut (retypeFreeIndex st authority cap))).base.toNat ∧
    (untypedNextFrame ut (alignedCarveIndex .frame SeLe4n.pageBytes ut (retypeFreeIndex st authority cap))).base.toNat + SeLe4n.pageBytes ≤
      ut.regionBase.toNat + ut.regionSize ∧
    (untypedNextFrame ut (alignedCarveIndex .frame SeLe4n.pageBytes ut (retypeFreeIndex st authority cap))).wellFormed ∧
    (untypedNextFrame ut (alignedCarveIndex .frame SeLe4n.pageBytes ut (retypeFreeIndex st authority cap))).isDevice = ut.isDevice := by
  obtain ⟨ut₀, ut', cap₀, _, _, offset, _, hObj₀, _, _, hLk₀, _, hAlloc, _, _, _⟩ :=
    untypedStage_ok_decompose st st' authority untypedId childId _ _ hStep
  rw [hObj] at hObj₀
  have hEq : ut₀ = ut := by cases hObj₀; rfl
  subst hEq
  rw [hLk] at hLk₀
  have hEqC : cap₀ = cap := by cases hLk₀; rfl
  subst hEqC
  have hAligned := untypedStage_ok_pageAligned st st' authority untypedId childId
    _ _ ut₀ cap₀ rfl hStep
  have hCan := ((UntypedObject.allocate_some_iff ut₀ _ childId _ _).mp hAlloc).1
  simp only [KernelObject.objectType] at hCan hAligned
  simp only [UntypedObject.canAllocate, Bool.and_eq_true, decide_eq_true_eq] at hCan
  simp only [allocationBasePageAligned, beq_iff_eq] at hAligned
  refine ⟨?_, ?_, ?_, rfl⟩
  · show ut₀.regionBase.toNat ≤ ut₀.regionBase.toNat + (alignedCarveIndex .frame SeLe4n.pageBytes ut₀ (retypeFreeIndex st authority cap₀))
    omega
  · show ut₀.regionBase.toNat + (alignedCarveIndex .frame SeLe4n.pageBytes ut₀ (retypeFreeIndex st authority cap₀)) + SeLe4n.pageBytes ≤ _
    omega
  · show (ut₀.regionBase.toNat + (alignedCarveIndex .frame SeLe4n.pageBytes ut₀ (retypeFreeIndex st authority cap₀))) % SeLe4n.pageBytes = 0
    simpa [SeLe4n.pageBytes] using hAligned


/-- **WS-BP BP7.1 slice 4b (`v0.36.10`): a carved VSpace root's table page is
inside its untyped, on a page boundary, and RAM.**  The root counterpart of
`untypedNextFrame_of_retype_ok`: the page a PE will be told to walk is one page
the untyped owned, a descriptor base can name it, and it is never MMIO — a
device untyped cannot back a root (`KernelObjectType.deviceBackable`). -/
theorem untypedNextVSpaceRoot_of_retype_ok
    (st st' : SystemState) (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId) (ut : UntypedObject) (cap : Capability)
    (hObj : st.objects[untypedId]? = some (.untyped ut))
    (hLk : cspaceLookupSlot authority st = .ok (cap, st))
    (hStep : UntypedStage authority untypedId childId
      (.vspaceRoot (untypedNextVSpaceRoot ut (alignedCarveIndex .vspaceRoot SeLe4n.pageBytes ut (retypeFreeIndex st authority cap)))) SeLe4n.pageBytes st st') :
    (untypedNextVSpaceRoot ut (alignedCarveIndex .vspaceRoot SeLe4n.pageBytes ut (retypeFreeIndex st authority cap))).tableBase =
      some (untypedNextFrame ut (alignedCarveIndex .vspaceRoot SeLe4n.pageBytes ut (retypeFreeIndex st authority cap))).base ∧
    ut.regionBase.toNat ≤ (untypedNextFrame ut (alignedCarveIndex .vspaceRoot SeLe4n.pageBytes ut (retypeFreeIndex st authority cap))).base.toNat ∧
    (untypedNextFrame ut (alignedCarveIndex .vspaceRoot SeLe4n.pageBytes ut (retypeFreeIndex st authority cap))).base.toNat + SeLe4n.pageBytes ≤
      ut.regionBase.toNat + ut.regionSize ∧
    (untypedNextFrame ut (alignedCarveIndex .vspaceRoot SeLe4n.pageBytes ut (retypeFreeIndex st authority cap))).base.toNat % SeLe4n.pageBytes = 0 ∧
    ut.isDevice = false := by
  obtain ⟨ut₀, ut', cap₀, _, _, offset, _, hObj₀, hDev, _, hLk₀, _, hAlloc, _, _, _⟩ :=
    untypedStage_ok_decompose st st' authority untypedId childId _ _ hStep
  rw [hObj] at hObj₀
  have hEq : ut₀ = ut := by cases hObj₀; rfl
  subst hEq
  rw [hLk] at hLk₀
  have hEqC : cap₀ = cap := by cases hLk₀; rfl
  subst hEqC
  have hAligned := untypedStage_ok_pageAligned st st' authority untypedId childId
    _ _ ut₀ cap₀ rfl hStep
  have hCan := ((UntypedObject.allocate_some_iff ut₀ _ childId _ _).mp hAlloc).1
  simp only [KernelObject.objectType] at hCan hAligned
  simp only [UntypedObject.canAllocate, Bool.and_eq_true, decide_eq_true_eq] at hCan
  simp only [allocationBasePageAligned, beq_iff_eq] at hAligned
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · show ut₀.regionBase.toNat ≤ ut₀.regionBase.toNat + (alignedCarveIndex .vspaceRoot SeLe4n.pageBytes ut₀ (retypeFreeIndex st authority cap₀))
    omega
  · show ut₀.regionBase.toNat + (alignedCarveIndex .vspaceRoot SeLe4n.pageBytes ut₀ (retypeFreeIndex st authority cap₀)) + SeLe4n.pageBytes ≤ _
    omega
  · show (ut₀.regionBase.toNat + (alignedCarveIndex .vspaceRoot SeLe4n.pageBytes ut₀ (retypeFreeIndex st authority cap₀))) % SeLe4n.pageBytes = 0
    simpa [SeLe4n.pageBytes] using hAligned
  · rcases hDev with h | h
    · exact h
    · simp [KernelObject.objectType, KernelObjectType.deviceBackable] at h

/-- **WS-BP BP7.1**: the scrub moves no object. -/
@[simp] theorem carveZeroFrame_objects (st : SystemState) (frame : FrameObject) :
    (carveZeroFrame st frame).objects = st.objects := by
  unfold carveZeroFrame; split <;> rfl

/-- **WS-BP BP7.1**: ...and no scheduler state. -/
@[simp] theorem carveZeroFrame_scheduler (st : SystemState) (frame : FrameObject) :
    (carveZeroFrame st frame).scheduler = st.scheduler := by
  unfold carveZeroFrame; split <;> rfl

/-- **WS-BP BP7.1**: ...and every other field but `machine` and the physical-write
ledger (WS-BP BP7.2) — the record is the input with the machine's memory
rewritten and the scrub recorded, or the input itself. -/
theorem carveZeroFrame_eq (st : SystemState) (frame : FrameObject) :
    carveZeroFrame st frame =
      { st with machine := (carveZeroFrame st frame).machine
                physicalWrites := (carveZeroFrame st frame).physicalWrites
                physicalWritesDrained := (carveZeroFrame st frame).physicalWritesDrained } := by
  unfold carveZeroFrame; split <;> rfl

/-- **WS-BP BP7.1**: a RAM frame's page is zero after the scrub. -/
theorem carveZeroFrame_zeroed (st : SystemState) (frame : FrameObject)
    (hRam : frame.isDevice = false) :
    SeLe4n.memoryZeroed (carveZeroFrame st frame).machine frame.base SeLe4n.pageBytes := by
  unfold carveZeroFrame
  simp only [hRam, Bool.false_eq_true, ↓reduceIte]
  exact SeLe4n.zeroMemoryRange_establishes_memoryZeroed st.machine _ _

/-- **WS-BP post-landing audit (`v0.36.32`)**: the scrub of a RAM frame records
exactly one physical write, the zeroing of the frame's own page — the write
whose `PhysicalWrite.icacheMaintenance` is the frame's clean-to-PoU
(`carveZeroFrame_discharges_carveScrub_obligation`). -/
theorem carveZeroFrame_pendingPhysicalWrites (st : SystemState) (frame : FrameObject)
    (hRam : frame.isDevice = false) :
    (carveZeroFrame st frame).pendingPhysicalWrites =
      st.pendingPhysicalWrites ++
        [SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage frame.base] := by
  unfold carveZeroFrame
  simp only [hRam, Bool.false_eq_true, ↓reduceIte, SystemState.pendingPhysicalWrites,
    SeLe4n.Kernel.Architecture.PhysicalWriteLedger.toList_pushAfter]

/-- **WS-BP post-landing audit (`v0.36.32`)**: a device frame's scrub records
nothing — its page is MMIO, where a store is a command — so it owes no
maintenance either. -/
theorem carveZeroFrame_device (st : SystemState) (frame : FrameObject)
    (hDev : frame.isDevice = true) : carveZeroFrame st frame = st := by
  unfold carveZeroFrame
  simp only [hDev, ↓reduceIte]

/-- **WS-BP BP7.1 slice 4: the carved child untyped's region is inside its
parent, on a multiple of its own size `2 ^ b` and so on a page boundary, of its
parent's memory kind, with its parent stamped and nothing carved from it.**  The child-untyped counterpart of
`untypedNextFrame_of_retype_ok`. -/
theorem untypedNextChild_of_retype_ok
    (st st' : SystemState) (authority : CSpaceAddr)
    (untypedId childId : SeLe4n.ObjId) (ut : UntypedObject) (cap : Capability) (b : Nat)
    (hObj : st.objects[untypedId]? = some (.untyped ut))
    (hLk : cspaceLookupSlot authority st = .ok (cap, st))
    (hStep : UntypedStage authority untypedId childId
      (.untyped (untypedNextChild ut (alignedCarveIndex .untyped (2 ^ b) ut (retypeFreeIndex st authority cap)) untypedId b)) (2 ^ b) st st') :
    ut.regionBase.toNat ≤ (untypedNextChild ut (alignedCarveIndex .untyped (2 ^ b) ut (retypeFreeIndex st authority cap)) untypedId b).regionBase.toNat ∧
    (untypedNextChild ut (alignedCarveIndex .untyped (2 ^ b) ut (retypeFreeIndex st authority cap)) untypedId b).regionBase.toNat +
        (untypedNextChild ut (alignedCarveIndex .untyped (2 ^ b) ut (retypeFreeIndex st authority cap)) untypedId b).regionSize ≤
      ut.regionBase.toNat + ut.regionSize ∧
    (untypedNextChild ut (alignedCarveIndex .untyped (2 ^ b) ut (retypeFreeIndex st authority cap)) untypedId b).regionBase.toNat % 2 ^ b = 0 ∧
    (untypedNextChild ut (alignedCarveIndex .untyped (2 ^ b) ut (retypeFreeIndex st authority cap)) untypedId b).regionBase.toNat % SeLe4n.pageBytes = 0 ∧
    (untypedNextChild ut (alignedCarveIndex .untyped (2 ^ b) ut (retypeFreeIndex st authority cap)) untypedId b).isDevice = ut.isDevice ∧
    (untypedNextChild ut (alignedCarveIndex .untyped (2 ^ b) ut (retypeFreeIndex st authority cap)) untypedId b).parent = some untypedId ∧
    (untypedNextChild ut (alignedCarveIndex .untyped (2 ^ b) ut (retypeFreeIndex st authority cap)) untypedId b).children = [] := by
  obtain ⟨ut₀, ut', cap₀, _, _, offset, _, hObj₀, _, hSz, hLk₀, _, hAlloc, _, _, _⟩ :=
    untypedStage_ok_decompose st st' authority untypedId childId _ _ hStep
  rw [hObj] at hObj₀
  have hEq : ut₀ = ut := by cases hObj₀; rfl
  subst hEq
  rw [hLk] at hLk₀
  have hEqC : cap₀ = cap := by cases hLk₀; rfl
  subst hEqC
  have hAligned := (untypedStage_ok_sizeAligned st st' authority untypedId childId
    _ _ ut₀ cap₀ rfl hStep).1
  have hCan := ((UntypedObject.allocate_some_iff ut₀ _ childId _ _).mp hAlloc).1
  simp only [KernelObject.objectType] at hCan hAligned hSz
  simp only [UntypedObject.canAllocate, Bool.and_eq_true, decide_eq_true_eq] at hCan
  simp only [objectTypeAllocSize] at hSz
  -- The size is at least a page (`objectTypeAllocSize .untyped`), so `b ≥ 12`
  -- and a multiple of `2 ^ b` is a multiple of a page.
  have hb : 12 ≤ b := by
    apply Classical.byContradiction
    intro hlt
    have : 2 ^ b < 2 ^ 12 := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hPage : SeLe4n.pageBytes ∣ 2 ^ b := by
    have h := Nat.pow_dvd_pow 2 hb
    simpa [SeLe4n.pageBytes] using h
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · show ut₀.regionBase.toNat ≤ ut₀.regionBase.toNat + (alignedCarveIndex .untyped (2 ^ b) ut₀ (retypeFreeIndex st authority cap₀))
    omega
  · show ut₀.regionBase.toNat + (alignedCarveIndex .untyped (2 ^ b) ut₀ (retypeFreeIndex st authority cap₀)) + 2 ^ b ≤ _
    omega
  · show (ut₀.regionBase.toNat + (alignedCarveIndex .untyped (2 ^ b) ut₀ (retypeFreeIndex st authority cap₀))) % 2 ^ b = 0
    exact hAligned
  · show (ut₀.regionBase.toNat + (alignedCarveIndex .untyped (2 ^ b) ut₀ (retypeFreeIndex st authority cap₀))) % SeLe4n.pageBytes = 0
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hPage (Nat.dvd_of_mod_eq_zero hAligned))

/-- **WS-BP BP7.1: the carve's payoff** — after a successful carve the store holds
the requested object at the child id, carved from the untyped the invoked
capability names, and the destination CNode holds the request's capability at
the destination slot.  With `untypedNextFrame_of_retype_ok` and
`untypedNextChild_of_retype_ok` this is the whole claim: the caller now holds a
capability to memory its untyped owned, and to nothing else. -/
theorem untypedRetypeObject_ok_carved
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (req : CarveRequest)
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st src childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    ∃ (untypedId : SeLe4n.ObjId) (ut : UntypedObject) (utCap : Capability) (st1 : SystemState),
      st.objects[untypedId]? = some (.untyped ut) ∧
      cspaceLookupSlot src st = .ok (utCap, st) ∧
      UntypedStage src untypedId childId (req.object untypedId childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))) req.size st st1 ∧
      ((∀ cn, req.object untypedId childId ut (req.carveIndex ut (retypeFreeIndex st src utCap)) ≠ .cnode cn) →
        (∀ t, req.object untypedId childId ut (req.carveIndex ut (retypeFreeIndex st src utCap)) ≠ .tcb t) →
        st'.objects[childId]? = some (req.object untypedId childId ut (req.carveIndex ut (retypeFreeIndex st src utCap)))) ∧
      (st'.objects[childId]?).map KernelObject.withoutLinks =
        some (req.object untypedId childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))).withoutLinks ∧
      ∃ cn cn' : CNode, st'.objects[dst.cnode]? = some (.cnode cn') ∧
        cn'.withoutLinks = (cn.insert dst.slot (req.capability childId)).withoutLinks := by
  obtain ⟨_, _, _, _, _, _, _, hD, _, _⟩ :=
    untypedRetypeObject_ok_writes src dst childId req st st' hIdFresh hStep
  obtain ⟨utCap, untypedId, ut, st1, st2, hLk, _, hUt, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hObjInv hIdFresh hStep
  have hObj : st.objects[untypedId]? = some (.untyped ut) :=
    (SystemState.getUntyped?_eq_some_iff st untypedId ut).mp hUt
  obtain ⟨_, ut', _, stL, stUt, _, stCh, _, _, _, hLkR, _, _, hStUt, hStCh, hIdx⟩ :=
    untypedStage_ok_decompose st st1 src untypedId childId _ _ hRt
  have hStL : stL = st := cspaceLookupSlot_ok_state_eq st src _ stL hLkR
  rw [hStL] at hStUt
  have hInvUt := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hStUt
  have hInvCh := storeObject_preserves_objects_invExt _ _ _ _ hInvUt hStCh
  have hInv1 : st1.objects.invExt := by
    rw [hIdx]; exact setCapFreeIndex_preserves_objects_invExt hInvCh
  have hAtCh : stCh.objects[childId]? = some (req.object untypedId childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))) :=
    storeObject_objects_eq _ _ _ _ hInvUt hStCh
  have hNeSrc : childId ≠ src.cnode := by
    intro h
    have hFr := untypedStage_childId_fresh src untypedId childId _ _ st st1 hRt
    have hL : (SystemState.lookupSlotCap st src).isSome = true := by
      unfold cspaceLookupSlot at hLk
      cases hq : SystemState.lookupSlotCap st src with
      | none =>
        rw [hq] at hLk
        exfalso; revert hLk; dsimp only; split <;> simp
      | some _ => rfl
    have hC := cnodeInvoked_of_lookupSlotCap hL
    unfold cnodeInvoked SystemState.getCNode? at hC
    rw [← h] at hC
    cases hq : st.objects[childId]? with
    | none => rw [hq] at hC; cases hC
    | some _ => rw [hq] at hFr; cases hFr
  have hAt1 : st1.objects[childId]? = some (req.object untypedId childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))) := by
    rw [hIdx, setCapFreeIndex_objects_ne hInvCh hNeSrc]; exact hAtCh
  have hInvZ : (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).objects.invExt := by
    rw [CarveRequest.scrub_objects]; exact hInv1
  obtain ⟨cn, hCnPre, hCnPost⟩ := cspaceInsertSlot_objects_eq _ _ _ _ hInvZ hIns
  -- The destination CNode existed before the carve, and the child id held
  -- nothing (the child id is fresh, `carveIdFresh`): they are two keys.
  have hNe : childId ≠ dst.cnode := by
    intro h
    have hFr := untypedStage_childId_fresh src untypedId childId _ _ st st1 hRt
    unfold cspaceDstAdmitted SystemState.getCNode? at hD
    rw [← h] at hD
    cases hq : st.objects[childId]? with
    | none => rw [hq] at hD; cases hD
    | some _ => rw [hq] at hFr; cases hFr
  have hAt2 : st2.objects[childId]? = some (req.object untypedId childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))) := by
    rw [cspaceInsertSlot_preserves_objects_ne _ _ _ _ _ hNe hInvZ hIns,
      CarveRequest.scrub_objects]; exact hAt1
  have hR := (SystemState.cdtAddChild_agreeObjects
    (cspaceInsertSlot_preserves_objects_invExt _ _ _ _ hInvZ hIns) src dst .retype).1
  obtain ⟨cn', hC, hw⟩ := hR.cnode_fwd hCnPost
  have hW : ((st2.cdtAddChild src dst .retype).objects[childId]?).map KernelObject.withoutLinks =
      some (req.object untypedId childId ut (req.carveIndex ut (retypeFreeIndex st src utCap))).withoutLinks := by
    rw [(hR childId).map_withoutLinks, hAt2]; rfl
  exact ⟨untypedId, ut, utCap, st1, hObj, hLk, hRt, fun hn ht => hR.obj_fwd hAt2 hn ht, hW, cn, cn',
    hC, hw⟩

/-- **WS-BP BP7.1: a frame carve's payoff** — the frame is the page at the
invoked capability's free index rounded up to a page, inside the untyped, on a page boundary and of its memory
kind, and the destination holds the frame capability. -/
theorem untypedRetypeObject_ok_frame
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st src childId)
    (hStep : untypedRetypeObject src childId dst .frame st = .ok ((), st')) :
    ∃ (untypedId : SeLe4n.ObjId) (ut : UntypedObject) (idx : Nat),
      st.objects[untypedId]? = some (.untyped ut) ∧
      st'.getFrame? childId = some (untypedNextFrame ut idx) ∧
      ut.regionBase.toNat ≤ (untypedNextFrame ut idx).base.toNat ∧
      (untypedNextFrame ut idx).base.toNat + SeLe4n.pageBytes ≤
        ut.regionBase.toNat + ut.regionSize ∧
      (untypedNextFrame ut idx).wellFormed ∧
      (untypedNextFrame ut idx).isDevice = ut.isDevice ∧
      ∃ cn cn' : CNode, st'.objects[dst.cnode]? = some (.cnode cn') ∧
        cn'.withoutLinks = (cn.insert dst.slot (frameCapability childId)).withoutLinks := by
  obtain ⟨untypedId, ut, utCap, st1, hObj, hLk, hRt, hAt, -, hCn⟩ :=
    untypedRetypeObject_ok_carved src dst childId .frame st st' hObjInv hIdFresh hStep
  obtain ⟨hLo, hHi, hWf, hDev⟩ := untypedNextFrame_of_retype_ok st st1 src untypedId childId
    ut utCap hObj hLk hRt
  refine ⟨untypedId, ut, alignedCarveIndex .frame SeLe4n.pageBytes ut (retypeFreeIndex st src utCap), hObj, ?_, hLo,
    hHi, hWf, hDev, hCn⟩
  simp only [SystemState.getFrame?, hAt (by intro _ h; simp [CarveRequest.object] at h)
      (by intro _ h; simp [CarveRequest.object] at h),
    CarveRequest.object]
  rfl

/-- **WS-BP BP7.1 slice 4 (`v0.36.8`): a child-untyped carve's payoff** — the
store holds, at the child id, an untyped whose region lies inside its parent's
on a multiple of its own size `2 ^ b` (and so on a page), of the parent's memory
kind, with the parent stamped and
nothing yet carved from it; and the destination holds a capability carrying
`.retype` to it, so the caller can carve from the child and reset it. -/
theorem untypedRetypeObject_ok_untyped
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (b : Nat) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st src childId)
    (hStep : untypedRetypeObject src childId dst (.untyped b) st = .ok ((), st')) :
    ∃ (untypedId : SeLe4n.ObjId) (ut : UntypedObject) (idx : Nat),
      st.objects[untypedId]? = some (.untyped ut) ∧
      st'.objects[childId]? = some (.untyped (untypedNextChild ut idx untypedId b)) ∧
      ut.regionBase.toNat ≤ (untypedNextChild ut idx untypedId b).regionBase.toNat ∧
      (untypedNextChild ut idx untypedId b).regionBase.toNat + 2 ^ b ≤
        ut.regionBase.toNat + ut.regionSize ∧
      (untypedNextChild ut idx untypedId b).regionBase.toNat % 2 ^ b = 0 ∧
      (untypedNextChild ut idx untypedId b).regionBase.toNat % SeLe4n.pageBytes = 0 ∧
      (untypedNextChild ut idx untypedId b).isDevice = ut.isDevice ∧
      (untypedNextChild ut idx untypedId b).parent = some untypedId ∧
      ∃ cn cn' : CNode, st'.objects[dst.cnode]? = some (.cnode cn') ∧
        cn'.withoutLinks = (cn.insert dst.slot (untypedCapability childId)).withoutLinks := by
  obtain ⟨untypedId, ut, utCap, st1, hObj, hLk, hRt, hAt, -, hCn⟩ :=
    untypedRetypeObject_ok_carved src dst childId (.untyped b) st st' hObjInv hIdFresh hStep
  obtain ⟨hLo, hHi, hSzAl, hAl, hDev, hPar, -⟩ :=
    untypedNextChild_of_retype_ok st st1 src untypedId childId ut utCap b hObj hLk hRt
  exact ⟨untypedId, ut, alignedCarveIndex .untyped (2 ^ b) ut (retypeFreeIndex st src utCap), hObj, hAt (by intro _ h; simp [CarveRequest.object] at h)
      (by intro _ h; simp [CarveRequest.object] at h),
    hLo, hHi, hSzAl, hAl, hDev, hPar, hCn⟩

/-- **WS-BP BP7.1 slice 4b (`v0.36.10`): a VSpace-root carve's payoff** — the
store holds, at the child id, a root with no mappings, registered under an ASID
that was non-zero, in range and **free in the ASID table before the carve**, and
whose table base is a page inside the untyped, on a page boundary, of RAM; and
the destination holds a read/write capability to it.  This is what the in-place
retype could not say (`v0.36.9`): the root it built at ASID `0` took an entry
another root held. -/
theorem untypedRetypeObject_ok_vspaceRoot
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId)
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st src childId)
    (hStep : untypedRetypeObject src childId dst .vspaceRoot st = .ok ((), st')) :
    ∃ (untypedId : SeLe4n.ObjId) (ut : UntypedObject) (idx : Nat),
      st.objects[untypedId]? = some (.untyped ut) ∧
      st'.objects[childId]? = some (.vspaceRoot (untypedNextVSpaceRoot ut idx)) ∧
      (untypedNextVSpaceRoot ut idx).asid = SeLe4n.ASID.invalid ∧
      (untypedNextVSpaceRoot ut idx).tableBase = some (untypedNextFrame ut idx).base ∧
      ut.regionBase.toNat ≤ (untypedNextFrame ut idx).base.toNat ∧
      (untypedNextFrame ut idx).base.toNat + SeLe4n.pageBytes ≤
        ut.regionBase.toNat + ut.regionSize ∧
      (untypedNextFrame ut idx).base.toNat % SeLe4n.pageBytes = 0 ∧
      ut.isDevice = false ∧
      ∃ cn cn' : CNode, st'.objects[dst.cnode]? = some (.cnode cn') ∧
        cn'.withoutLinks = (cn.insert dst.slot (vspaceRootCapability childId)).withoutLinks := by
  obtain ⟨untypedId, ut, utCap, st1, hObj, hLk, hRt, hAt, -, hCn⟩ :=
    untypedRetypeObject_ok_carved src dst childId .vspaceRoot st st' hObjInv hIdFresh hStep
  obtain ⟨hTb, hLo, hHi, hAl, hDev⟩ :=
    untypedNextVSpaceRoot_of_retype_ok st st1 src untypedId childId ut utCap hObj hLk hRt
  exact ⟨untypedId, ut, alignedCarveIndex .vspaceRoot SeLe4n.pageBytes ut (retypeFreeIndex st src utCap), hObj, hAt (by intro _ h; simp [CarveRequest.object] at h)
      (by intro _ h; simp [CarveRequest.object] at h),
    rfl, hTb, hLo, hHi, hAl, hDev, hCn⟩

/-! ### WS-ZA ZA5.4 part 14: the kernel objects a carve makes

Each payoff names the object the store holds at the child id after a successful
carve — the object seL4's `createObject` makes for that type — and the
capability, with every right, that the destination slot now holds. -/

/-- A carve's slot write, for a kernel-object request: the destination CNode
holds the all-rights capability to the child. -/
theorem untypedRetypeObject_ok_kernelCapability
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (req : CarveRequest)
    (st st' : SystemState) (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st src childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st'))
    (hKernel : req.capability childId = kernelObjectCapability childId) :
    ∃ cn cn' : CNode, st'.objects[dst.cnode]? = some (.cnode cn') ∧
      cn'.withoutLinks = (cn.insert dst.slot (kernelObjectCapability childId)).withoutLinks := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hCn⟩ :=
    untypedRetypeObject_ok_carved src dst childId req st st' hObjInv hIdFresh hStep
  rw [hKernel] at hCn; exact hCn

/-- **A carved TCB** is the thread seL4's `createObject` makes for
`seL4_TCBObject`: inactive, not blocked in IPC, at priority and maximum
controlled priority `0`, in the domain and on the core the request names, bound
to no scheduling context or notification, queued on no run queue and with both
space slots empty.  Its space-slot links are the only part the derivation edge's
write may touch, so the payoff reads the thread through them. -/
theorem untypedRetypeObject_ok_tcb
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st src childId)
    (hStep : untypedRetypeObject src childId dst (.tcb dom core) st = .ok ((), st')) :
    ∃ tcb : TCB, st'.objects[childId]? = some (.tcb tcb) ∧
      tcb.withoutLinks = (carvedTcb childId dom core).withoutLinks ∧
      tcb.tid = SeLe4n.ThreadId.ofObjId childId ∧
      tcb.threadState = .Inactive ∧ tcb.ipcState = .ready ∧
      tcb.priority = SeLe4n.Priority.ofNat 0 ∧
      tcb.maxControlledPriority = SeLe4n.Priority.ofNat 0 ∧
      tcb.domain = dom ∧ tcb.cpuAffinity = some core ∧
      tcb.schedContextBinding = .unbound ∧ tcb.boundNotification = none ∧
      tcb.runCoreCode = 0 ∧ tcb.pendingMessage = none ∧
      tcb.spaceCells = Vector.replicate 4 none := by
  obtain ⟨_, _, _, _, _, _, _, _, hW, -⟩ :=
    untypedRetypeObject_ok_carved src dst childId (.tcb dom core) st st' hObjInv hIdFresh hStep
  cases hO : st'.objects[childId]? with
  | none => rw [hO] at hW; cases hW
  | some o =>
    rw [hO] at hW
    cases o <;> simp [CarveRequest.object, KernelObject.withoutLinks] at hW
    rename_i tcb
    refine ⟨tcb, rfl, hW, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.tid) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.threadState) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.ipcState) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.priority) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.maxControlledPriority) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.domain) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.cpuAffinity) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.schedContextBinding) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.boundNotification) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.runCoreCode) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.pendingMessage) hW
    · exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.spaceCells) hW

/-- A carved thread is queued on no core. -/
theorem untypedRetypeObject_ok_tcb_notQueued
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st src childId)
    (hStep : untypedRetypeObject src childId dst (.tcb dom core) st = .ok ((), st'))
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    st'.queuedOn c (SeLe4n.ThreadId.ofObjId childId) = false := by
  obtain ⟨tcb, hO, -, -, -, -, -, -, -, -, -, -, hRc, -⟩ :=
    untypedRetypeObject_ok_tcb src dst childId dom core st st' hObjInv hIdFresh hStep
  unfold SystemState.queuedOn SystemState.getTcb?
  rw [SeLe4n.ThreadId.toObjId_ofObjId, hO]
  simp [hRc]

/-- **A carved endpoint** is idle: both its queues are empty. -/
theorem untypedRetypeObject_ok_endpoint
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st src childId)
    (hStep : untypedRetypeObject src childId dst .endpoint st = .ok ((), st')) :
    st'.objects[childId]? = some (.endpoint (Endpoint.ofQueues {} {})) ∧
      (Endpoint.ofQueues {} {}).sendQ = {} ∧ (Endpoint.ofQueues {} {}).receiveQ = {} := by
  obtain ⟨_, _, _, _, _, _, _, hAt, -, -⟩ :=
    untypedRetypeObject_ok_carved src dst childId .endpoint st st' hObjInv hIdFresh hStep
  exact ⟨hAt (by intro _ h; simp [CarveRequest.object] at h)
    (by intro _ h; simp [CarveRequest.object] at h), rfl, rfl⟩

/-- **A carved notification** is idle: no thread waits on it and no badge is
pending. -/
theorem untypedRetypeObject_ok_notification
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st src childId)
    (hStep : untypedRetypeObject src childId dst .notification st = .ok ((), st')) :
    st'.objects[childId]? = some (.notification { state := .idle }) := by
  obtain ⟨_, _, _, _, _, _, _, hAt, -, -⟩ :=
    untypedRetypeObject_ok_carved src dst childId .notification st st' hObjInv hIdFresh hStep
  exact hAt (by intro _ h; simp [CarveRequest.object] at h)
    (by intro _ h; simp [CarveRequest.object] at h)

/-- **A carved CNode** has `2 ^ radixBits` slots, every one empty (WS-SX SX2: a
CNode holds no guard; the capability to it does). -/
theorem untypedRetypeObject_ok_cnode
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (r : Nat) (hr : r ≤ maxCSpaceDepth)
    (st st' : SystemState) (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st src childId)
    (hStep : untypedRetypeObject src childId dst (.cnode r hr) st = .ok ((), st')) :
    ∃ cn : CNode, st'.objects[childId]? = some (.cnode cn) ∧
      cn.withoutLinks = (carvedCNode r).withoutLinks ∧
      cn.radixWidth = (carvedCNode r).radixWidth ∧
      ∀ s, cn.lookup s = (carvedCNode r).lookup s := by
  obtain ⟨_, _, _, _, _, _, _, _, hW, -⟩ :=
    untypedRetypeObject_ok_carved src dst childId (.cnode r hr) st st' hObjInv hIdFresh hStep
  cases hO : st'.objects[childId]? with
  | none => rw [hO] at hW; cases hW
  | some o =>
    rw [hO] at hW
    cases o <;> simp [CarveRequest.object, KernelObject.withoutLinks] at hW
    rename_i cn
    exact ⟨cn, rfl, hW, CNode.proj_eq_of_withoutLinks_eq CNode.radixWidth hW,
      fun s => CNode.proj_eq_of_withoutLinks_eq (fun c => c.lookup s) hW⟩

/-- **A carved reply** answers no caller and is linked to no other reply. -/
theorem untypedRetypeObject_ok_reply
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st src childId)
    (hStep : untypedRetypeObject src childId dst .reply st = .ok ((), st')) :
    st'.objects[childId]? =
        some (.reply (SeLe4n.Kernel.Reply.empty (SeLe4n.ReplyId.ofObjId childId))) ∧
      (SeLe4n.Kernel.Reply.empty (SeLe4n.ReplyId.ofObjId childId)).caller = none ∧
      (SeLe4n.Kernel.Reply.empty (SeLe4n.ReplyId.ofObjId childId)).prev = none ∧
      (SeLe4n.Kernel.Reply.empty (SeLe4n.ReplyId.ofObjId childId)).next = none := by
  obtain ⟨_, _, _, _, _, _, _, hAt, -, -⟩ :=
    untypedRetypeObject_ok_carved src dst childId .reply st st' hObjInv hIdFresh hStep
  exact ⟨hAt (by intro _ h; simp [CarveRequest.object] at h)
    (by intro _ h; simp [CarveRequest.object] at h), rfl, rfl, rfl⟩

/-- **A carved scheduling context** is bound to no thread and has a zero budget:
seL4's `createObject` leaves a scheduling context unconfigured until
`seL4_SchedControl_Configure`. -/
theorem untypedRetypeObject_ok_schedContext
    (src dst : CSpaceAddr) (childId : SeLe4n.ObjId) (b : Nat) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st src childId)
    (hStep : untypedRetypeObject src childId dst (.schedContext b) st = .ok ((), st')) :
    st'.objects[childId]? = some (.schedContext
        (SeLe4n.Kernel.SchedContext.empty (SeLe4n.SchedContextId.ofObjId childId))) ∧
      (SeLe4n.Kernel.SchedContext.empty (SeLe4n.SchedContextId.ofObjId childId)).boundThread
        = none ∧
      (SeLe4n.Kernel.SchedContext.empty (SeLe4n.SchedContextId.ofObjId childId)).budget
        = SeLe4n.Kernel.Budget.zero := by
  obtain ⟨_, _, _, _, _, _, _, hAt, -, -⟩ :=
    untypedRetypeObject_ok_carved src dst childId (.schedContext b) st st' hObjInv hIdFresh hStep
  exact ⟨hAt (by intro _ h; simp [CarveRequest.object] at h)
    (by intro _ h; simp [CarveRequest.object] at h), rfl, rfl⟩



end SeLe4n.Kernel
