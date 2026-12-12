-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.Operations.RetypePerform

/-!
# The retype window: `count` objects in one `seL4_Untyped_Retype`

WS-SX SX6.3 (D9): seL4's `Untyped_Retype` creates up to
`CONFIG_RETYPE_FAN_OUT_LIMIT` objects of one kind in one call.  Object `i` takes
the window's slot `offset + i` (`retypeChildSlot`) and, in the model, an
object id the kernel chooses (WS-SX SX53.1, D87): the `i`-th free id of the
id range the untyped's own id lies in (`windowObjId`), so the caller names no
id and the call takes seL4's six words.  The ids are read from the pools at the
state the call is handed, and the window draws them (`drawObjIds`) once its
carves are made; no carve reads the pools (`untypedRetypePerformAt_idPools`).

seL4 splits the call into `decodeUntypedInvocation`, which checks everything,
and `invokeUntyped`, which cannot fail.  The model splits it the same way:
`untypedRetypeWindowRefusal` is every check, read from the state the call is
handed, in seL4's order — every slot of the window empty, then the region
holding all `count` objects — and then the model's own checks of all `count`
ids (the range holding enough free ids, then each of them), of the object
store's capacity, of the VSpace roots' ASIDs and of the
kernel heap; `untypedRetypeWindowWrites` is the carves, one
`untypedRetypePerformAt` per object.  Each carve still reads its own admission
(`untypedRetypeAdmittedAt`) before it writes; under the store's table
invariants an admitted window admits every carve, each at a fresh id
(`untypedRetypeWindow_admitsEveryCarve`, `untypedRetypeWindowResult_steps`), so the window either refuses before
any write and returns the state it was handed, or makes all `count` objects.

Only the first carve may reset the untyped: it leaves a derivation child in the
invoked capability's slot, so every later carve starts at the capability's free
index (`retypeFreeIndex`), as seL4 lays the objects out one after another from
`alignUp(freeRef, objectSize)`.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- The window's objects
-- ============================================================================

/-- **The slot of object `i` of a window** whose first slot is `dst`: slot
`offset + i` of the same CNode, as seL4's `invokeUntyped_Retype` fills
`destSlots[i]`. -/
@[inline] def retypeChildSlot (dst : CSpaceAddr) (i : Nat) : CSpaceAddr :=
  { cnode := dst.cnode, slot := SeLe4n.Slot.ofNat (dst.slot.toNat + i) }

@[simp] theorem retypeChildSlot_zero (dst : CSpaceAddr) : retypeChildSlot dst 0 = dst := rfl

-- ============================================================================
-- The kernel heap a window takes
-- ============================================================================

/-- **The heap the object store's growth takes over `inserts` new objects
whose ids are all below `idBound`**, over-approximated from its size `size` and
capacity `capacity`: none while every write fits (each id below the capacity,
and a free slot left after the last new object); otherwise four slots for each
of `max (size + inserts) idBound`.  A write that does not fit grows the array
to at least twice its capacity and to no more than twice that bound
(`ObjectStore.grownCapacity`), so the arrays a window's growths build total at
most twice the last.  The bound reads only the window's own counts, so it is at
least what any one carve's insert grows the store by
(`storeInsertGrowHeapBytes_le_window`), whatever the capacity has grown to. -/
def storeWindowGrowHeapBytes (size capacity inserts idBound : Nat) : Nat :=
  if capacity ≤ size + inserts ∨ capacity < idBound then
    4 * max (size + inserts) idBound * storeSlotHeapBytes
  else 0

/-- **What a window of `count` objects needs of the kernel heap**,
over-approximated once for all of them: the reserve, `count` carved objects,
and the object store's growth over `count` new objects, each id below
`idBound` (WS-SX SX53.2 part 4: a carved VSpace root is unassigned, so no carve
inserts an ASID).  It is at least what each carve of the window asks
(`CarveRequest.heapBytes`), so the heap admits every carve of an admitted
window. -/
def CarveRequest.windowHeapBytes (st : SystemState) (req : CarveRequest) (count idBound : Nat) :
    Nat :=
  retypeHeapReserveBytes + count * req.objectHeapBytes
    + storeWindowGrowHeapBytes st.objects.size st.objects.capacity count idBound

/-- `CarveRequest.objectHeapBytes` of the words. -/
@[inline] def CarveRequest.objectHeapBytesW (k n : Nat) : Nat :=
  match k with
  | 2 => carvedVSpaceRootHeapBytes
  -- `carvedPageTableHeapBytes` (`carvedPageTableHeapBytes_eq`), as a literal
  | 3 => 13312
  | 4 => carvedTcbHeapBytes
  | 7 => carvedObjectHeapBytes + cnodeSlotHeapBytes * 2 ^ (min n maxCSpaceDepth)
  | 10 => carvedAsidPoolHeapBytes
  | _ => carvedObjectHeapBytes

/-- `CarveRequest.windowHeapBytes` of the words. -/
@[inline] def CarveRequest.windowHeapBytesW (st : SystemState) (k n count idBound : Nat) : Nat :=
  retypeHeapReserveBytes + count * CarveRequest.objectHeapBytesW k n
    + storeWindowGrowHeapBytes st.objects.size st.objects.capacity count idBound

theorem CarveRequest.windowHeapBytesW_eq (st : SystemState) (k n count idBound : Nat)
    (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId) :
    CarveRequest.windowHeapBytesW st k n count idBound =
      (CarveRequest.ofWords k n dom core).windowHeapBytes st count idBound := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | _ + 11 => rfl

-- ============================================================================
-- Every check of the window, before any write
-- ============================================================================

/-- **The first refusal of the window's slots** `i, i + 1, …` (`k` of them) in
the CNode `dstCnode` from slot `dstSlot`: each an addressable, empty slot
(`cspaceDstRefusal`, read inlined as `untypedRetypeDstRefusal` so no slot
reference is built), as seL4's `decodeUntypedInvocation` asks `ensureEmptySlot`
of every slot before it reads the untyped (`seL4_DeleteFirst`). -/
def retypeWindowSlotsRefusal (st : SystemState) (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) :
    Nat → Nat → Option KernelError
  | _, 0 => none
  | i, k + 1 =>
    match untypedRetypeDstRefusal ⟨dstCnode, SeLe4n.Slot.ofNat (dstSlot.toNat + i)⟩ st with
    | .error e => some e
    | .ok () => retypeWindowSlotsRefusal st dstCnode dstSlot (i + 1) k

/-- The window's slot refusal is `cspaceDstRefusal` of each slot in turn. -/
theorem retypeWindowSlotsRefusal_eq (st : SystemState) (dst : CSpaceAddr) (i k : Nat) :
    retypeWindowSlotsRefusal st dst.cnode dst.slot i (k + 1) =
      match cspaceDstRefusal (retypeChildSlot dst i) st with
      | .error e => some e
      | .ok () => retypeWindowSlotsRefusal st dst.cnode dst.slot (i + 1) k := by
  rw [retypeWindowSlotsRefusal, untypedRetypeDstRefusal_eq]; rfl

/-- **The first of the window's object ids outside the machine's physical
address space** — the draws `windowObjId st.idPools untypedId i`, `… (i + 1)`,
… (`k` of them).  The window asks nothing else of its ids: they are the
kernel's own draws from the untyped's range, free and so held by no object,
distinct, and clear of the untyped's own id, the interrupt nodes' ids, every
child the untyped records and the sentinel, which the store's bookkeeping
carries (`SystemState.bookkeepingAgrees`: `idPoolsFresh`, `idPoolsPlaced`) and
the window's admission takes in their place
(`untypedRetypeWindowRefusal_none_frame`). -/
def retypeWindowAddressRefusal (st : SystemState) (untypedId : SeLe4n.ObjId) :
    Nat → Nat → Option KernelError
  | _, 0 => none
  | i, k + 1 =>
    if !objectIdInAddressSpace st.machine (windowObjId st.idPools untypedId i) then
      some .addressOutOfBounds
    else retypeWindowAddressRefusal st untypedId (i + 1) k

/-- **The untyped the capability in `src` names**, whose id range the window's
ids are drawn from (the sentinel when it names none, which the window's
refusal answers first). -/
@[inline] def windowUntypedId (st : SystemState) (src : CSpaceAddr) : SeLe4n.ObjId :=
  match SystemState.lookupSlotCap st src with
  | some cap =>
    match cap.target with
    | .object untypedId => untypedId
    | _ => SeLe4n.ObjId.sentinel
  | none => SeLe4n.ObjId.sentinel

/-- **Every refusal of a window of `count` objects of kind `ty` and `size`
bytes**, read from the state it is handed, before any write: the invoked
capability (it must name an untyped; no right is asked of it), then seL4's checks in seL4's
order — every slot of the window empty, then the untyped (the reset's own
refusal, the region holding all `count` objects from the rounded free index,
`seL4_NotEnoughMemory`, and the device rule) — then the model's: the id range
the untyped lies in holding `count` free ids (`drawableObjIds`, its label's
quota, which also bounds the object store: no store holds more objects than
its free ids leave room for, `SystemState.idPoolsCounted`), every object id
the window draws inside the physical address space, and the kernel heap for
all of them (`heapOk`).  Both memory refusals answer the untyped's own bytes
left (`untypedMemoryLeft`, seL4's `memoryLeft`), never the kernel heap's free
bytes, which every security label shares.
`none` is an admitted window. -/
@[inline] def untypedRetypeWindowRefusalWith (st : SystemState) (src dst : CSpaceAddr)
    (ty : KernelObjectType) (size : Nat) (heapOk : Bool)
    (count : Nat) : Option KernelError :=
  match SystemState.lookupSlotCap st src with
  | none =>
    match st.getCNode? src.cnode with
    | some _ => some (.invalidCapability 0)
    | none => some .objectNotFound
  | some utCap =>
    match utCap.target with
    | .object untypedId =>
      match st.getUntyped? untypedId with
      | none => some .untypedTypeMismatch
      | some ut =>
        match retypeWindowSlotsRefusal st dst.cnode dst.slot 0 count with
        | some e => some e
        | none =>
          if !retypeResetAdmitted st src ut then some .revocationRequired
          else if !ut.canAllocate (alignedCarveIndex ty size ut (retypeFreeIndex st src utCap))
              (count * size) then
            some (.untypedRegionExhausted (untypedMemoryLeft st src utCap ut))
          else if ut.isDevice && !ty.deviceBackable then some .untypedDeviceRestriction
          else if size < objectTypeAllocSize ty then some .untypedAllocSizeTooSmall
          else if drawableObjIds st.idPools untypedId < count then
            some .objectStoreCapacityExceeded
          else
            match retypeWindowAddressRefusal st untypedId 0 count with
            | some e => some e
            | none =>
              if !heapOk then
                some (.untypedRegionExhausted (untypedMemoryLeft st src utCap ut))
              else none
    | _ => some (.invalidCapability 0)

/-- **Every refusal of a window of `count` objects `req` names**
(`untypedRetypeWindowRefusalWith` at the request's kind and size, and its
heap). -/
def untypedRetypeWindowRefusal (st : SystemState) (src dst : CSpaceAddr)
    (req : CarveRequest) (count : Nat) : Option KernelError :=
  untypedRetypeWindowRefusalWith st src dst req.objectType req.size
    (decide (req.windowHeapBytes st count (windowIdBound st.idPools (windowUntypedId st src)) ≤
      st.machine.kernelHeapFreeBytes)) count

/-- `untypedRetypeWindowRefusal` read off the request's words. -/
@[inline] def untypedRetypeWindowRefusalCode (st : SystemState) (src dst : CSpaceAddr)
    (k n count : Nat) : Option KernelError :=
  untypedRetypeWindowRefusalWith st src dst (CarveRequest.objectTypeW k)
    (CarveRequest.sizeW k n)
    (decide (CarveRequest.windowHeapBytesW st k n count
        (windowIdBound st.idPools (windowUntypedId st src)) ≤ st.machine.kernelHeapFreeBytes)) count

theorem untypedRetypeWindowRefusalCode_eq (st : SystemState) (src dst : CSpaceAddr)
    (k n count : Nat) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) :
    untypedRetypeWindowRefusalCode st src dst k n count =
      untypedRetypeWindowRefusal st src dst (CarveRequest.ofWords k n dom core)
        count := by
  unfold untypedRetypeWindowRefusalCode untypedRetypeWindowRefusal
  rw [CarveRequest.objectTypeW_eq k n dom core, CarveRequest.sizeW_eq k n dom core,
    CarveRequest.windowHeapBytesW_eq st k n count _ dom core]

/-- **A window's refusal reads the kernel heap's free bytes only through its
admission bit** `heapOk`: two states that differ only in the heap's free bytes
answer the same refusal for the same bit, so the count itself never reaches the
caller.  What remains is the one bit, refused by the heap or not. -/
theorem untypedRetypeWindowRefusalWith_heapFree (st : SystemState) (src dst : CSpaceAddr)
    (ty : KernelObjectType) (size : Nat) (heapOk : Bool) (count free : Nat) :
    untypedRetypeWindowRefusalWith
        { st with machine := { st.machine with kernelHeapFreeBytes := free } }
        src dst ty size heapOk count =
      untypedRetypeWindowRefusalWith st src dst ty size heapOk count := by
  have hSlots : ∀ i k, retypeWindowSlotsRefusal
      { st with machine := { st.machine with kernelHeapFreeBytes := free } } dst.cnode dst.slot i k =
      retypeWindowSlotsRefusal st dst.cnode dst.slot i k := by
    intro i k
    induction k generalizing i with
    | zero => rfl
    | succ k ih => simp only [retypeWindowSlotsRefusal, ih]; rfl
  have hAddr : ∀ untypedId i k, retypeWindowAddressRefusal
      { st with machine := { st.machine with kernelHeapFreeBytes := free } } untypedId i k =
      retypeWindowAddressRefusal st untypedId i k := by
    intro untypedId i k
    induction k generalizing i with
    | zero => rfl
    | succ k ih => simp only [retypeWindowAddressRefusal, ih]; rfl
  unfold untypedRetypeWindowRefusalWith
  simp only [hSlots, hAddr]
  rfl

/-- **Two windows that differ only in the heap's free bytes are refused alike
whenever the heap answers both the same** — in particular whenever the heap
refuses both: the heap refusal's payload is the untyped's own bytes left
(`untypedMemoryLeft`) in both. -/
theorem untypedRetypeWindowRefusal_heapFree (st : SystemState) (src dst : CSpaceAddr)
    (req : CarveRequest) (count free : Nat)
    (hBit : decide (req.windowHeapBytes
          { st with machine := { st.machine with kernelHeapFreeBytes := free } } count
          (windowIdBound st.idPools (windowUntypedId st src)) ≤ free) =
        decide (req.windowHeapBytes st count (windowIdBound st.idPools (windowUntypedId st src)) ≤
          st.machine.kernelHeapFreeBytes)) :
    untypedRetypeWindowRefusal
        { st with machine := { st.machine with kernelHeapFreeBytes := free } } src dst req count =
      untypedRetypeWindowRefusal st src dst req count :=
  (untypedRetypeWindowRefusalWith_heapFree st src dst req.objectType req.size _ count free).trans
    (congrArg (fun b => untypedRetypeWindowRefusalWith st src dst req.objectType req.size b count)
      hBit)

-- ============================================================================
-- The carves
-- ============================================================================

/-- **The window's carves** `i, i + 1, …` (`k` of them), seL4's
`invokeUntyped_Retype`: object `i` carved at the state the carves before it
left (`untypedRetypePerformAt`), its id `ids i` and its
slot `retypeChildSlot`.  Each carve reads its own admission
(`untypedRetypeAdmittedAt`) before it writes, so every carve made is a
successful `untypedRetypeObject`; a carve not admitted ends the window where it
stands, which an admitted window never reaches under the store's table
invariants (`untypedRetypeWindow_admitsEveryCarve`). -/
def untypedRetypeWindowWrites (src dst : CSpaceAddr) (ids : Nat → SeLe4n.ObjId)
    (req : CarveRequest) : Nat → Nat → SystemState → SystemState
  | _, 0, st => st
  | i, k + 1, st =>
    if untypedRetypeAdmittedAt st src (retypeChildSlot dst i) (ids i)
        req then
      untypedRetypeWindowWrites src dst ids req (i + 1) k
        (untypedRetypePerformAt src (retypeChildSlot dst i) (ids i)
          req st)
    else st

/-- **The state an admitted window leaves**: its carves, object `i` at the
`i`-th free id of its untyped's range (`windowObjId`, read at the state the
call is handed), and then those `count` ids drawn from the range's pool
(`drawObjIds`). -/
def untypedRetypeWindowResult (src dst : CSpaceAddr) (req : CarveRequest) (count : Nat)
    (st : SystemState) : SystemState :=
  { untypedRetypeWindowWrites src dst (windowObjId st.idPools (windowUntypedId st src)) req 0
      count st with
    idPools := drawObjIds st.idPools (windowUntypedId st src) count }

/-- **WS-SX SX6.3 (D9): a window of `count` objects carved out of the untyped
the capability in `src` names — seL4's `seL4_Untyped_Retype`.**  Every refusal
first (`untypedRetypeWindowRefusal`), read from the state it is handed, so
a refused window writes nothing; then the carves, object `i` at the kernel's
`i`-th free id of the untyped's range into slot `dst + i`, and the draw of
those ids (`untypedRetypeWindowResult`, WS-SX SX53.1, D87). -/
def untypedRetypeWindow (src dst : CSpaceAddr) (req : CarveRequest) (count : Nat) :
    Kernel Unit :=
  fun st =>
    match untypedRetypeWindowRefusal st src dst req count with
    | some e => .error e
    | none => .ok ((), untypedRetypeWindowResult src dst req count st)

-- ============================================================================
-- No carve reads or writes the id pools
-- ============================================================================

theorem storedState_idPools (id : SeLe4n.ObjId) (obj : KernelObject) (st : SystemState) :
    (storedState id obj st).idPools = st.idPools := by
  unfold storedState storeObject; split <;> rename_i h <;> (try split at h) <;> cases h <;> rfl

theorem storeCNodeWith_idPools (st : SystemState) (id : SeLe4n.ObjId) (f : CNode → CNode) :
    (st.storeCNodeWith id f).idPools = st.idPools := by
  unfold SystemState.storeCNodeWith
  split
  · split
    · unfold SystemState.modifyObject; (try split) <;> rfl
    · exact storedState_idPools _ _ _
  · rfl

theorem cdtAddChild_idPools (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).idPools = st.idPools := by rw [SystemState.cdtAddChild_fields]

theorem CarveRequest.scrub_idPools (st : SystemState) (ut : UntypedObject) (idx : Nat)
    (req : CarveRequest) : (req.scrub st ut idx).idPools = st.idPools := by
  cases req <;> simp only [CarveRequest.scrub, carveZeroFrame] <;> (try split) <;> rfl

/-- **A carve leaves the id pools as they were**: its stores, the scrub, the
capability's insert and the derivation edge write none of them. -/
theorem untypedRetypePerformAt_idPools (src dst : CSpaceAddr) (childId : SeLe4n.ObjId)
    (req : CarveRequest) (st : SystemState) :
    (untypedRetypePerformAt src dst childId req st).idPools = st.idPools := by
  unfold untypedRetypePerformAt
  split
  · split
    · split
      · simp only [cdtAddChild_idPools, storeCNodeWith_idPools, CarveRequest.scrub_idPools,
          untypedStageWrites, setCapFreeIndex, storedState_idPools]
      · rfl
    · rfl
  · rfl

/-- **A window's carves leave the id pools as they were**: each carve does
(`untypedRetypePerformAt_idPools`); the draw comes after them
(`untypedRetypeWindowResult`). -/
theorem untypedRetypeWindowWrites_idPools (src dst : CSpaceAddr) (ids : Nat → SeLe4n.ObjId)
    (req : CarveRequest) : ∀ (i k : Nat) (st : SystemState),
    (untypedRetypeWindowWrites src dst ids req i k st).idPools = st.idPools
  | _, 0, _ => rfl
  | i, k + 1, st => by
    unfold untypedRetypeWindowWrites
    split
    · exact (untypedRetypeWindowWrites_idPools src dst ids req (i + 1) k _).trans
        (untypedRetypePerformAt_idPools _ _ _ _ _)
    · rfl

/-- **A chain of successful carves, each at a fresh child id**, from one state
to another: what an admitted window writes on a store whose bookkeeping agrees
(`untypedRetypeWindowResult_steps`, WS-SX SX53.1 part 5).  An invariant every
single carve at a fresh id keeps is kept by the chain
(`RetypeCarveChain.preserves`). -/
inductive RetypeCarveChain : SystemState → SystemState → Prop
  | done (st : SystemState) : RetypeCarveChain st st
  | carve {st st1 st' : SystemState} (src dst : CSpaceAddr) (childId : SeLe4n.ObjId)
      (req : CarveRequest) (hF : carveIdFresh st src childId)
      (h : untypedRetypeObject src childId dst req st = .ok ((), st1))
      (rest : RetypeCarveChain st1 st') : RetypeCarveChain st st'

/-- **A carve keeps the object table well formed**: its stores, the scrub
(which moves no object), the capability's insert and the derivation edge each
do. -/
theorem untypedRetypeObject_preserves_objects_invExt {src dst : CSpaceAddr}
    {childId : SeLe4n.ObjId} {req : CarveRequest} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st src childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    st'.objects.invExt := by
  obtain ⟨utCap, untypedId, ut, st1, st2, _, _, _, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hInv hIdFresh hStep
  obtain ⟨_, _, _, stUt, _, stCh, _, _, _, _, _, _, _, _, _, _, _, hStUt, hStCh, _, hStIdx⟩ :=
    untypedStage_ok_stores st st1 src untypedId childId _ _ hInv hRt
  have hInvUt := storeObject_preserves_objects_invExt _ _ _ _ hInv hStUt
  have hInvCh := storeObject_preserves_objects_invExt _ _ _ _ hInvUt hStCh
  have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hInvCh hStIdx
  have hInvZ : (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).objects.invExt := by
    rw [CarveRequest.scrub_objects]; exact hInv1
  exact (SystemState.cdtAddChild_agreeObjects (cspaceInsertSlot_preserves_objects_invExt _ _ _ _ hInvZ hIns)
    _ _ _).2

/-- **What every single carve does, the chain does**: a relation that is
reflexive and transitive and holds across each successful carve from a state
satisfying `P`, where every carve keeps `P`, holds across the chain. -/
theorem RetypeCarveChain.rel {P : SystemState → Prop} {R : SystemState → SystemState → Prop}
    (hRefl : ∀ s, R s s) (hTrans : ∀ {a b c}, R a b → R b c → R a c)
    (hKeep : ∀ {src dst childId req s s1}, P s → carveIdFresh s src childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → P s1)
    (hStep : ∀ {src dst childId req s s1}, P s → carveIdFresh s src childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → R s s1)
    {st st' : SystemState} (h : RetypeCarveChain st st') (hP : P st) : R st st' := by
  induction h with
  | done s => exact hRefl s
  | carve src dst childId req hF hC _ ih => exact hTrans (hStep hP hF hC) (ih (hKeep hP hF hC))

/-- **An invariant every single carve keeps, the chain keeps.** -/
theorem RetypeCarveChain.preserves {P : SystemState → Prop}
    (hKeep : ∀ {src dst childId req s s1}, P s → carveIdFresh s src childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → P s1)
    {st st' : SystemState} (h : RetypeCarveChain st st') (hP : P st) : P st' := by
  induction h with
  | done _ => exact hP
  | carve _ _ _ _ hF hC _ ih => exact ih (hKeep hP hF hC)

/-- **What a successful window writes**: a chain of successful carves, then a
draw of ids from the pools (WS-SX SX53.1, D87).  What the carves keep and the
draw keeps, the window keeps (`RetypeWindowSteps.rel`,
`RetypeWindowSteps.preserves`). -/
inductive RetypeWindowSteps : SystemState → SystemState → Prop
  | mk {st s1 : SystemState} (chain : RetypeCarveChain st s1) (pools : Array ObjIdPool) :
      RetypeWindowSteps st { s1 with idPools := pools }

/-- **What every single carve and the draw do, the window does.** -/
theorem RetypeWindowSteps.rel {P : SystemState → Prop} {R : SystemState → SystemState → Prop}
    (hRefl : ∀ s, R s s) (hTrans : ∀ {a b c}, R a b → R b c → R a c)
    (hKeep : ∀ {src dst childId req s s1}, P s → carveIdFresh s src childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → P s1)
    (hStep : ∀ {src dst childId req s s1}, P s → carveIdFresh s src childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → R s s1)
    (hDraw : ∀ {s : SystemState} (pools : Array ObjIdPool), P s → R s { s with idPools := pools })
    {st st' : SystemState} (h : RetypeWindowSteps st st') (hP : P st) : R st st' := by
  cases h with
  | mk chain pools =>
    exact hTrans (chain.rel hRefl hTrans hKeep hStep hP) (hDraw pools (chain.preserves hKeep hP))

/-- **An invariant every single carve and the draw keep, the window keeps.** -/
theorem RetypeWindowSteps.preserves {P : SystemState → Prop}
    (hKeep : ∀ {src dst childId req s s1}, P s → carveIdFresh s src childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → P s1)
    (hDraw : ∀ {s : SystemState} (pools : Array ObjIdPool), P s → P { s with idPools := pools })
    {st st' : SystemState} (h : RetypeWindowSteps st st') (hP : P st) : P st' := by
  cases h with
  | mk chain pools => exact hDraw pools (chain.preserves hKeep hP)

/-- **A successful window is a refusal-free check and its result.** -/
theorem untypedRetypeWindow_ok {src dst : CSpaceAddr} {req : CarveRequest} {count : Nat}
    {st st' : SystemState} (h : untypedRetypeWindow src dst req count st = .ok ((), st')) :
    untypedRetypeWindowRefusal st src dst req count = none ∧
      st' = untypedRetypeWindowResult src dst req count st := by
  unfold untypedRetypeWindow at h
  cases hR : untypedRetypeWindowRefusal st src dst req count with
  | some e => rw [hR] at h; cases h
  | none =>
    rw [hR] at h
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
    exact ⟨rfl, h.symm⟩


-- ============================================================================
-- The window as compiled
-- ============================================================================

/-- `untypedRetypeAdmittedCode` is the admission of the request its words name. -/
theorem untypedRetypeAdmittedCode_eq_ofWords (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (k n : Nat) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) :
    untypedRetypeAdmittedCode st src dst childId k n =
      untypedRetypeAdmittedAt st src dst childId (CarveRequest.ofWords k n dom core) := by
  unfold untypedRetypeAdmittedCode untypedRetypeAdmittedAt
  rw [CarveRequest.heapAdmittedW_eq k n dom core st childId,
    CarveRequest.objectTypeW_eq k n dom core, CarveRequest.sizeW_eq k n dom core]
  cases SystemState.lookupSlotCap st src with
  | none => rfl
  | some utCap =>
    cases utCap.target with
    | object untypedId => cases st.getUntyped? untypedId <;> rfl
    | _ => rfl

/-- **The window as compiled**: `untypedRetypeWindowWrites` read off the
request's words — the kind `k`, the size `n`, and a thread's domain and core —
with each slot as words, each id the `i`-th free id of the
range the untyped `untypedId` lies in, read from the pools of the state the
carve is made in (no carve changes them, `untypedRetypePerformAt_idPools`),
each carve's admission and writes the single carve's compiled forms
(`untypedRetypeAdmittedCode`, `untypedRetypePerformCode`); where
the carves stop, the draw of the window's `count` ids from those pools, popped
in place.  The draw is made here, at the end of the carves, so that no value
read from the state the carves start from is held across them.  It builds no
request, slot reference or list: each carve allocates only what its own object
and capability take (`untypedRetypeWindowCode_eq_ofWords`).  The carve's
admission it reads is never false behind an admitted window on a store whose
tables are well formed (`untypedRetypeWindow_admitsEveryCarve`); it is read so
that this form is the window's result on every state, which is what lets the
dispatch use it without a proof of those invariants in hand. -/
def untypedRetypeWindowCode (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (untypedId : SeLe4n.ObjId)
    (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (count : Nat) : Nat → Nat → SystemState → SystemState
  | _, 0, st => { st with idPools := drawObjIds st.idPools untypedId count }
  | i, c + 1, st =>
    if untypedRetypeAdmittedCode st ⟨srcCnode, srcSlot⟩
        ⟨dstCnode, SeLe4n.Slot.ofNat (dstSlot.toNat + i)⟩ (windowObjId st.idPools untypedId i)
        k n then
      untypedRetypeWindowCode srcCnode srcSlot dstCnode dstSlot untypedId k n dom core
        count (i + 1) c
        (untypedRetypePerformCode srcCnode srcSlot dstCnode (SeLe4n.Slot.ofNat (dstSlot.toNat + i))
          (windowObjId st.idPools untypedId i) k n dom core st)
    else { st with idPools := drawObjIds st.idPools untypedId count }

/-- **The compiled window is the window's carves and draw**, at the pools of
the state the window starts in. -/
theorem untypedRetypeWindowCode_eq_ofWords (src dst : CSpaceAddr) (untypedId : SeLe4n.ObjId)
    (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (pools : Array ObjIdPool) (count : Nat) :
    ∀ (i c : Nat) (st : SystemState), st.idPools = pools →
    untypedRetypeWindowCode src.cnode src.slot dst.cnode dst.slot untypedId k n dom core
        count i c st =
      { untypedRetypeWindowWrites src dst (windowObjId pools untypedId)
          (CarveRequest.ofWords k n dom core) i c st with
        idPools := drawObjIds pools untypedId count }
  | _, 0, st, hP => by
    unfold untypedRetypeWindowCode untypedRetypeWindowWrites
    rw [hP]
  | i, c + 1, st, hP => by
    unfold untypedRetypeWindowCode untypedRetypeWindowWrites
    rw [hP]
    have hA := untypedRetypeAdmittedCode_eq_ofWords st src (retypeChildSlot dst i)
      (windowObjId pools untypedId i) k n dom core
    have hPf := untypedRetypePerformCode_eq_words src.cnode src.slot dst.cnode
      (SeLe4n.Slot.ofNat (dst.slot.toNat + i)) (windowObjId pools untypedId i) k n dom core st
    simp only [retypeChildSlot] at hA hPf ⊢
    have hW := untypedRetypePerformAt_eq_words src (retypeChildSlot dst i)
      (windowObjId pools untypedId i) (CarveRequest.ofWords k n dom core) st
    simp only [retypeChildSlot] at hW
    rw [hA, hPf, ← hW]
    split
    · exact untypedRetypeWindowCode_eq_ofWords src dst untypedId k n dom core pools count
        (i + 1) c _ (by rw [untypedRetypePerformAt_idPools]; exact hP)
    · rfl

/-- **An admitted window as compiled**: the compiled window
(`untypedRetypeWindowCode`, its carves and then their ids' draw) at the
untyped the invoked capability names. -/
@[inline] def untypedRetypeWindowResultCode (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (k n : Nat) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (count : Nat)
    (st : SystemState) : SystemState :=
  untypedRetypeWindowCode srcCnode srcSlot dstCnode dstSlot
    (windowUntypedId st ⟨srcCnode, srcSlot⟩) k n dom core count 0 count st

/-- **The compiled window is the window's result**, at a request's own words. -/
theorem untypedRetypeWindowResultCode_eq (src dst : CSpaceAddr)
    (dom0 : SeLe4n.DomainId) (core0 : SeLe4n.Kernel.Concurrency.CoreId)
    (req : CarveRequest) (count : Nat) (st : SystemState) :
    untypedRetypeWindowResultCode src.cnode src.slot dst.cnode dst.slot req.kindWord req.sizeWord
        (req.domainWord dom0) (req.coreWord core0) count st =
      untypedRetypeWindowResult src dst req count st := by
  unfold untypedRetypeWindowResultCode untypedRetypeWindowResult
  have hW := untypedRetypeWindowCode_eq_ofWords src dst (windowUntypedId st src) req.kindWord
    req.sizeWord (req.domainWord dom0) (req.coreWord core0) st.idPools
    count 0 count st rfl
  rw [CarveRequest.ofWords_words] at hW
  exact hW

/-- **The compiled refusal is the window's**, at a request's own words. -/
theorem untypedRetypeWindowRefusalCode_eq_req (st : SystemState) (src dst : CSpaceAddr)
    (dom0 : SeLe4n.DomainId) (core0 : SeLe4n.Kernel.Concurrency.CoreId)
    (req : CarveRequest) (count : Nat) :
    untypedRetypeWindowRefusalCode st src dst req.kindWord req.sizeWord count =
      untypedRetypeWindowRefusal st src dst req count := by
  rw [untypedRetypeWindowRefusalCode_eq st src dst _ _ count (req.domainWord dom0)
    (req.coreWord core0), CarveRequest.ofWords_words]

end SeLe4n.Kernel
