-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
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
(`untypedRetypeAdmittedAt`) before it writes, so every write the window makes is
a successful `untypedRetypeObject` (`untypedRetypeWindowWrites_chain`); under
the store's table invariants an admitted window admits every carve
(`untypedRetypeWindow_admitsEveryCarve`), so the window either refuses before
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

/-- WS-ZA ZA6.35: `freshAsidFrom` as a code: `0` for no ASID, `a + 1` for
ASID `a`, so the scan builds no `some`. -/
def freshAsidCodeFrom (st : SystemState) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
      if n < st.machine.maxASID then
        if (st.asidTable[SeLe4n.ASID.ofNat n]?).isNone then n + 1
        else freshAsidCodeFrom st fuel (n + 1)
      else 0

theorem freshAsidFrom_eq_code (st : SystemState) : ∀ (fuel n : Nat),
    freshAsidFrom st fuel n =
      match freshAsidCodeFrom st fuel n with
      | 0 => none
      | a + 1 => some (SeLe4n.ASID.ofNat a)
  | 0, _ => rfl
  | fuel + 1, n => by
    unfold freshAsidFrom freshAsidCodeFrom
    split
    · split
      · rfl
      · exact freshAsidFrom_eq_code st fuel (n + 1)
    · rfl

/-- **The request a window's carve makes at the state it is carved in.**  A
VSpace root takes the least ASID free there (`freshAsid?`): each root's carve
inserts its own ASID, so the roots of one window take the window's `count`
least free ASIDs in turn, which `CarveRequest.windowAdmissible` checks exist
before any write.  Every other kind is carved as it was requested. -/
def CarveRequest.atState (st : SystemState) : CarveRequest → CarveRequest
  | .vspaceRoot a => .vspaceRoot ((freshAsid? st).getD a)
  | r => r

/-- `CarveRequest.atState`'s ASID, read off the words: the least free ASID for
a VSpace root (kind `2`), the word handed in otherwise. -/
@[inline] def CarveRequest.asidAtW (st : SystemState) (k : Nat) (asid : SeLe4n.ASID) :
    SeLe4n.ASID :=
  match k with
  | 2 =>
      match freshAsidCodeFrom st st.machine.maxASID 1 with
      | 0 => asid
      | a + 1 => SeLe4n.ASID.ofNat a
  | _ => asid

theorem CarveRequest.ofWords_asidAtW (st : SystemState) (k n : Nat) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (asid : SeLe4n.ASID) :
    CarveRequest.ofWords k n dom core (CarveRequest.asidAtW st k asid) =
      (CarveRequest.ofWords k n dom core asid).atState st := by
  match k with
  | 2 =>
    simp only [CarveRequest.asidAtW, CarveRequest.ofWords, CarveRequest.atState, freshAsid?,
      freshAsidFrom_eq_code st st.machine.maxASID 1]
    split <;> rfl
  | 0 | 1 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  | _ + 9 => rfl

/-- **Are `need` ASIDs free from `n` on?**  The scan `freshAsidFrom` makes,
counting: one step of fuel per ASID, each free ASID below the machine's bound
counted until `need` are found. -/
def freshAsidsFrom (st : SystemState) : Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | 0, _, _ + 1 => false
  | fuel + 1, n, need + 1 =>
      if n < st.machine.maxASID then
        if (st.asidTable[SeLe4n.ASID.ofNat n]?).isNone then freshAsidsFrom st fuel (n + 1) need
        else freshAsidsFrom st fuel (n + 1) (need + 1)
      else false

/-- **Whether the ASID table holds an ASID for every VSpace root of a window of
`count`**: `count` free ASIDs, the ones the roots take in turn
(`CarveRequest.atState`).  Every other kind needs none.  The model's own
check: seL4 assigns a root its ASID later, through an ASID pool. -/
def CarveRequest.windowAdmissible (st : SystemState) (count : Nat) : CarveRequest → Bool
  | .vspaceRoot _ => freshAsidsFrom st st.machine.maxASID 1 count
  | _ => true

-- ============================================================================
-- The kernel heap a window takes
-- ============================================================================

/-- **The heap the resizes of a Robin Hood table take over `inserts` new keys**,
over-approximated from its size `size` and capacity `capacity`: none while the
load after the last new key stays below the insert's 75% check; otherwise, for
each of the `size + inserts` keys, eight slots.  An insert resizes a table only
at that load and a resize doubles it (`rhInsertResizeHeapBytes`), so the last
table a window builds has under `8/3` slots per key and the tables it builds
total at most twice the last — under `16/3` slots per key.  The bound reads
only the window's own counts, so it is at least what any one carve's insert
resizes (`rhInsertResizeHeapBytes_le_window`), whatever the table's capacity
has grown to. -/
def rhWindowResizeHeapBytes (size capacity inserts : Nat) : Nat :=
  if (size + inserts) * 4 ≥ capacity * 3 then (size + inserts) * 8 * rhSlotHeapBytes else 0

/-- **What a window of `count` objects needs of the kernel heap**,
over-approximated once for all of them: the reserve, `count` carved objects,
and the resizes of the object table over `count` new objects — and of the ASID
table over `count` new ASIDs for VSpace roots.  It is at least what each carve
of the window asks (`CarveRequest.heapBytes`), so the heap admits every carve
of an admitted window. -/
def CarveRequest.windowHeapBytes (st : SystemState) (req : CarveRequest) (count : Nat) : Nat :=
  retypeHeapReserveBytes + count * req.objectHeapBytes
    + rhWindowResizeHeapBytes st.objects.size st.objects.capacity count
    + (match req with
       | .vspaceRoot _ => rhWindowResizeHeapBytes st.asidTable.size st.asidTable.capacity count
       | _ => 0)

/-- `CarveRequest.objectHeapBytes` of the words. -/
@[inline] def CarveRequest.objectHeapBytesW (k n : Nat) : Nat :=
  match k with
  | 2 => carvedVSpaceRootHeapBytes
  | 4 => carvedTcbHeapBytes
  | 7 => carvedObjectHeapBytes + cnodeSlotHeapBytes * 2 ^ (min n maxCSpaceDepth)
  | _ => carvedObjectHeapBytes

/-- `CarveRequest.windowHeapBytes` of the words. -/
@[inline] def CarveRequest.windowHeapBytesW (st : SystemState) (k n count : Nat) : Nat :=
  retypeHeapReserveBytes + count * CarveRequest.objectHeapBytesW k n
    + rhWindowResizeHeapBytes st.objects.size st.objects.capacity count
    + (match k with
       | 2 => rhWindowResizeHeapBytes st.asidTable.size st.asidTable.capacity count
       | _ => 0)

/-- `CarveRequest.windowAdmissible` of the words. -/
@[inline] def CarveRequest.windowAdmissibleW (st : SystemState) (k count : Nat) : Bool :=
  match k with
  | 2 => freshAsidsFrom st st.machine.maxASID 1 count
  | _ => true

theorem CarveRequest.windowHeapBytesW_eq (st : SystemState) (k n count : Nat)
    (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId) (asid : SeLe4n.ASID) :
    CarveRequest.windowHeapBytesW st k n count =
      (CarveRequest.ofWords k n dom core asid).windowHeapBytes st count := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  | _ + 9 => rfl

theorem CarveRequest.windowAdmissibleW_eq (st : SystemState) (k n count : Nat)
    (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId) (asid : SeLe4n.ASID) :
    CarveRequest.windowAdmissibleW st k count =
      (CarveRequest.ofWords k n dom core asid).windowAdmissible st count := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  | _ + 9 => rfl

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

/-- **The first refusal of the window's object ids** `ids i, ids (i + 1), …`
(`k` of them), `retypeFromUntyped`'s checks of each: not the untyped's own id,
held by no object, no interrupt node's reserved id, no child the untyped
records and no reserved id (an idle thread's, or the sentinel), and inside the
machine's physical address space.  The ids are the kernel's own draws
(`windowObjId`); these checks stand until the pools' freshness is proved. -/
def retypeWindowIdsRefusal (st : SystemState) (untypedId : SeLe4n.ObjId)
    (ids : Nat → SeLe4n.ObjId) (ut : UntypedObject) : Nat → Nat → Option KernelError
  | _, 0 => none
  | i, k + 1 =>
    if ids i = untypedId then some .childIdSelfOverwrite
    else if (st.getObject? (ids i)).isSome ||
        isIrqNodeObjId InterruptLineSet.capacity (ids i) ||
        !childrenNameNone (ids i) ut.children ||
        isIdleObjId (ids i) || (ids i).toNat == 0 then some .childIdCollision
    else if !objectIdInAddressSpace st.machine (ids i) then
      some .addressOutOfBounds
    else retypeWindowIdsRefusal st untypedId ids ut (i + 1) k

/-- **Every refusal of a window of `count` objects of kind `ty` and `size`
bytes**, read from the state it is handed, before any write: the invoked
capability (it must name an untyped; no right is asked of it), then seL4's checks in seL4's
order — every slot of the window empty, then the untyped (the reset's own
refusal, the region holding all `count` objects from the rounded free index,
`seL4_NotEnoughMemory`, and the device rule) — then the model's: the id range
the untyped lies in holding `count` free ids (`drawableObjIds`, its label's
quota), every object id the window draws, the object store's capacity for `count` more objects, the VSpace roots'
ASIDs (`asidsOk`) and the kernel heap for all of them (`heapOk`).
`none` is an admitted window. -/
@[inline] def untypedRetypeWindowRefusalWith (st : SystemState) (src dst : CSpaceAddr)
    (ty : KernelObjectType) (size : Nat) (asidsOk heapOk : Bool)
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
            some (.untypedRegionExhausted (ut.regionSize - retypeFreeIndex st src utCap).toUInt64)
          else if ut.isDevice && !ty.deviceBackable then some .untypedDeviceRestriction
          else if size < objectTypeAllocSize ty then some .untypedAllocSizeTooSmall
          else if drawableObjIds st.idPools untypedId < count then
            some .objectStoreCapacityExceeded
          else
            match retypeWindowIdsRefusal st untypedId (windowObjId st.idPools untypedId) ut 0
                count with
            | some e => some e
            | none =>
              if maxObjects < st.objects.size + count then some .objectStoreCapacityExceeded
              else if !asidsOk then some .resourceExhausted
              else if !heapOk then
                some (.untypedRegionExhausted st.machine.kernelHeapFreeBytes.toUInt64)
              else none
    | _ => some (.invalidCapability 0)

/-- **Every refusal of a window of `count` objects `req` names**
(`untypedRetypeWindowRefusalWith` at the request's kind and size, its ASIDs and
its heap). -/
def untypedRetypeWindowRefusal (st : SystemState) (src dst : CSpaceAddr)
    (req : CarveRequest) (count : Nat) : Option KernelError :=
  untypedRetypeWindowRefusalWith st src dst req.objectType req.size
    (req.windowAdmissible st count)
    (decide (req.windowHeapBytes st count ≤ st.machine.kernelHeapFreeBytes)) count

/-- `untypedRetypeWindowRefusal` read off the request's words. -/
@[inline] def untypedRetypeWindowRefusalCode (st : SystemState) (src dst : CSpaceAddr)
    (k n count : Nat) : Option KernelError :=
  untypedRetypeWindowRefusalWith st src dst (CarveRequest.objectTypeW k)
    (CarveRequest.sizeW k n) (CarveRequest.windowAdmissibleW st k count)
    (decide (CarveRequest.windowHeapBytesW st k n count ≤ st.machine.kernelHeapFreeBytes)) count

theorem untypedRetypeWindowRefusalCode_eq (st : SystemState) (src dst : CSpaceAddr)
    (k n count : Nat) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (asid : SeLe4n.ASID) :
    untypedRetypeWindowRefusalCode st src dst k n count =
      untypedRetypeWindowRefusal st src dst (CarveRequest.ofWords k n dom core asid)
        count := by
  unfold untypedRetypeWindowRefusalCode untypedRetypeWindowRefusal
  rw [CarveRequest.objectTypeW_eq k n dom core asid, CarveRequest.sizeW_eq k n dom core asid,
    CarveRequest.windowAdmissibleW_eq st k n count dom core asid,
    CarveRequest.windowHeapBytesW_eq st k n count dom core asid]

-- ============================================================================
-- The carves
-- ============================================================================

/-- **The window's carves** `i, i + 1, …` (`k` of them), seL4's
`invokeUntyped_Retype`: object `i` carved at the state the carves before it
left (`untypedRetypePerformAt` of `req.atState`), its id `ids i` and its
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
        (req.atState st) then
      untypedRetypeWindowWrites src dst ids req (i + 1) k
        (untypedRetypePerformAt src (retypeChildSlot dst i) (ids i)
          (req.atState st) st)
    else st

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
          retypeFromUntypedWrites, setCapFreeIndex, storedState_idPools]
      · rfl
    · rfl
  · rfl

/-- **The window's carves leave the id pools as they were.** -/
theorem untypedRetypeWindowWrites_idPools (src dst : CSpaceAddr) (ids : Nat → SeLe4n.ObjId)
    (req : CarveRequest) : ∀ (i k : Nat) (st : SystemState),
    (untypedRetypeWindowWrites src dst ids req i k st).idPools = st.idPools
  | _, 0, _ => rfl
  | i, k + 1, st => by
    unfold untypedRetypeWindowWrites
    split
    · rw [untypedRetypeWindowWrites_idPools src dst ids req (i + 1) k,
        untypedRetypePerformAt_idPools]
    · rfl

/-- **A chain of successful carves** from one state to another: what a window
writes (`untypedRetypeWindowWrites_chain`).  An invariant every single carve
keeps is kept by the chain (`RetypeCarveChain.preserves`). -/
inductive RetypeCarveChain : SystemState → SystemState → Prop
  | done (st : SystemState) : RetypeCarveChain st st
  | carve {st st1 st' : SystemState} (src dst : CSpaceAddr) (childId : SeLe4n.ObjId)
      (req : CarveRequest) (h : untypedRetypeObject src childId dst req st = .ok ((), st1))
      (rest : RetypeCarveChain st1 st') : RetypeCarveChain st st'

/-- **A carve keeps the object table well formed**: its stores, the scrub
(which moves no object), the capability's insert and the derivation edge each
do. -/
theorem untypedRetypeObject_preserves_objects_invExt {src dst : CSpaceAddr}
    {childId : SeLe4n.ObjId} {req : CarveRequest} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    st'.objects.invExt := by
  obtain ⟨utCap, untypedId, ut, st1, st2, _, _, _, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hInv hStep
  obtain ⟨_, _, _, stUt, _, stCh, _, _, _, _, _, _, _, _, _, _, _, hStUt, hStCh, _, hStIdx⟩ :=
    retypeFromUntyped_ok_stores st st1 src untypedId childId _ _ hInv hRt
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
    (hKeep : ∀ {src dst childId req s s1}, P s →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → P s1)
    (hStep : ∀ {src dst childId req s s1}, P s →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → R s s1)
    {st st' : SystemState} (h : RetypeCarveChain st st') (hP : P st) : R st st' := by
  induction h with
  | done s => exact hRefl s
  | carve src dst childId req hC _ ih => exact hTrans (hStep hP hC) (ih (hKeep hP hC))

/-- **An invariant every single carve keeps, the chain keeps.** -/
theorem RetypeCarveChain.preserves {P : SystemState → Prop}
    (hKeep : ∀ {src dst childId req s s1}, P s →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → P s1)
    {st st' : SystemState} (h : RetypeCarveChain st st') (hP : P st) : P st' := by
  induction h with
  | done _ => exact hP
  | carve _ _ _ _ hC _ ih => exact ih (hKeep hP hC)

/-- **Every write a window makes is a successful carve.** -/
theorem untypedRetypeWindowWrites_chain (src dst : CSpaceAddr) (ids : Nat → SeLe4n.ObjId)
    (req : CarveRequest) : ∀ (i k : Nat) (st : SystemState),
    RetypeCarveChain st (untypedRetypeWindowWrites src dst ids req i k st)
  | _, 0, st => .done st
  | i, k + 1, st => by
    unfold untypedRetypeWindowWrites
    split
    · next hA =>
      exact .carve src (retypeChildSlot dst i) (ids i) (req.atState st)
        (untypedRetypeObject_of_admitted hA)
        (untypedRetypeWindowWrites_chain src dst ids req (i + 1) k _)
    · exact .done st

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
    (hKeep : ∀ {src dst childId req s s1}, P s →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → P s1)
    (hStep : ∀ {src dst childId req s s1}, P s →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → R s s1)
    (hDraw : ∀ {s : SystemState} (pools : Array ObjIdPool), P s → R s { s with idPools := pools })
    {st st' : SystemState} (h : RetypeWindowSteps st st') (hP : P st) : R st st' := by
  cases h with
  | mk chain pools =>
    exact hTrans (chain.rel hRefl hTrans hKeep hStep hP) (hDraw pools (chain.preserves hKeep hP))

/-- **An invariant every single carve and the draw keep, the window keeps.** -/
theorem RetypeWindowSteps.preserves {P : SystemState → Prop}
    (hKeep : ∀ {src dst childId req s s1}, P s →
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

/-- **A window's result is a chain of successful carves and a draw.** -/
theorem untypedRetypeWindowResult_steps (src dst : CSpaceAddr) (req : CarveRequest) (count : Nat)
    (st : SystemState) : RetypeWindowSteps st (untypedRetypeWindowResult src dst req count st) :=
  .mk (untypedRetypeWindowWrites_chain src dst _ req 0 count st) _

-- ============================================================================
-- The window as compiled
-- ============================================================================

/-- `untypedRetypeAdmittedCode` is the admission of the request its words name. -/
theorem untypedRetypeAdmittedCode_eq_ofWords (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (k n : Nat) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (asid : SeLe4n.ASID) :
    untypedRetypeAdmittedCode st src dst childId k n asid =
      untypedRetypeAdmittedAt st src dst childId (CarveRequest.ofWords k n dom core asid) := by
  unfold untypedRetypeAdmittedCode untypedRetypeAdmittedAt
  rw [CarveRequest.heapAdmittedW_eq k n dom core asid, CarveRequest.admissibleW_eq k n dom core asid,
    CarveRequest.objectTypeW_eq k n dom core asid, CarveRequest.sizeW_eq k n dom core asid]

/-- **The window's carves as compiled**: `untypedRetypeWindowWrites` read off
the request's words — the kind `k`, the size `n`, a thread's domain and core
and a root's ASID word — with each slot as words, each id the `i`-th free id of
the range the untyped `untypedId` lies in, read from the pools of the state the
carve is made in (no carve changes them, `untypedRetypePerformAt_idPools`),
each carve's admission and writes the single carve's compiled forms
(`untypedRetypeAdmittedCode`, `untypedRetypePerformCode`), and a root's ASID
the least free one at the state it is carved in (`CarveRequest.asidAtW`).  It
builds no request, slot reference or list: each carve allocates only what its
own object and capability take (`untypedRetypeWindowCode_eq`).  The carve's
admission it reads is never false behind an admitted window on a store whose
tables are well formed (`untypedRetypeWindow_admitsEveryCarve`); it is read so
that this form is the window's writes on every state, which is what lets the
dispatch use it without a proof of those invariants in hand. -/
def untypedRetypeWindowCode (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (untypedId : SeLe4n.ObjId)
    (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (asid : SeLe4n.ASID) : Nat → Nat → SystemState → SystemState
  | _, 0, st => st
  | i, c + 1, st =>
    if untypedRetypeAdmittedCode st ⟨srcCnode, srcSlot⟩
        ⟨dstCnode, SeLe4n.Slot.ofNat (dstSlot.toNat + i)⟩ (windowObjId st.idPools untypedId i)
        k n (CarveRequest.asidAtW st k asid) then
      untypedRetypeWindowCode srcCnode srcSlot dstCnode dstSlot untypedId k n dom core asid
        (i + 1) c
        (untypedRetypePerformCode srcCnode srcSlot dstCnode (SeLe4n.Slot.ofNat (dstSlot.toNat + i))
          (windowObjId st.idPools untypedId i) k n dom core (CarveRequest.asidAtW st k asid) st)
    else st

/-- **The compiled carves are the window's**, at the pools of the state the
window starts in. -/
theorem untypedRetypeWindowCode_eq_ofWords (src dst : CSpaceAddr) (untypedId : SeLe4n.ObjId)
    (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (asid : SeLe4n.ASID) (pools : Array ObjIdPool) : ∀ (i c : Nat) (st : SystemState),
    st.idPools = pools →
    untypedRetypeWindowCode src.cnode src.slot dst.cnode dst.slot untypedId k n dom core asid i c
        st =
      untypedRetypeWindowWrites src dst (windowObjId pools untypedId)
        (CarveRequest.ofWords k n dom core asid) i c st
  | _, 0, _, _ => rfl
  | i, c + 1, st, hP => by
    unfold untypedRetypeWindowCode untypedRetypeWindowWrites
    rw [hP]
    have hA := untypedRetypeAdmittedCode_eq_ofWords st src (retypeChildSlot dst i)
      (windowObjId pools untypedId i) k n dom core (CarveRequest.asidAtW st k asid)
    have hPf := untypedRetypePerformCode_eq_words src.cnode src.slot dst.cnode
      (SeLe4n.Slot.ofNat (dst.slot.toNat + i)) (windowObjId pools untypedId i) k n dom core
      (CarveRequest.asidAtW st k asid) st
    rw [CarveRequest.ofWords_asidAtW] at hA hPf
    simp only [retypeChildSlot] at hA hPf ⊢
    have hW := untypedRetypePerformAt_eq_words src (retypeChildSlot dst i)
      (windowObjId pools untypedId i) ((CarveRequest.ofWords k n dom core asid).atState st) st
    simp only [retypeChildSlot] at hW
    rw [hA, hPf, ← hW]
    split
    · exact untypedRetypeWindowCode_eq_ofWords src dst untypedId k n dom core asid pools (i + 1) c _
        (by rw [untypedRetypePerformAt_idPools]; exact hP)
    · rfl

/-- **An admitted window as compiled**: its carves (`untypedRetypeWindowCode`)
at the untyped the invoked capability names, then the draw of their ids, read
off the pools the carves leave (the ones they were handed), so a uniquely held
state's pools are popped in place. -/
@[inline] def untypedRetypeWindowResultCode (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (k n : Nat) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (asid : SeLe4n.ASID) (count : Nat)
    (st : SystemState) : SystemState :=
  let untypedId := windowUntypedId st ⟨srcCnode, srcSlot⟩
  let s := untypedRetypeWindowCode srcCnode srcSlot dstCnode dstSlot untypedId k n dom core asid 0
    count st
  { s with idPools := drawObjIds s.idPools untypedId count }

/-- **The compiled window is the window's result**, at a request's own words. -/
theorem untypedRetypeWindowResultCode_eq (src dst : CSpaceAddr)
    (dom0 : SeLe4n.DomainId) (core0 : SeLe4n.Kernel.Concurrency.CoreId) (asid0 : SeLe4n.ASID)
    (req : CarveRequest) (count : Nat) (st : SystemState) :
    untypedRetypeWindowResultCode src.cnode src.slot dst.cnode dst.slot req.kindWord req.sizeWord
        (req.domainWord dom0) (req.coreWord core0) (req.asidWord asid0) count st =
      untypedRetypeWindowResult src dst req count st := by
  unfold untypedRetypeWindowResultCode untypedRetypeWindowResult
  have hW := untypedRetypeWindowCode_eq_ofWords src dst (windowUntypedId st src) req.kindWord
    req.sizeWord (req.domainWord dom0) (req.coreWord core0) (req.asidWord asid0) st.idPools 0
    count st rfl
  rw [CarveRequest.ofWords_words] at hW
  simp only
  rw [hW, untypedRetypeWindowWrites_idPools]

/-- **The compiled refusal is the window's**, at a request's own words. -/
theorem untypedRetypeWindowRefusalCode_eq_req (st : SystemState) (src dst : CSpaceAddr)
    (dom0 : SeLe4n.DomainId) (core0 : SeLe4n.Kernel.Concurrency.CoreId)
    (asid0 : SeLe4n.ASID) (req : CarveRequest) (count : Nat) :
    untypedRetypeWindowRefusalCode st src dst req.kindWord req.sizeWord count =
      untypedRetypeWindowRefusal st src dst req count := by
  rw [untypedRetypeWindowRefusalCode_eq st src dst _ _ count (req.domainWord dom0)
    (req.coreWord core0) (req.asidWord asid0), CarveRequest.ofWords_words]

end SeLe4n.Kernel
