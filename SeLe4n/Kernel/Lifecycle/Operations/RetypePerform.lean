-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.Operations.ScrubAndUntyped

/-!
# The carve split into its checks and its writes

WS-ZA ZA5.4: `untypedRetypeObject` as seL4 splits `Untyped_Retype` into
`decodeUntypedInvocation` and `invokeUntyped`.  `untypedRetypeAdmittedAt` is
every refusal the carve makes, read from the state it is handed before anything
is written; `untypedRetypePerformAt` is the carve's writes, total.  An admitted
carve is its writes (`untypedRetypeObject_of_admitted`), so the dispatcher hands
the state to the writes alone and every table they write is written in place.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **A carve the kernel heap cannot hold is not admitted**, so the compiled
dispatch (`RefusalCarrying.ofChecked`) never runs its writes and answers the
carve's own refusal (`untypedRetypeObject_heapRefused`) in the state it was
handed. -/
theorem untypedRetypeAdmittedAt_heapRefused {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st : SystemState} (hHeap : req.heapAdmitted st = false) :
    untypedRetypeAdmittedAt st src dst childId req = false := by
  unfold untypedRetypeAdmittedAt
  simp only [hHeap, Bool.false_and]

/-- The split carve, refused by the heap: its checks fail, so its writes never
run, and the refusal is the carve's own, in the state it was handed — asked
after every other check, and carrying the issuing untyped's own bytes left
(`untypedMemoryLeft`), never the kernel heap's free bytes. -/
theorem untypedRetypeOfChecked_heapRefused {src dst : CSpaceAddr}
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
    (hHeap : req.heapAdmitted st = false) :
    RefusalCarrying.ofChecked (untypedRetypeAdmittedAt st src dst childId req)
        (untypedRetypePerformAt src dst childId req)
        (untypedRetypeObject src childId dst req) st =
      .error (.untypedRegionExhausted (untypedMemoryLeft st src cap ut), st) := by
  unfold RefusalCarrying.ofChecked
  rw [untypedRetypeAdmittedAt_heapRefused hHeap,
    untypedRetypeObject_heapRefused hLk hTgt hUt hDst hDev hExt hSize hReset hRoom hHeap]
  rfl

/-- WS-ZA ZA5.4: `CarveRequest.scrub` with the carved page's base and memory
kind read as words, so the scrub builds no frame record. -/
@[inline] def CarveRequest.scrubAt (st : SystemState) (base : SeLe4n.PAddr) (isDevice : Bool) :
    CarveRequest → SystemState
  | .frame =>
      if isDevice then st
      else { st with
              machine := SeLe4n.zeroMemoryRange st.machine base SeLe4n.pageBytes
              physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained
                (SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage base)
              physicalWritesDrained := false }
  | .untyped _ => st
  | .vspaceRoot =>
      { st with
          machine := SeLe4n.zeroMemoryRange st.machine base SeLe4n.pageBytes
          physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained
            (SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage base)
          physicalWritesDrained := false }
  | .pageTable =>
      { st with
          machine := SeLe4n.zeroMemoryRange st.machine base SeLe4n.pageBytes
          physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained
            (SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage base)
          physicalWritesDrained := false }
  | .tcb _ _ | .endpoint | .notification | .cnode _ _ | .reply | .schedContext _ => st
  | .asidPool _ => st

/-- WS-SX SX53.2 part 8: **the capability a request hands back, written into
slot `slot` of `cn`** over the slot's own record (`CNode.insertObjectCap`, and
for a pool `CNode.insertAsidPoolCap`), so the carve allocates no capability
record when the slot kept one (`insertCap_eq`). -/
@[inline] def CarveRequest.insertCap (req : CarveRequest) (cn : CNode) (slot : SeLe4n.Slot)
    (childId : SeLe4n.ObjId) : CNode :=
  match req with
  | .asidPool _ => cn.insertAsidPoolCap slot childId req.rights
  | _ => cn.insertObjectCap slot childId req.rights

theorem CarveRequest.insertCap_eq (req : CarveRequest) (cn : CNode) (slot : SeLe4n.Slot)
    (childId : SeLe4n.ObjId) :
    req.insertCap cn slot childId = cn.insert slot (req.capability childId) := by
  cases req <;>
    simp only [CarveRequest.insertCap, CNode.insertObjectCap_eq_insert,
      CNode.insertAsidPoolCap_eq_insert] <;> rfl

theorem CarveRequest.scrub_eq_scrubAt (st : SystemState) (ut : UntypedObject) (idx : Nat)
    (req : CarveRequest) :
    req.scrub st ut idx = req.scrubAt st (untypedNextFrame ut idx).base ut.isDevice := by
  cases req <;> rfl

/-- WS-ZA ZA5.4: `untypedRetypePerformAt` as compiled.  Everything the carve
reads of the untyped and of the invoked capability — the free index, the new
object, the page's base and kind — is read before either is written, so the
untyped records its child in its slot (`storeUntypedWith`) and the capability
takes its advanced index in its own cell (`CNode.setFreeIndexCells`); the scrub
reads words (`CarveRequest.scrubAt`), and the new capability goes into its
slot's own record (`CNode.insertObjectCap`). -/
def untypedRetypePerformWords (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (childId : SeLe4n.ObjId)
    (req : CarveRequest) (st : SystemState) : SystemState :=
  match SystemState.lookupSlotCap st ⟨srcCnode, srcSlot⟩ with
  | some utCap =>
    match utCap.target with
    | .object untypedId =>
      match st.getUntyped? untypedId with
      | some ut =>
        let idx := req.carveIndex ut (retypeFreeIndex st ⟨srcCnode, srcSlot⟩ utCap)
        let newObj := req.object untypedId childId ut idx
        let base := (untypedNextFrame ut idx).base
        let isDevice := ut.isDevice
        let size := req.size
        let st1 := st.storeUntypedWith untypedId (·.allocated idx childId size)
        let st2 := storedState childId newObj st1
        let st3 := st2.storeCNodeWith srcCnode (·.setFreeIndexCells srcSlot (idx + size))
        ((req.scrubAt st3 base isDevice).storeCNodeWith dstCnode
          (req.insertCap · dstSlot childId)).cdtAddChild
            ⟨srcCnode, srcSlot⟩ ⟨dstCnode, dstSlot⟩ .retype
      | none => st
    | _ => st
  | none => st

/-- `untypedRetypePerformAt` is its words form, with the slots handed on as
words. -/
theorem untypedRetypePerformAt_eq_words (src dst : CSpaceAddr) (childId : SeLe4n.ObjId)
    (req : CarveRequest) (st : SystemState) :
    untypedRetypePerformAt src dst childId req st =
      untypedRetypePerformWords src.cnode src.slot dst.cnode dst.slot childId req st := by
  obtain ⟨sc, ss⟩ := src
  obtain ⟨dc, ds⟩ := dst
  unfold untypedRetypePerformAt untypedRetypePerformWords
  dsimp only
  cases hL : SystemState.lookupSlotCap st ⟨sc, ss⟩ with
  | none => rfl
  | some utCap =>
    dsimp only
    cases hT : utCap.target with
    | object untypedId =>
      dsimp only
      cases hU : st.getUntyped? untypedId with
      | none => rfl
      | some ut =>
        have hObj : st.objects[untypedId]? = some (.untyped ut) :=
          (SystemState.getUntyped?_eq_some_iff st untypedId ut).mp hU
        dsimp only
        unfold untypedStageWrites
        rw [CarveRequest.scrub_eq_scrubAt]
        have hS := SystemState.storeObject_untyped_eq_storeUntypedWith hObj
          (·.allocated (req.carveIndex ut (retypeFreeIndex st ⟨sc, ss⟩ utCap)) childId req.size)
        rw [setCapFreeIndex_eq_impl]
        unfold setCapFreeIndexImpl
        have hF : ∀ cn : CNode, req.insertCap cn ds childId =
            cn.insert ds (req.capability childId) := fun cn => req.insertCap_eq cn ds childId
        simp only [storedState, hS, hF]
    | _ => rfl

/-! ## The carve read from its request's words

WS-ZA ZA6.35: a decoded request is words, as seL4's `decodeUntypedInvocation`
hands `invokeUntyped` the object type and size it read from the message
registers: the kind's code, the size, and the thread's domain and core.  The compiled dispatch carries the words and reads each function of
the request off them, so it builds no request (`untypedRetypePerformCode_eq`,
`untypedRetypeAdmittedCode_eq`). -/

/-- The request the words name: kind `k` (0 frame, 1 untyped, 2 VSpace root,
3 page table, 4 thread, 5 endpoint, 6 notification, 7 CNode, 8 reply, 10 ASID
pool — the MakePool's, which the retype decode never names — and 9 and every
other code scheduling context), size or radix `n` (a pool's table slot), and a
thread's `dom` and `core`.  A CNode's radix is read below `maxCSpaceDepth`. -/
def CarveRequest.ofWords (k n : Nat) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) : CarveRequest :=
  match k with
  | 0 => .frame
  | 1 => .untyped n
  | 2 => .vspaceRoot
  | 3 => .pageTable
  | 4 => .tcb dom core
  | 5 => .endpoint
  | 6 => .notification
  | 7 => .cnode (min n maxCSpaceDepth) (Nat.min_le_right _ _)
  | 8 => .reply
  | 10 => .asidPool n
  | _ => .schedContext n

/-- A request's kind code. -/
def CarveRequest.kindWord : CarveRequest → Nat
  | .frame => 0
  | .untyped _ => 1
  | .vspaceRoot => 2
  | .pageTable => 3
  | .tcb _ _ => 4
  | .endpoint => 5
  | .notification => 6
  | .cnode _ _ => 7
  | .reply => 8
  | .schedContext _ => 9
  | .asidPool _ => 10

/-- A request's size or radix word (`0` for a fixed-size kind). -/
def CarveRequest.sizeWord : CarveRequest → Nat
  | .untyped b => b
  | .cnode r _ => r
  | .schedContext b => b
  | .asidPool k => k
  | _ => 0

/-- A request's domain word (`dom0` for a kind other than a thread). -/
def CarveRequest.domainWord (dom0 : SeLe4n.DomainId) : CarveRequest → SeLe4n.DomainId
  | .tcb d _ => d
  | _ => dom0

/-- A request's core word (`core0` for a kind other than a thread). -/
def CarveRequest.coreWord (core0 : SeLe4n.Kernel.Concurrency.CoreId) :
    CarveRequest → SeLe4n.Kernel.Concurrency.CoreId
  | .tcb _ c => c
  | _ => core0

/-- **A request is the request its words name.** -/
theorem CarveRequest.ofWords_words (dom0 : SeLe4n.DomainId)
    (core0 : SeLe4n.Kernel.Concurrency.CoreId) (req : CarveRequest) :
    CarveRequest.ofWords req.kindWord req.sizeWord (req.domainWord dom0) (req.coreWord core0)
      = req := by
  cases req with
  | cnode r h =>
    simp only [ofWords, kindWord, sizeWord]
    congr 1
    exact Nat.min_eq_left h
  | _ => rfl

/-- `CarveRequest.objectType` of the words. -/
@[inline] def CarveRequest.objectTypeW (k : Nat) : KernelObjectType :=
  match k with
  | 0 => .frame | 1 => .untyped | 2 => .vspaceRoot | 3 => .pageTable | 4 => .tcb
  | 5 => .endpoint | 6 => .notification | 7 => .cnode | 8 => .reply | 10 => .asidPool
  | _ => .schedContext

/-- `CarveRequest.size` of the words. -/
@[inline] def CarveRequest.sizeW (k n : Nat) : Nat :=
  match k with
  | 0 => SeLe4n.pageBytes | 1 => 2 ^ n | 2 => SeLe4n.pageBytes | 3 => SeLe4n.pageBytes
  | 4 => objectTypeAllocSize .tcb | 5 => objectTypeAllocSize .endpoint
  | 6 => objectTypeAllocSize .notification
  | 7 => 2 ^ (min n maxCSpaceDepth + cnodeSlotBits)
  | 8 => objectTypeAllocSize .reply | 10 => objectTypeAllocSize .asidPool | _ => 2 ^ n

/-- `CarveRequest.rights` of the words. -/
@[inline] def CarveRequest.rightsW (k : Nat) : AccessRightSet :=
  match k with
  | 0 => AccessRightSet.ofList [.read, .write, .grant]
  | 1 => AccessRightSet.ofList [.read, .write, .retype]
  | 2 => AccessRightSet.ofList [.read, .write]
  | 3 => AccessRightSet.ofList [.read, .write]
  | 10 => AccessRightSet.ofList [.write]
  | _ => kernelObjectRights

/-- `CarveRequest.objectImpl` of the words: the object built with its cells. -/
@[inline] def CarveRequest.objectW (untypedId childId : SeLe4n.ObjId) (ut : UntypedObject)
    (idx k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId) :
    KernelObject :=
  match k with
  | 0 => .frame (untypedNextFrame ut idx)
  | 1 => .untyped (untypedNextChild ut idx untypedId n)
  | 2 => (KernelObject.vspaceRoot (untypedNextVSpaceRoot ut idx)).unshareFresh
  | 3 => .pageTable (untypedNextPageTable ut idx)
  | 4 => (KernelObject.tcb (carvedTcb childId dom core)).unshareFresh
  | 5 => (KernelObject.endpoint (Endpoint.ofQueues {} {})).unshareFresh
  | 6 => (KernelObject.notification ({ state := .idle } : Notification)).unshareFresh
  | 7 => .cnode (carvedCNode (min n maxCSpaceDepth))
  | 8 => .reply (SeLe4n.Kernel.Reply.empty (SeLe4n.ReplyId.ofObjId childId))
  | 10 => .asidPool { slot := n, entries := AsidPoolTable.freshPool asidPoolSize }
  | _ => .schedContext (SeLe4n.Kernel.SchedContext.empty (SeLe4n.SchedContextId.ofObjId childId))

/-- `CarveRequest.scrubAt` of the words. -/
@[inline] def CarveRequest.scrubAtW (st : SystemState) (base : SeLe4n.PAddr) (isDevice : Bool)
    (k : Nat) : SystemState :=
  match k with
  | 0 =>
      if isDevice then st
      else { st with
              machine := SeLe4n.zeroMemoryRange st.machine base SeLe4n.pageBytes
              physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained
                (SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage base)
              physicalWritesDrained := false }
  | 2 | 3 =>
      { st with
          machine := SeLe4n.zeroMemoryRange st.machine base SeLe4n.pageBytes
          physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained
            (SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage base)
          physicalWritesDrained := false }
  | _ => st

/-- `CarveRequest.heapAdmitted` of the words. -/
@[inline] def CarveRequest.heapAdmittedW (st : SystemState) (k n : Nat) : Bool :=
  decide (retypeHeapReserveBytes +
      (match k with
       | 2 => carvedVSpaceRootHeapBytes
       -- `carvedPageTableHeapBytes` (`carvedPageTableHeapBytes_eq`), as a literal
       | 3 => 13312
       | 4 => carvedTcbHeapBytes
       | 7 => carvedObjectHeapBytes + cnodeSlotHeapBytes * 2 ^ (min n maxCSpaceDepth)
       | 10 => carvedAsidPoolHeapBytes
       | _ => carvedObjectHeapBytes)
      + rhInsertResizeHeapBytes st.objects ≤ st.machine.kernelHeapFreeBytes)

section CarveWords
variable (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)

theorem CarveRequest.objectTypeW_eq :
    CarveRequest.objectTypeW k = (CarveRequest.ofWords k n dom core).objectType := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | _ + 11 => rfl

theorem CarveRequest.sizeW_eq :
    CarveRequest.sizeW k n = (CarveRequest.ofWords k n dom core).size := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | _ + 11 => rfl

theorem CarveRequest.objectW_eq (untypedId childId : SeLe4n.ObjId) (ut : UntypedObject)
    (idx : Nat) :
    CarveRequest.objectW untypedId childId ut idx k n dom core =
      (CarveRequest.ofWords k n dom core).object untypedId childId ut idx := by
  rw [CarveRequest.object_eq_impl]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | _ + 11 => rfl

theorem CarveRequest.scrubAtW_eq (st : SystemState) (base : SeLe4n.PAddr) (isDevice : Bool) :
    CarveRequest.scrubAtW st base isDevice k =
      (CarveRequest.ofWords k n dom core).scrubAt st base isDevice := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | _ + 11 => rfl

/-- `CarveRequest.insertCap` of the words. -/
@[inline] def CarveRequest.insertCapW (cn : CNode) (slot : SeLe4n.Slot) (childId : SeLe4n.ObjId)
    (k : Nat) : CNode :=
  match k with
  | 10 => cn.insertAsidPoolCap slot childId (CarveRequest.rightsW k)
  | _ => cn.insertObjectCap slot childId (CarveRequest.rightsW k)

theorem CarveRequest.insertCapW_eq (cn : CNode) (slot : SeLe4n.Slot) (childId : SeLe4n.ObjId) :
    CarveRequest.insertCapW cn slot childId k =
      (CarveRequest.ofWords k n dom core).insertCap cn slot childId := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | _ + 11 => rfl

/-- **The capability write of the words, one CNode store per kind of
capability**: the kind is read before the store, so each store's write is a
single cell write over the CNode it is handed, and the CNode's object record is
reused in place (`storeCapW_eq`).  Matching on the kind inside the store would
leave one branch without the record it reuses, and every carve of an object
kind would then build a new object record for the CNode. -/
@[inline] def CarveRequest.storeCapW (st : SystemState) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (childId : SeLe4n.ObjId) (k : Nat) : SystemState :=
  if k = 10 then st.storeCNodeWith cnode (·.insertAsidPoolCap slot childId (CarveRequest.rightsW 10))
  else st.storeCNodeWith cnode (·.insertObjectCap slot childId (CarveRequest.rightsW k))

theorem CarveRequest.storeCapW_eq (st : SystemState) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (childId : SeLe4n.ObjId) :
    CarveRequest.storeCapW st cnode slot childId k =
      st.storeCNodeWith cnode (CarveRequest.insertCapW · slot childId k) := by
  unfold CarveRequest.storeCapW CarveRequest.insertCapW
  by_cases hk : k = 10
  · subst hk; rfl
  · rw [if_neg hk]
    congr 1
    funext cn
    split
    · exact absurd rfl hk
    · rfl

theorem CarveRequest.heapAdmittedW_eq (st : SystemState) :
    CarveRequest.heapAdmittedW st k n = (CarveRequest.ofWords k n dom core).heapAdmitted st := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | _ + 11 => rfl

end CarveWords

/-- **`untypedRetypePerformWords` read off the request's words**, so no request
is built: the compiled carve's writes. -/
def untypedRetypePerformCode (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (childId : SeLe4n.ObjId)
    (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (st : SystemState) : SystemState :=
  match SystemState.lookupSlotCap st ⟨srcCnode, srcSlot⟩ with
  | some utCap =>
    match utCap.target with
    | .object untypedId =>
      match st.getUntyped? untypedId with
      | some ut =>
        let size := CarveRequest.sizeW k n
        let idx := alignedCarveIndex (CarveRequest.objectTypeW k) size ut
          (retypeFreeIndex st ⟨srcCnode, srcSlot⟩ utCap)
        let newObj := CarveRequest.objectW untypedId childId ut idx k n dom core
        let base := (untypedNextFrame ut idx).base
        let isDevice := ut.isDevice
        let st1 := st.storeUntypedWith untypedId (·.allocated idx childId size)
        let st2 := storedState childId newObj st1
        let st3 := st2.storeCNodeWith srcCnode (·.setFreeIndexCells srcSlot (idx + size))
        (CarveRequest.storeCapW (CarveRequest.scrubAtW st3 base isDevice k) dstCnode dstSlot
          childId k).cdtAddChild
            ⟨srcCnode, srcSlot⟩ ⟨dstCnode, dstSlot⟩ .retype
      | none => st
    | _ => st
  | none => st

theorem untypedRetypePerformCode_eq_words (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (childId : SeLe4n.ObjId)
    (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (st : SystemState) :
    untypedRetypePerformCode srcCnode srcSlot dstCnode dstSlot childId k n dom core st =
      untypedRetypePerformWords srcCnode srcSlot dstCnode dstSlot childId
        (CarveRequest.ofWords k n dom core) st := by
  unfold untypedRetypePerformCode untypedRetypePerformWords
  simp only [CarveRequest.storeCapW_eq, CarveRequest.carveIndex, ← CarveRequest.objectTypeW_eq k n dom core,
    ← CarveRequest.sizeW_eq k n dom core, ← CarveRequest.objectW_eq k n dom core,
    ← CarveRequest.scrubAtW_eq k n dom core, ← CarveRequest.insertCapW_eq k n dom core]

/-- **The compiled carve's writes are the carve's**, given the request's
words. -/
theorem untypedRetypePerformCode_eq (src dst : CSpaceAddr) (childId : SeLe4n.ObjId)
    (dom0 : SeLe4n.DomainId) (core0 : SeLe4n.Kernel.Concurrency.CoreId)
    (req : CarveRequest) (st : SystemState) :
    untypedRetypePerformCode src.cnode src.slot dst.cnode dst.slot childId req.kindWord
        req.sizeWord (req.domainWord dom0) (req.coreWord core0) st =
      untypedRetypePerformAt src dst childId req st := by
  rw [untypedRetypePerformCode_eq_words, CarveRequest.ofWords_words, untypedRetypePerformAt_eq_words]

/-- **`untypedRetypeAdmittedAt` read off the request's words.** -/
@[inline] def untypedRetypeAdmittedCode (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (k n : Nat) : Bool :=
  CarveRequest.heapAdmittedW st k n &&
  match SystemState.lookupSlotCap st src with
  | some utCap =>
    match utCap.target with
    | .object untypedId =>
      match st.getUntyped? untypedId with
      | some ut =>
        cspaceDstAdmitted dst st &&
        untypedStageAdmitted st src.cnode src.slot utCap untypedId childId
          (CarveRequest.objectTypeW k) (CarveRequest.sizeW k n) ut
      | none => false
    | _ => false
  | none => false

theorem untypedRetypeAdmittedCode_eq (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (dom0 : SeLe4n.DomainId) (core0 : SeLe4n.Kernel.Concurrency.CoreId)
    (req : CarveRequest) :
    untypedRetypeAdmittedCode st src dst childId req.kindWord req.sizeWord =
      untypedRetypeAdmittedAt st src dst childId req := by
  conv => rhs; rw [← CarveRequest.ofWords_words dom0 core0 req]
  unfold untypedRetypeAdmittedCode untypedRetypeAdmittedAt
  simp only [← CarveRequest.heapAdmittedW_eq req.kindWord req.sizeWord (req.domainWord dom0)
      (req.coreWord core0),
    ← CarveRequest.objectTypeW_eq req.kindWord req.sizeWord (req.domainWord dom0)
      (req.coreWord core0),
    ← CarveRequest.sizeW_eq req.kindWord req.sizeWord (req.domainWord dom0)
      (req.coreWord core0)]
  cases SystemState.lookupSlotCap st src with
  | none => rfl
  | some utCap =>
    cases utCap.target with
    | object untypedId => cases st.getUntyped? untypedId <;> rfl
    | _ => rfl

/-- **`untypedRetypeRefusalWith` read off the request's words.** -/
@[inline] def untypedRetypeRefusalCode (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (k n : Nat) : KernelError :=
  untypedRetypeRefusalWith st src dst childId (CarveRequest.heapAdmittedW st k n)
    (CarveRequest.objectTypeW k) (CarveRequest.sizeW k n)

theorem untypedRetypeRefusalCode_eq (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (dom0 : SeLe4n.DomainId) (core0 : SeLe4n.Kernel.Concurrency.CoreId)
    (req : CarveRequest) :
    untypedRetypeRefusalCode st src dst childId req.kindWord req.sizeWord =
      untypedRetypeRefusalWith st src dst childId (req.heapAdmitted st)
        req.objectType req.size := by
  conv => rhs; rw [← CarveRequest.ofWords_words dom0 core0 req]
  unfold untypedRetypeRefusalCode
  rw [CarveRequest.heapAdmittedW_eq req.kindWord req.sizeWord (req.domainWord dom0)
      (req.coreWord core0),
    CarveRequest.objectTypeW_eq req.kindWord req.sizeWord (req.domainWord dom0)
      (req.coreWord core0),
    CarveRequest.sizeW_eq req.kindWord req.sizeWord (req.domainWord dom0)
      (req.coreWord core0)]

/-- The carve's heap check, read off the request's words. -/
theorem CarveRequest.heapAdmittedW_words (st : SystemState) (dom0 : SeLe4n.DomainId)
    (core0 : SeLe4n.Kernel.Concurrency.CoreId) (req : CarveRequest) :
    CarveRequest.heapAdmittedW st req.kindWord req.sizeWord = req.heapAdmitted st := by
  rw [CarveRequest.heapAdmittedW_eq req.kindWord req.sizeWord (req.domainWord dom0)
    (req.coreWord core0), CarveRequest.ofWords_words]
