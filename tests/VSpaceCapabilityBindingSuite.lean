-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.API
import SeLe4n.Kernel.Architecture.VSpace
import SeLe4n.Model.State
import SeLe4n.Testing.StateBuilder
import SeLe4n.Testing.InvariantChecks
import SeLe4n.Platform.Boot

/-!
# VSpace capability-binding suite (PR #845 review, P1)

Regression coverage for the confused-deputy defect in the VSpace syscall
dispatch arms.

## The defect

`syscallLookupCap` resolves a CPtr through the caller's CSpace and checks only
that the resolved capability carries the syscall's **required right**.  It never
tied that capability's *target* to the operand the syscall acts on.  The
`.vspaceMap` / `.vspaceUnmap` / `.vspaceUnifyInstruction` arms matched
`| .object _ =>`, discarding the object id, and then operated on an **ASID the
caller supplied in a message register**, resolved through the global
ASID table.

Authority therefore flowed from a name the caller chose rather than from the
capability it held.  A thread holding a writable capability to *any* object —
its own TCB — could unmap pages in an address space it had no capability for.

## The fix

`SeLe4n.Kernel.vspaceCapAuthorizesAsid` requires the capability to name the
VSpace root that `resolveAsidRoot` yields for the operand ASID, checked in each
arm before the transition runs.

## What this suite pins

Every scenario drives the **live** `dispatchSyscallChecked` path — CSpace resolution,
rights gate, and the new binding — rather than calling the transitions directly,
because the defect lived in dispatch and only dispatch can witness it.

* §1 — surface anchors for the predicate and its fail-closed theorems.
* §2 — the predicate's own truth table on a real page-table-backed state.
* §3 — `.vspaceUnmap`: invoked on a frame capability, it names no address
  space and removes only the mapping that capability records, so the exploit's
  words reach nothing and the victim mapping is proven still present.
* §4 — `.vspaceUnifyInstruction`: same, plus the no-maintenance-emitted check.
* §5 — `.vspaceMap`: same, proving no mapping is installed.
* §5b — physical-address alignment, now of a frame's own `base`.
* §5c — **WS-BP BP7.1: authority over the address space is not authority over
  the memory.**  `.vspaceMap`'s MR2 names a frame *capability*; the page mapped
  is that frame's `base`, never a register value.  The retired reading — MR2 as
  a raw physical address — is refused, and every other way to name memory
  without holding it is too.
* §5d — **WS-BP BP7.1 (`v0.36.5`): memory reaches a thread only by a carve.**
  `.untypedRetype` mints a frame out of an untyped the caller holds, at the
  free index of the capability it was invoked through (WS-ZA ZA5.4 part 13:
  seL4's `freeIndex`, which the carve advances in that capability), zeroed if it
  is RAM; `.vspaceMap` then maps exactly that page.  Every refusal the carve
  owns is exercised, and so is seL4's derivation rule for an untyped
  capability: a copy of one with children is refused, and after a copy of a
  childless one the source is full and only the copy carves.
* §5e — **WS-BP BP7.1 (`v0.36.6`): memory returns to its untyped.**
  `.cspaceRevoke`'s final deletes remove the frames' mappings and retire the
  frames, and the next carve reuses both the page, zeroed again, and the child
  id.  seL4 has no separate reset invocation (WS-SX SX7.1 retired the model's):
  since WS-ZA ZA5.4 part 41 the carve itself resets a
  capability with no derivation child (seL4's `decodeUntypedInvocation`): it
  carves at index 0, as the reset followed by the carve does; through a
  capability with a child it carves at the free index; and over an untyped that
  records a carved object it is refused as the reset is.
* §5f — **WS-BP BP7.1 (`v0.36.7`): a frame capability owns the mapping it
  made.**  `.vspaceMap` records the mapping on the capability; a copy carries
  none; a capability whose mapping is live maps again only at its own address, a
  remap with the new rights (seL4's `Page_Map`); deleting a frame
  capability removes exactly the mapping it made (seL4's `finaliseCap` →
  `unmapPage`), with the retired non-finalising delete computed beside it; a
  record gone stale removes nothing — a different frame mapped since at the
  same address survives — and does not block a fresh map; a CNode holding a
  recording capability is refused by the destroy cleanup; and the boot refuses a
  configured record.
* §5g — **WS-BP BP7.1 slice 4 (`v0.36.8`): an untyped carves child untypeds,
  and a revocation returns the whole subtree.**  `.untypedRetype` at the untyped tag
  carves a child untyped of `2^sizeBits` bytes at the parent capability's free index, with
  its parent stamped and its memory left unwritten; the child carves a frame,
  zeroed, which maps.  A second carve at the child's id is refused.  One
  revocation of the parent capability destroys the child's capability and the
  grandchild frame's with it, retiring both, and the next carve reuses the
  region.
  Every size the decode refuses is exercised.
* §5i — **WS-BP BP7.1 slice 4b (`v0.36.10`): an address space is carved
  memory.**  `.untypedRetype` at the VSpace-root tag carves a root on a zeroed
  page of its untyped, under the least free ASID — never `0`, never one another
  root holds — with a read/write capability; a frame maps into it; a device
  untyped cannot back one.  One revocation retires both roots and the frame and
  releases both ASIDs, and the next carve, which resets the childless
  capability, reuses the released ASID and page.
* §5q — **WS-SX SX53.2 part 3: `seL4_ARM_ASIDPool_Assign`.**  A pool
  capability names an unnamed root with the pool's first free ASID, in seL4's
  order of refusals, and (D89) only when the root's label is the pool's.
* §6 — the authorized positive paths still work (the gate is not a blanket
  denial).
-/

namespace SeLe4n.Testing.VSpaceCapabilityBinding

open SeLe4n.Model
open SeLe4n.Kernel
open SeLe4n.Kernel.Architecture

-- ============================================================================
-- §1  Surface anchors (Tier-3)
-- ============================================================================

#check @SeLe4n.Kernel.vspaceCapAuthorizesAsid
#check @SeLe4n.Kernel.vspaceCapAuthorizesAsid_iff
#check @SeLe4n.Kernel.vspaceCapAuthorizesAsid_false_of_ne
#check @SeLe4n.Kernel.vspaceCapAuthorizesAsid_false_of_unbound
#check @SeLe4n.Kernel.vspaceCapAuthorizesAsid_false_of_not_object
#check @SeLe4n.Kernel.dispatchWithCapChecked_vspaceMap_unauthorized
#check @SeLe4n.Kernel.dispatchWithCapChecked_vspaceUnifyInstruction_unauthorized
#check @SeLe4n.Kernel.dispatchWithCapChecked_vspaceMap_delegates
#check @SeLe4n.Kernel.dispatchWithCapChecked_vspaceUnmap_delegates
#check @SeLe4n.Kernel.dispatchWithCapChecked_vspaceUnifyInstruction_delegates
#check @SeLe4n.Kernel.resolveVSpaceMapFrame_ok_authorised
#check @SeLe4n.Kernel.vspaceMapFromFrameCap_ok
#check @SeLe4n.Kernel.dispatchWithCapChecked_vspaceMap_requires_frame_cap
#check @SeLe4n.Kernel.dispatchWithCapChecked_vspaceMap_maps_frame_base
#check @SeLe4n.Kernel.frameMappingAdmissible_write
#check @SeLe4n.Kernel.frameMappingAdmissible_device
#check @SeLe4n.Kernel.untypedRetypeObject
#check @SeLe4n.Kernel.untypedRetypeObject_ok_decompose
#check @SeLe4n.Kernel.untypedRetypeObject_ok_frame
#check @SeLe4n.Kernel.untypedRetypeObject_ok_untyped
-- WS-ZA ZA5.4 part 14: every kind is carved, and the carve asks authority first.
#check @SeLe4n.Kernel.CarveRequest.object_objectType
#check @SeLe4n.Kernel.CarveRequest.object_embeddedIdentityMatches
#check @SeLe4n.Kernel.CarveRequest.capability_eq
#check @SeLe4n.Kernel.untypedRetypeObject_ok_writes
#check @SeLe4n.Kernel.lifecycleRetypeAuthority_of_target
#check @SeLe4n.Kernel.untypedRetypeObject_ok_carved
#check @SeLe4n.Kernel.untypedRetypeObject_ok_kernelCapability
#check @SeLe4n.Kernel.untypedRetypeObject_ok_tcb_notQueued
#check @SeLe4n.Kernel.untypedRetypeObject_ok_notification
#check @SeLe4n.Kernel.untypedRetypeObject_ok_reply
#check @SeLe4n.Kernel.untypedRetypeObject_ok_schedContext
#check @SeLe4n.Kernel.untypedStage_ok_aligned
#check @SeLe4n.Kernel.untypedStage_ok_sizeAligned
#check @SeLe4n.Kernel.objectIdInAddressSpace_extent
#check @SeLe4n.Kernel.untypedNextFrame_of_retype_ok
#check @SeLe4n.Kernel.untypedNextChild_of_retype_ok
#check @SeLe4n.Kernel.untypedRetypeFromCap_ok
#check @SeLe4n.Kernel.carveRequestOf?_ok
#check @SeLe4n.Kernel.untypedRetypeObject_preserves_ipcInvariantFull
#check @SeLe4n.Kernel.retypeFreeIndex
#check @SeLe4n.Kernel.untypedStage_ok_resetAdmitted

-- ============================================================================
-- Scenario fixture
-- ============================================================================

private def victimVsp   : SeLe4n.ObjId    := ⟨900⟩
private def attackerVsp : SeLe4n.ObjId    := ⟨901⟩
private def attackerCn  : SeLe4n.ObjId    := ⟨902⟩
private def attacker    : SeLe4n.ThreadId := ⟨903⟩

private def victimAsid   : SeLe4n.ASID := SeLe4n.ASID.ofNat 7
private def attackerAsid : SeLe4n.ASID := SeLe4n.ASID.ofNat 5
private def unboundAsid  : SeLe4n.ASID := SeLe4n.ASID.ofNat 9

private def victimVaddr : SeLe4n.VAddr := SeLe4n.Testing.fixtureUserVAddr 0x40000
private def victimPaddr : SeLe4n.PAddr := SeLe4n.PAddr.ofNat 0x90000
private def freshVaddr  : SeLe4n.VAddr := SeLe4n.Testing.fixtureUserVAddr 0x50000

private def execPerms : PagePermissions :=
  { read := true, write := false, execute := true, user := true, cacheable := true }

/-- A writable capability to the attacker's **own TCB** — an object with no
relationship to any address space.  This is the capability the original exploit
used. -/
private def unrelatedCap : Capability :=
  { target := .object attacker.toObjId,
    rights := AccessRightSet.ofList [.read, .write] }

/-- A writable capability to the attacker's *own* VSpace root — legitimate
authority, but over the wrong address space. -/
private def ownRootCap : Capability :=
  { target := .object attackerVsp,
    rights := AccessRightSet.ofList [.read, .write] }

/-- A writable capability to the **victim's** VSpace root — genuine authority. -/
private def victimRootCap : Capability :=
  { target := .object victimVsp,
    rights := AccessRightSet.ofList [.read, .write] }

-- WS-BP BP7.1: the frames the attacker's CSpace holds capabilities to.  A
-- mapping names one of these by capability; its address is the frame's `base`.
private def frameA   : SeLe4n.ObjId := ⟨910⟩  -- ordinary memory at 0xA0000
private def frameDev : SeLe4n.ObjId := ⟨911⟩  -- a device page at 0xB0000
private def frameOdd : SeLe4n.ObjId := ⟨912⟩  -- an unaligned base (defence in depth)
private def frameABase : Nat := 0xA0000

private def frameCapTo (f : SeLe4n.ObjId) (rs : List AccessRight) : Capability :=
  { target := .object f, rights := AccessRightSet.ofList rs }

/-- The attacker's CSpace slots beside the capability under test at slot 0. -/
private def slotFrameRO     : Nat := 1  -- read-only cap to frame A
private def slotFrameRW     : Nat := 2  -- read-write cap to frame A
private def slotFrameNoRead : Nat := 3  -- write-only cap to frame A (no `.read`)
private def slotFrameDev    : Nat := 4  -- read-only cap to the device frame
private def slotFrameOdd    : Nat := 5  -- read-only cap to the unaligned frame
private def slotNotFrame    : Nat := 6  -- a readable cap to a non-frame (the attacker's TCB)
private def slotEmpty       : Nat := 7  -- nothing

/-- Build the scenario with `cap` in the attacker's CSpace at slot 0, frame
capabilities at slots 1–6 (WS-BP BP7.1), and an executable page already mapped
in the *victim's* address space. -/
private def scenario (cap : Capability) : Option SystemState :=
  let base :=
    (BootstrapBuilder.empty
      |>.withObject victimVsp (.vspaceRoot (fixtureMappableRoot victimAsid))
      |>.withObject attackerVsp (.vspaceRoot (fixtureMappableRoot attackerAsid (SeLe4n.PAddr.ofNat 0x7E000)))
      |>.withObject frameA (.frame { base := SeLe4n.PAddr.ofNat frameABase })
      |>.withObject frameDev (.frame { base := SeLe4n.PAddr.ofNat 0xB0000, isDevice := true })
      |>.withObject frameOdd (.frame { base := SeLe4n.PAddr.ofNat 0xA0001 })
      |>.withObject attackerCn (.cnode
          (CNode.ofList 4 [(SeLe4n.Slot.ofNat 0, cap),
               (SeLe4n.Slot.ofNat slotFrameRO, frameCapTo frameA [.read]),
               (SeLe4n.Slot.ofNat slotFrameRW, frameCapTo frameA [.read, .write]),
               (SeLe4n.Slot.ofNat slotFrameNoRead, frameCapTo frameA [.write]),
               (SeLe4n.Slot.ofNat slotFrameDev, frameCapTo frameDev [.read]),
               (SeLe4n.Slot.ofNat slotFrameOdd, frameCapTo frameOdd [.read]),
               (SeLe4n.Slot.ofNat slotNotFrame, frameCapTo attacker.toObjId [.read])]))
      |>.withObject attacker.toObjId (.tcb
          { tid := attacker, priority := ⟨40⟩, domain := ⟨0⟩,
            spaceCells := SeLe4n.Model.TCB.spaceCellsOf attackerCn attackerVsp,
            ipcBuffer := SeLe4n.VAddr.ofNat 4096 })
      |>.withRunnable [attacker]
      |>.build)
  match vspaceMapPageWithFlush victimAsid victimVaddr victimPaddr execPerms base with
  | .ok ((), s) => some s
  | .error _    => none

/-- Two-register decode (asid, vaddr) — the `.vspaceUnifyInstruction`
operand shape, and the words the retired address-space unmap read. -/
private def decode2 (sid : SeLe4n.Model.SyscallId) (asid vaddr : Nat) :
    SyscallDecodeResult :=
  { capAddr   := SeLe4n.CPtr.ofNat 0
  , msgInfo   := { length := 2, extraCaps := 0, label := 0 }
  , syscallId := sid
  , msgRegs   := #[SeLe4n.RegValue.ofNat asid, SeLe4n.RegValue.ofNat (SeLe4n.VAddr.userWindowBase + vaddr)] }

/-- Permission words (bit 0 read, 1 write, 2 execute, 3 user, 4 cacheable). -/
private def permsRUC  : Nat := 25  -- read + user + cacheable (W^X-compliant)
private def permsRWUC : Nat := 27  -- read + write + user + cacheable
private def permsRXU  : Nat := 13  -- read + execute + user (uncached)
private def permsRU   : Nat := 9   -- read + user (uncached, non-executable)

/-- seL4's `Page_Map` words for a permission set in the model's five bits: the
address, the rights word (`CanRead` bit 1, `CanWrite` bit 0) and the
attributes word (`PageCacheable` bit 0, `ExecuteNever` bit 2) — WS-SX SX6.3
(D6). -/
private def pageMapRegs (vaddr perms : Nat) : Array SeLe4n.RegValue :=
  #[SeLe4n.RegValue.ofNat vaddr,
    SeLe4n.RegValue.ofNat ((perms % 2) * 2 + (perms / 2) % 2),
    SeLe4n.RegValue.ofNat ((perms / 16) % 2 + (if (perms / 4) % 2 == 0 then 4 else 0))]

/-- `.vspaceMap` invoked on the frame capability at `frameSlot` (WS-SX SX6.3,
D6: seL4's `Page_Map` is an invocation of the frame capability, never a
physical address), the address space named as extra capability 0 — staged by
`mapAs` from slot 0, the capability under test. -/
private def decodeMap (vaddr frameSlot : Nat) (perms : Nat := permsRUC) :
    SyscallDecodeResult :=
  { capAddr   := SeLe4n.CPtr.ofNat frameSlot
  , msgInfo   := { length := 3, extraCaps := 1, label := 0 }
  , syscallId := .vspaceMap
  , msgRegs   := pageMapRegs (SeLe4n.VAddr.userWindowBase + vaddr) perms }

/-- The attacker's map `d`, its address space the capability at `rootSlot`
(slot 0, the capability under test, unless named), staged as extra
capability 0 of its IPC buffer. -/
private def mapAs (d : SyscallDecodeResult) (st : SystemState) (rootSlot : Nat := 0) :
    Except KernelError (Unit × SystemState) :=
  dispatchSyscallAsCurrent d attacker Concurrency.bootCoreId
    (SeLe4n.Testing.withSenderCapAddrs st attacker #[SeLe4n.CPtr.ofNat rootSlot])

/-- The physical address `vaddr` translates to in the address space bound to
`asid`, if any. -/
private def mappedPaddr (st : SystemState) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) : Option Nat :=
  match resolveAsidRoot st asid with
  | some (_, root) => (VSpaceRoot.lookup root vaddr).map (fun p => p.1.toNat)
  | none           => none

private def assertBool (label : String) (b : Bool) : IO Unit :=
  if b then IO.println s!"  PASS: {label}"
  else throw (IO.userError s!"  FAIL: {label}")

/-- The permissions the address space bound to `asid` maps `vaddr` with. -/
private def mappedPerms (st : SystemState) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) : Option PagePermissions :=
  match resolveAsidRoot st asid with
  | some (_, root) => (VSpaceRoot.lookup root vaddr).map (fun p => p.2)
  | none           => none

/-- Is `vaddr` still mapped in the address space bound to `asid`? -/
private def stillMapped (st : SystemState) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) : Bool :=
  match resolveAsidRoot st asid with
  | some (_, root) => (VSpaceRoot.lookup root vaddr).isSome
  | none           => false

/-- Does the address space bound to `asid` still hold a mapping-epoch entry for
`vaddr`?  An entry lives exactly as long as the translation it stamps. -/
private def holdsEpoch (st : SystemState) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) : Bool :=
  match resolveAsidRoot st asid with
  | some (_, root) => root.mappingEpochs[vaddr]?.isSome
  | none           => false

private def isIllegalAuthority (r : Except KernelError (Unit × SystemState)) : Bool :=
  match r with
  | .error .illegalAuthority => true
  | _                        => false

/-- A capability of the wrong type (an unrelated TCB capability) is refused on
its type, `.invalidCapability`, before any right or address-space binding is
read (spec §8.10.5b). -/
private def isInvalidCapability (r : Except KernelError (Unit × SystemState)) : Bool :=
  match r with
  | .error (.invalidCapability _) => true
  | _                         => false

-- ============================================================================
-- §2  The predicate's truth table on a real page-table-backed state
-- ============================================================================

private def runPredicateChecks : IO Unit := do
  IO.println "-- §2 vspaceCapAuthorizesAsid truth table"
  match scenario victimRootCap with
  | none => assertBool "the scenario builds" false
  | some st => do
    assertBool "a cap naming the operand ASID's root AUTHORIZES"
      (vspaceCapAuthorizesAsid victimRootCap victimAsid st)
    assertBool "a cap naming a DIFFERENT VSpace root does not"
      (!(vspaceCapAuthorizesAsid ownRootCap victimAsid st))
    assertBool "a cap naming an unrelated object (a TCB) does not"
      (!(vspaceCapAuthorizesAsid unrelatedCap victimAsid st))
    assertBool "no capability authorizes an UNBOUND ASID (fail-closed)"
      ([unrelatedCap, ownRootCap, victimRootCap].all
        fun c => !(vspaceCapAuthorizesAsid c unboundAsid st))
    assertBool "each root's own cap authorizes its own ASID"
      (vspaceCapAuthorizesAsid ownRootCap attackerAsid st &&
       vspaceCapAuthorizesAsid victimRootCap victimAsid st)

-- ============================================================================
-- §3  `.vspaceUnmap` — invoked on a frame capability, acting on its own record
-- ============================================================================

/-- `Page_Unmap` (`.vspaceUnmap`) invoked on the capability at `capSlot`, with
no message word and no address space named: seL4's
`performPageInvocationUnmap` unmaps only the mapping the frame capability
itself records, then clears that record. -/
private def decodeFrameUnmap (capSlot : Nat) : SyscallDecodeResult :=
  { capAddr   := SeLe4n.CPtr.ofNat capSlot
  , msgInfo   := { length := 0, extraCaps := 0, label := 0 }
  , syscallId := .vspaceUnmap
  , msgRegs   := #[] }

/-- The mapping record on the attacker's capability at `slot`. -/
private def attackerRecord (st : SystemState) (slot : Nat) : Option FrameMapping :=
  (SystemState.lookupSlotCap st { cnode := attackerCn, slot := SeLe4n.Slot.ofNat slot }).bind
    (·.mapping)

private def runUnmapBindingChecks : IO Unit := do
  IO.println "-- §3 `.vspaceUnmap` acts only on its own frame capability's record"
  -- The exploit named the victim's address space in two message words.  The
  -- unmap now names none, so the words are read by nothing.
  match scenario victimRootCap with
  | none => assertBool "the exploit scenario builds" false
  | some st => do
    assertBool "the victim's page is mapped before the attempt"
      (stillMapped st victimAsid victimVaddr)
    assertBool "even the victim's own VSpace-root capability is refused on its type (invalidCapability)"
      (isInvalidCapability (dispatchSyscallAsCurrent (decode2 .vspaceUnmap 7 0x40000)
        attacker Concurrency.bootCoreId st))
    assertBool "a TCB capability is refused on its type (invalidCapability)"
      (isInvalidCapability (dispatchSyscallAsCurrent (decodeFrameUnmap slotNotFrame)
        attacker Concurrency.bootCoreId st))
    -- A frame capability that records no mapping, followed by the exploit's
    -- words: seL4 reads no word and has nothing to unmap.
    match dispatchSyscallAsCurrent
        { decode2 .vspaceUnmap 7 0x40000 with capAddr := SeLe4n.CPtr.ofNat slotFrameRO }
        attacker Concurrency.bootCoreId st with
    | .error e => assertBool s!"an unmap of a frame capability with no record succeeds (got {repr e})" false
    | .ok ((), st') =>
      assertBool "and removes nothing: the victim's mapping survives the words that name it"
        (stillMapped st' victimAsid victimVaddr &&
         holdsEpoch st' victimAsid victimVaddr == holdsEpoch st victimAsid victimVaddr &&
         attackerRecord st' slotFrameRO == none)

-- ============================================================================
-- §4  `.vspaceUnifyInstruction` — cache maintenance cannot probe another AS
-- ============================================================================

private def runUnifyBindingChecks : IO Unit := do
  IO.println "-- §4 `.vspaceUnifyInstruction` capability binding"
  let d := decode2 .vspaceUnifyInstruction 7 0x40000
  match scenario unrelatedCap with
  | none => assertBool "the exploit scenario builds" false
  | some st => do
    let r := dispatchSyscallAsCurrent d attacker Concurrency.bootCoreId st
    assertBool "an unrelated writable cap is REFUSED on its type (invalidCapability)"
      (isInvalidCapability r)
    assertBool "and NO cache maintenance is emitted for the victim's page"
      (match r with
        | .error _ => st.pendingIcacheMaintenance == []
        | .ok ((), st') => st'.pendingIcacheMaintenance == [])
  match scenario ownRootCap with
  | none => assertBool "the wrong-root scenario builds" false
  | some st =>
    assertBool "a cap to the caller's OWN VSpace root is refused for another ASID"
      (isIllegalAuthority (dispatchSyscallAsCurrent d attacker Concurrency.bootCoreId st))
  match scenario victimRootCap with
  | none => assertBool "the unbound-ASID scenario builds" false
  | some st =>
    assertBool "an UNBOUND ASID is refused with illegalAuthority (no oracle)"
      (isIllegalAuthority
        (dispatchSyscallAsCurrent (decode2 .vspaceUnifyInstruction 9 0x40000) attacker Concurrency.bootCoreId st))

-- ============================================================================
-- §5  `.vspaceMap` — no mapping is installed into another address space
-- ============================================================================

private def runMapBindingChecks : IO Unit := do
  IO.println "-- §5 `.vspaceMap` capability binding"
  let d := decodeMap 0x50000 slotFrameRO
  match scenario unrelatedCap with
  | none => assertBool "the exploit scenario builds" false
  | some st => do
    assertBool "the target vaddr is unmapped in the victim's AS beforehand"
      (!(stillMapped st victimAsid freshVaddr))
    let r := mapAs d st
    assertBool "an unrelated writable cap as the address space is REFUSED on its type (invalidCapability 1)"
      (match r with | .error (.invalidCapability 1) => true | _ => false)
    assertBool "and NO mapping is installed in the victim's address space"
      (match r with
        | .error _ => !(stillMapped st victimAsid freshVaddr)
        | .ok ((), st') => !(stillMapped st' victimAsid freshVaddr))
  -- WS-SX SX6.3 (D6): no word names an ASID; the address space is the one the
  -- extra capability names, under that root's own ASID.  A capability to the
  -- caller's own root maps into the caller's own space, never another.
  match scenario ownRootCap with
  | none => assertBool "the wrong-root scenario builds" false
  | some st =>
    assertBool "a cap to the caller's OWN VSpace root maps only into the caller's own AS"
      (match mapAs d st with
        | .ok ((), st') => stillMapped st' attackerAsid freshVaddr &&
            !(stillMapped st' victimAsid freshVaddr)
        | .error _ => false)
  match scenario victimRootCap with
  | none => assertBool "the empty-root scenario builds" false
  | some st =>
    assertBool "an extra capability naming an empty slot is refused (invalidCapability 1)"
      (match mapAs d st slotEmpty with
        | .error (.invalidCapability 1) => true | _ => false)

-- ============================================================================
-- §6  The authorized paths still work — the gate is not a blanket denial
-- ============================================================================

-- ============================================================================
-- §5b  Physical-address page alignment (PR #845 review, P2)
-- ============================================================================

/-- **PR #845 review (P2)**: a page mapping's physical address must be page
aligned.  WS-BP BP7.1: that address is a frame's own `base`; the kernel never
builds an unaligned frame (`FrameObject.wellFormed`), so the unaligned frame
here is planted by the fixture and the map wrapper's guard is the defence in
depth that still refuses it.  ARMv8 page descriptors carry only the aligned base
(`PageTable.descriptorToUInt64` masks the low bits) and both HAL cache
maintenance loops round their operand down to the containing page — so
accepting an unaligned PA and silently rounding would make the model's recorded
`.ivauPage` / `.unifyPage` operand name a different address than the one
hardware acts on.  `vspaceMapPageChecked` now rejects it structurally. -/
private def runAlignmentChecks : IO Unit := do
  IO.println "-- §5b physical-address page alignment"
  match scenario victimRootCap with
  | none => assertBool "the alignment scenario builds" false
  | some st => do
    -- One byte past a page boundary: rejected, and nothing is installed.
    let r := mapAs (decodeMap 0x50000 slotFrameOdd) st
    assertBool "an unaligned PA is refused (alignmentError)"
      (match r with | .error .alignmentError => true | _ => false)
    assertBool "and no mapping is installed for it"
      (match r with
        | .error _ => !(stillMapped st victimAsid freshVaddr)
        | .ok ((), st') => !(stillMapped st' victimAsid freshVaddr))
    -- The aligned neighbour of the same page succeeds, so the guard rejects
    -- exactly misalignment rather than the address range.
    assertBool "the page-aligned base of the same page is accepted"
      (match mapAs (decodeMap 0x50000 slotFrameRO) st with
        | .ok ((), st') => stillMapped st' victimAsid freshVaddr
        | .error _ => false)
    -- The guard is authority-independent: a capability of the wrong type is
    -- refused on its type (seL4 checks the cap type before any argument).
    match scenario unrelatedCap with
    | none => assertBool "the unauthorized-alignment scenario builds" false
    | some stU =>
      assertBool "the capability's type is checked before alignment (invalidCapability wins)"
        (match mapAs (decodeMap 0x50000 slotFrameOdd) stU with
          | .error (.invalidCapability _) => true | _ => false)

-- ============================================================================
-- §5c  WS-BP BP7.1 — authority over the address space is not authority over
--      the memory
-- ============================================================================

/-- The `.vspaceMap` frame guard as it stood before `v0.36.32`: it refused a
cacheable or executable mapping of a DEVICE frame and admitted an uncached
mapping of a RAM frame.  Spelled here, and nowhere else, so the suite can show
the live guard's new clause is what refuses the uncached RAM alias. -/
private def retiredFrameMappingAdmissible (frameCap : Capability) (frame : FrameObject)
    (perms : PagePermissions) : Except KernelError Unit :=
  if perms.write && !frameCap.hasRight .write then .error .illegalAuthority
  else if frame.isDevice && (perms.execute || perms.cacheable) then .error .policyDenied
  else .ok ()

/-- The caller here holds the **victim's own VSpace root capability** — full
authority over that address space, which is exactly what PR #845's binding asks
for — and every check below is still refused unless MR2 names a frame the caller
holds.  Before `v0.36.4` MR2 was a raw physical address: that one capability was
authority over every page of physical memory, the kernel image included. -/
private def runFrameCapabilityChecks : IO Unit := do
  IO.println "-- §5c `.vspaceMap` maps a frame the caller HOLDS (WS-BP BP7.1)"
  match scenario victimRootCap with
  | none => assertBool "the frame-capability scenario builds" false
  | some st => do
    let isErr (e : KernelError) (r : Except KernelError (Unit × SystemState)) : Bool :=
      match r with | .error e' => e' == e | .ok _ => false
    let nothingMapped (r : Except KernelError (Unit × SystemState)) : Bool :=
      match r with
      | .error _ => !(stillMapped st victimAsid freshVaddr)
      | .ok ((), st') => !(stillMapped st' victimAsid freshVaddr)
    -- The retired reading: MR2 as the raw physical address of the frame's page.
    -- `0xA0000` is a CSpace *address* now; its bits above the root CNode's
    -- 4-bit radix fail the root capability's zero guard, so the lookup itself
    -- refuses it (seL4 `resolveAddressBits`), and nothing is mapped.
    let rRaw := mapAs (decodeMap 0x50000 frameABase) st
    assertBool "the RETIRED reading (MR2 = a raw physical address) maps nothing"
      ((match rRaw with | .error (.failedLookup false (.guardMismatch _ _ _)) => true | _ => false)
        && nothingMapped rRaw)
    -- Naming memory without holding a frame capability, every other way.
    let rNotFrame := mapAs (decodeMap 0x50000 slotNotFrame) st
    assertBool "a capability to a non-frame object is refused (invalidCapability 0, the invoked frame)"
      (isErr (.invalidCapability 0) rNotFrame && nothingMapped rNotFrame)
    let rEmpty := mapAs (decodeMap 0x50000 slotEmpty) st
    assertBool "an empty CSpace slot is refused (invalidCapability 0, the invoked frame)"
      (isErr (.invalidCapability 0) rEmpty && nothingMapped rEmpty)
    -- The capability bounds the mapping's access (WS-SX SX44): seL4's
    -- `maskVMRights` masks the request by the frame capability's rights and
    -- `makeUserPagePTE` maps a page without read kernel-only; nothing is
    -- refused for rights.
    assertBool "a frame capability without `.read` maps the page with no user access"
      (match mapAs (decodeMap 0x50000 slotFrameNoRead) st with
        | .ok ((), st') =>
          match mappedPerms st' victimAsid freshVaddr with
          | some p => !p.read && !p.write && !p.execute
          | none => false
        | .error _ => false)
    assertBool "a WRITABLE mapping through a read-only frame cap is masked to read-only"
      (match mapAs (decodeMap 0x50000 slotFrameRO permsRWUC) st with
        | .ok ((), st') =>
          match mappedPerms st' victimAsid freshVaddr with
          | some p => p.read && !p.write
          | none => false
        | .error _ => false)
    assertBool "a writable mapping through a read-write frame cap is installed"
      (match mapAs (decodeMap 0x50000 slotFrameRW permsRWUC) st with
        | .ok ((), st') => mappedPaddr st' victimAsid freshVaddr == some frameABase
        | .error _ => false)
    -- A device frame is mapped neither executable nor cacheable.
    let rDevX := mapAs (decodeMap 0x50000 slotFrameDev permsRXU) st
    assertBool "an EXECUTABLE mapping of a device frame is refused (policyDenied)"
      (isErr .policyDenied rDevX && nothingMapped rDevX)
    let rDevC := mapAs (decodeMap 0x50000 slotFrameDev permsRUC) st
    assertBool "a CACHEABLE mapping of a device frame is refused (policyDenied)"
      (isErr .policyDenied rDevC && nothingMapped rDevC)
    assertBool "an uncached, non-executable mapping of a device frame is installed"
      (match mapAs (decodeMap 0x50000 slotFrameDev permsRU) st with
        | .ok ((), st') => mappedPaddr st' victimAsid freshVaddr == some 0xB0000
        | .error _ => false)
    -- A RAM frame is mapped cacheable or not at all (v0.36.32): an uncached
    -- user alias of RAM the kernel writes through its cacheable identity map
    -- is a mismatched-attribute alias (ARM ARM B2.8), so the carve's zeroes
    -- could reach the thread late and the page's previous owner's bytes early.
    -- The retired guard is computed beside the live one on the same request.
    let rRamU := mapAs (decodeMap 0x50000 slotFrameRO permsRU) st
    assertBool "an UNCACHED mapping of a RAM frame is refused (policyDenied)"
      (isErr .policyDenied rRamU && nothingMapped rRamU)
    -- WS-SX SX43 (D72): per-frame W^X, sticky.  A frame mapped writable takes
    -- the write mode, and a second capability to it (no record) is refused an
    -- executable mapping elsewhere (seL4's rights refusal, invalidCapability 0,
    -- the invoked frame); a read-only one is admitted.  A fresh frame mapped
    -- executable takes the execute mode, and a writable mapping is refused.
    let modeOf (s : SystemState) : Option (Bool × Bool) :=
      (s.getFrame? frameA).map (fun f => (f.writeMode, f.executeMode))
    let permsRXUC : Nat := 29  -- read + execute + user + cacheable
    assertBool "a frame never mapped has no mode" (modeOf st == some (false, false))
    match mapAs (decodeMap 0x50000 slotFrameRW permsRWUC) st with
    | .error _ => assertBool "the writable mapping of frame A is installed" false
    | .ok ((), stW) => do
      assertBool "a writable mapping sets the frame's mode to write" (modeOf stW == some (true, false))
      let rX := mapAs (decodeMap 0x51000 slotFrameRO permsRXUC) stW
      assertBool "an EXECUTABLE mapping of a frame mapped writable is refused (invalidCapability 0)"
        (isErr (.invalidCapability 0) rX &&
          (match rX with | .error _ => true | .ok _ => false))
      assertBool "a read-only mapping of a frame mapped writable is admitted"
        (match mapAs (decodeMap 0x51000 slotFrameRO permsRUC) stW with
          | .ok ((), s') => modeOf s' == some (true, false) | .error _ => false)
    match mapAs (decodeMap 0x50000 slotFrameRO permsRXUC) st with
    | .error _ => assertBool "the executable mapping of frame A is installed" false
    | .ok ((), stX) => do
      assertBool "an executable mapping sets the frame's mode to execute"
        (modeOf stX == some (false, true))
      assertBool "a WRITABLE mapping of a frame mapped executable is refused (invalidCapability 0)"
        (isErr (.invalidCapability 0) (mapAs (decodeMap 0x51000 slotFrameRW permsRWUC) stX))
    match st.getFrame? frameA with
    | none => assertBool "frame A resolves" false
    | some fA =>
      let uncached := PagePermissions.ofNat permsRU
      let admitted (r : Except KernelError Unit) : Bool :=
        match r with | .ok () => true | .error _ => false
      let deniedByPolicy (r : Except KernelError Unit) : Bool :=
        match r with | .error .policyDenied => true | _ => false
      assertBool "...which the RETIRED guard admitted (the decision is the new clause)"
        (admitted (retiredFrameMappingAdmissible (frameCapTo frameA [.read]) fA uncached)
          && deniedByPolicy
               (SeLe4n.Kernel.frameMappingAdmissible (frameCapTo frameA [.read]) fA uncached))
    -- The address mapped is the frame's own, and nothing the caller wrote.
    assertBool "the page mapped is the frame's `base`, not a register value"
      (match mapAs (decodeMap 0x50000 slotFrameRO) st with
        | .ok ((), st') => mappedPaddr st' victimAsid freshVaddr == some frameABase
        | .error _ => false)
  -- The capability's type is still checked first: an unrelated (TCB)
  -- capability is refused on its type even when MR2 names a held frame.
  match scenario unrelatedCap with
  | none => assertBool "the unrelated-cap frame scenario builds" false
  | some stU =>
    assertBool "a held frame does not substitute for address-space authority"
      (match mapAs (decodeMap 0x50000 slotFrameRO) stU with
        | .error (.invalidCapability _) => true | _ => false)

-- ============================================================================
-- §5d  WS-BP BP7.1 (`v0.36.5`) — memory reaches a thread only by a carve
-- ============================================================================

/-! The owner holds an untyped (RAM, three pages at `0x200000`), a device
untyped (one page at `0x300000`), a writable capability to its own CSpace root,
and its own VSpace root.  `.untypedRetype` is driven through the live
`dispatchSyscallChecked`, and the frame it mints is then mapped by `.vspaceMap` — the
end-to-end path that did not exist before this version, when no reachable state
held a frame at all. -/

private def carveOwner   : SeLe4n.ThreadId := ⟨940⟩
private def carveCn      : SeLe4n.ObjId    := ⟨941⟩
private def carveVsp     : SeLe4n.ObjId    := ⟨942⟩
private def carveUt      : SeLe4n.ObjId    := ⟨943⟩
private def carveDevUt   : SeLe4n.ObjId    := ⟨944⟩
private def carveAsid    : SeLe4n.ASID     := SeLe4n.ASID.ofNat 6
private def carveUtBase  : Nat := 0x200000
private def carveDevBase : Nat := 0x300000

/-- The owner's CSpace slots. -/
private def slotUtRetype  : Nat := 0   -- the untyped, with `.retype`
private def slotOwnCnRW   : Nat := 1   -- a writable capability to the CSpace root itself
private def slotOwnVsp    : Nat := 2   -- the owner's VSpace root
private def slotUtNoRetype : Nat := 3  -- the untyped, WITHOUT `.retype`
private def slotDevUt     : Nat := 4   -- the device untyped, with `.retype`
private def slotOwnCnRO   : Nat := 5   -- a read-only capability to the CSpace root
private def slotVspRetype : Nat := 6   -- a `.retype`-bearing capability to a NON-untyped
private def slotOwnCnGrant : Nat := 7  -- a grant-bearing capability to the CSpace root (§5e copies)
private def slotCarved    : Nat := 8   -- where each carve installs its frame capability

/-- The carve scenario, with one non-zero byte at each untyped's base so the
scrub — and its absence on a device page — is observable. -/
private def carveScenario : SystemState :=
  let st :=
    (BootstrapBuilder.empty
      |>.withObject carveVsp (.vspaceRoot (fixtureMappableRoot carveAsid (SeLe4n.PAddr.ofNat 0x7D000)))
      |>.withObject carveUt (.untyped
          { regionBase := SeLe4n.PAddr.ofNat carveUtBase, regionSize := 0x3000 })
      |>.withObject carveDevUt (.untyped
          { regionBase := SeLe4n.PAddr.ofNat carveDevBase, regionSize := 0x1000,
            isDevice := true })
      |>.withObject carveCn (.cnode
          (SeLe4n.Model.CNode.ofSlots 4 (SeLe4n.UniqueSlotMap.ofListWF
              [(SeLe4n.Slot.ofNat slotUtRetype, frameCapTo carveUt [.read, .write, .retype]),
               (SeLe4n.Slot.ofNat slotOwnCnRW, frameCapTo carveCn [.read, .write]),
               (SeLe4n.Slot.ofNat slotOwnVsp, frameCapTo carveVsp [.read, .write]),
               (SeLe4n.Slot.ofNat slotUtNoRetype, frameCapTo carveUt [.read, .write]),
               (SeLe4n.Slot.ofNat slotDevUt, frameCapTo carveDevUt [.read, .write, .retype]),
               (SeLe4n.Slot.ofNat slotOwnCnRO, frameCapTo carveCn [.read]),
               (SeLe4n.Slot.ofNat slotVspRetype, frameCapTo carveVsp [.read, .retype]),
               (SeLe4n.Slot.ofNat slotOwnCnGrant, frameCapTo carveCn [.read, .write, .grant])])))
      |>.withObject carveOwner.toObjId (.tcb
          { tid := carveOwner, priority := ⟨40⟩, domain := ⟨0⟩,
            spaceCells := SeLe4n.Model.TCB.spaceCellsOf carveCn carveVsp,
            ipcBuffer := SeLe4n.VAddr.ofNat 4096 })
      |>.withRunnable [carveOwner]
      |>.build)
  -- The owner's IPC buffer names the grant-bearing root as its extra
  -- capability 0, the source root of every copy (`decodeCopyAt`).
  let st := SeLe4n.Testing.withSenderCapAddrs st carveOwner #[SeLe4n.CPtr.ofNat slotOwnCnGrant]
  let m1 := SeLe4n.writeMem st.machine (SeLe4n.PAddr.ofNat carveUtBase) 0xAB
  -- WS-SX SX53.2 part 4: pool slot 0 (the boot root's ASID 6) is taken, so a
  -- carved root, which holds no ASID, is given one by `.assign`.
  SeLe4n.Testing.BootstrapBuilder.withAsidPoolSlots
    { st with machine := SeLe4n.writeMem m1 (SeLe4n.PAddr.ofNat carveDevBase) 0xCD } [0]

/-- An invocation, and for a carve the id its untyped's range is seeded to
draw next (`withNextObjId`): the fixture names each child's id. -/
private structure SeededCall where
  d : SyscallDecodeResult
  seed : Option Nat := none

instance : Coe SyscallDecodeResult SeededCall := ⟨fun d => { d }⟩

/-- The shared dispatch, the call's seed installed first. -/
private def dispatchSyscallAsCurrent (c : SeededCall) (tid : SeLe4n.ThreadId)
    (core : Concurrency.CoreId) (st : SystemState) : Except KernelError (Unit × SystemState) :=
  SeLe4n.Testing.dispatchSyscallAsCurrent c.d tid core
    (match c.seed with | some n => withNextObjId st n | none => st)

/-- seL4's six retype words (WS-SX SX6.3, D9; SX53.1: no object id word),
invoked on the capability at `utSlot`: `tag` the kind's tag plus its size bits
times 256, split into the type and size words; the destination the CNode reached
from the owner's root — extra capability 0, the grant-bearing root the buffer
names — by `index` at `depth` (seL4's `lookupTargetSlot`; at depth 0 the root
itself); the window one object at `dstSlot`, the kernel drawing `child`. -/
private def decodeCarveAt (utSlot tag child index depth dstSlot : Nat) : SeededCall :=
  { d := { capAddr   := SeLe4n.CPtr.ofNat utSlot
         , msgInfo   := { length := 6, extraCaps := 1, label := 0 }
         , syscallId := .untypedRetype
         , msgRegs   := #[SeLe4n.RegValue.ofNat (tag % 256), SeLe4n.RegValue.ofNat (tag / 256),
                          SeLe4n.RegValue.ofNat index, SeLe4n.RegValue.ofNat depth,
                          SeLe4n.RegValue.ofNat dstSlot, SeLe4n.RegValue.ofNat 1]
         , inlineCount := 4, overflowCount := 2 }
    seed := some child }

/-- `decodeCarveAt` into the owner's root itself (depth 0). -/
private def decodeCarve (utSlot tag child dstSlot : Nat) : SeededCall :=
  decodeCarveAt utSlot tag child 0 0 dstSlot

private def frameTag : Nat := 8

/-- The frame at `oid`, if one is stored there. -/
private def frameAt (st : SystemState) (oid : Nat) : Option FrameObject :=
  st.getFrame? (SeLe4n.ObjId.ofNat oid)

/-- The free index of the capability in the owner's root at `slot` (WS-ZA ZA5.4
part 13: the carve position is the capability's, not the untyped's). -/
private def freeIndexAt (st : SystemState) (slot : Nat) : Option Nat :=
  (SystemState.lookupSlotCap st { cnode := carveCn, slot := SeLe4n.Slot.ofNat slot }).map
    (·.freeIndex)

/-- `.vspaceMap` invoked on the owner's frame capability at `frameSlot`, the
address space extra capability 0 (WS-SX SX6.3, D6), staged by `ownerStaged`. -/
private def decodeOwnMap (vaddr frameSlot perms : Nat) : SyscallDecodeResult :=
  { capAddr   := SeLe4n.CPtr.ofNat frameSlot
  , msgInfo   := { length := 3, extraCaps := 1, label := 0 }
  , syscallId := .vspaceMap
  , msgRegs   := pageMapRegs (SeLe4n.VAddr.userWindowBase + vaddr) perms }

/-- The owner's invocation `d` run with the capability at `rootSlot` staged as
extra capability 0 of its IPC buffer, which names the source root
`slotOwnCnGrant` again after (as `bindStep`). -/
private def ownerStaged (d : SyscallDecodeResult) (rootSlot : Nat) (st : SystemState) :
    Except KernelError (Unit × SystemState) :=
  match dispatchSyscallAsCurrent d carveOwner Concurrency.bootCoreId
      (SeLe4n.Testing.withSenderCapAddrs st carveOwner #[SeLe4n.CPtr.ofNat rootSlot]) with
  | .error e => .error e
  | .ok ((), st') =>
    .ok ((), SeLe4n.Testing.withSenderCapAddrs st' carveOwner #[SeLe4n.CPtr.ofNat slotOwnCnGrant])

/-- The address of a machine state's memory value.  The same address before and
after a transition means the transition left the model's memory as it was:
`zeroMemoryRange` over a range that already reads zero builds nothing. -/
private unsafe def memoryAddrUnsafe (ms : SeLe4n.MachineState) : USize := ptrAddrUnsafe ms.memory

@[implemented_by memoryAddrUnsafe]
private opaque memoryAddr (ms : SeLe4n.MachineState) : USize

private def runCarveChecks : IO Unit := do
  IO.println "-- §5d `.untypedRetype` carves a frame, and `.vspaceMap` maps it (WS-BP BP7.1)"
  let st := carveScenario
  let isErr (e : KernelError) (r : Except KernelError (Unit × SystemState)) : Bool :=
    match r with | .error e' => e' == e | .ok _ => false
  assertBool "the RAM page holds a non-zero byte before the carve"
    (SeLe4n.readMem st.machine (SeLe4n.PAddr.ofNat carveUtBase) == 0xAB)
  match dispatchSyscallAsCurrent (decodeCarve slotUtRetype frameTag 950 slotCarved)
      carveOwner Concurrency.bootCoreId st with
  | .error e => assertBool s!"the carve succeeds (got {repr e})" false
  | .ok ((), st1) => do
    assertBool "the carve stores a frame at the child id, at the capability's free index"
      (frameAt st1 950 == some { base := SeLe4n.PAddr.ofNat carveUtBase })
    assertBool "the free index advances by exactly one page, in the invoked capability"
      (freeIndexAt st slotUtRetype == some 0 &&
       freeIndexAt st1 slotUtRetype == some SeLe4n.pageBytes)
    assertBool "the carved RAM page is zeroed before any capability to it exists"
      (SeLe4n.readMem st1.machine (SeLe4n.PAddr.ofNat carveUtBase) == 0)
    -- WS-ZA: the scrub of a page holding a non-zero byte writes the model's
    -- memory; the scrub of a page that already reads zero leaves it as it was,
    -- so carving and resetting the same page cannot grow the kernel heap.
    assertBool "the scrub of a page holding a non-zero byte writes the model's memory"
      (memoryAddr st1.machine != memoryAddr st.machine)
    match dispatchSyscallAsCurrent (decodeCarve slotUtRetype frameTag 951 9)
        carveOwner Concurrency.bootCoreId st1 with
    | .error e => assertBool s!"a second carve succeeds (got {repr e})" false
    | .ok ((), st2) =>
      assertBool "the scrub of a page that already reads zero leaves the model's memory as it was"
        (memoryAddr st2.machine == memoryAddr st1.machine &&
         SeLe4n.readMem st2.machine (SeLe4n.PAddr.ofNat (carveUtBase + SeLe4n.pageBytes)) == 0)
    assertBool "the destination slot holds a read/write/grant capability to the frame"
      (SystemState.lookupSlotCap st1 { cnode := carveCn, slot := SeLe4n.Slot.ofNat slotCarved }
        == some (frameCapability (SeLe4n.ObjId.ofNat 950)))
    -- The capability the carve handed back is authority over exactly that page.
    match ownerStaged (decodeOwnMap 0x60000 slotCarved permsRWUC) slotOwnVsp st1 with
    | .error e => assertBool s!"the carved frame maps (got {repr e})" false
    | .ok ((), st2) =>
      assertBool "and `.vspaceMap` maps the CARVED page, writable"
        (mappedPaddr st2 carveAsid (SeLe4n.Testing.fixtureUserVAddr 0x60000) == some carveUtBase)
    -- A second carve takes the NEXT page, never the same one.
    match dispatchSyscallAsCurrent (decodeCarve slotUtRetype frameTag 951 9)
        carveOwner Concurrency.bootCoreId st1 with
    | .error e => assertBool s!"a second carve succeeds (got {repr e})" false
    | .ok ((), st3) =>
      assertBool "a second carve takes the next page of the untyped"
        (frameAt st3 951 == some { base := SeLe4n.PAddr.ofNat (carveUtBase + SeLe4n.pageBytes) })
    -- The carve drew its id out of the range, so the range holds no free id
    -- and the id is never drawn again while the frame holds it.
    assertBool "a carve takes its id out of the range (objectStoreCapacityExceeded once it was the last)"
      (isErr .objectStoreCapacityExceeded
        (dispatchSyscallAsCurrent (decodeCarve slotUtRetype frameTag 950 9).d carveOwner
          Concurrency.bootCoreId st1))
  -- A device untyped yields a DEVICE frame, which is left unscrubbed.
  match dispatchSyscallAsCurrent (decodeCarve slotDevUt frameTag 952 slotCarved)
      carveOwner Concurrency.bootCoreId st with
  | .error e => assertBool s!"a device carve succeeds (got {repr e})" false
  | .ok ((), stD) =>
    assertBool "a device untyped yields a device frame at its base"
      (frameAt stD 952 == some { base := SeLe4n.PAddr.ofNat carveDevBase, isDevice := true })
    assertBool "and a device page is NOT scrubbed (a store to MMIO is a command, not a scrub)"
      (SeLe4n.readMem stD.machine (SeLe4n.PAddr.ofNat carveDevBase) == 0xCD)
  -- Every refusal leaves the untyped and the store untouched.
  let refused (r : Except KernelError (Unit × SystemState)) : Bool :=
    match r with | .error _ => true | .ok _ => false
  -- WS-SX SX44: seL4's `decodeUntypedInvocation` asks no right of the untyped
  -- capability, so one WITHOUT `.retype` carves.
  assertBool "an untyped capability WITHOUT `.retype` carves (no right asked, as seL4)"
    (match dispatchSyscallAsCurrent (decodeCarve slotUtNoRetype frameTag 953 slotCarved)
        carveOwner Concurrency.bootCoreId st with
      | .ok ((), stR) => frameAt stR 953 |>.isSome
      | .error _ => false)
  -- Every kind is carved: the endpoint tag the frames-only carve refused is now
  -- the endpoint carve (WS-ZA ZA5.4 part 14).
  match dispatchSyscallAsCurrent (decodeCarve slotUtRetype 1 953 slotCarved)
      carveOwner Concurrency.bootCoreId st with
  | .error e => assertBool s!"a kernel-object tag is carved too (got {repr e})" false
  | .ok ((), stE) =>
    assertBool "a kernel-object tag is carved too: an endpoint at the child id"
      (stE.getObjectType? (SeLe4n.ObjId.ofNat 953) == some .endpoint)
  assertBool "an unknown type tag is refused (invalidTypeTag)"
    (isErr .invalidTypeTag
      (dispatchSyscallAsCurrent (decodeCarve slotUtRetype 10 953 slotCarved) carveOwner Concurrency.bootCoreId st))
  -- seL4's `decodeUntypedInvocation` asks no right of the destination CNode
  -- capability (WS-SX SX6.3, D9): a read-only one names the same CNode.
  assertBool "a destination CNode capability without `.write` names its CNode (seL4)"
    (match dispatchSyscallAsCurrent (decodeCarveAt slotUtRetype frameTag 953 slotOwnCnRO 4 slotCarved)
        carveOwner Concurrency.bootCoreId st with
     | .ok ((), stR) => frameAt stR 953 |>.isSome
     | .error _ => false)
  assertBool "a destination capability that is no CNode capability is failedLookup"
    (isErr (.failedLookup false (.missingCapability 4))
      (dispatchSyscallAsCurrent (decodeCarveAt slotUtRetype frameTag 953 slotOwnVsp 4 slotCarved)
        carveOwner Concurrency.bootCoreId st))
  assertBool "a window past the CNode is rangeError 0 (size - 1)"
    (isErr (.rangeError 0 15)
      (dispatchSyscallAsCurrent (decodeCarve slotUtRetype frameTag 953 16)
        carveOwner Concurrency.bootCoreId st))
  assertBool "an occupied destination slot is refused (targetSlotOccupied)"
    (isErr .targetSlotOccupied
      (dispatchSyscallAsCurrent (decodeCarve slotUtRetype frameTag 953 slotOwnVsp)
        carveOwner Concurrency.bootCoreId st))
  assertBool "an id an object holds is never free, so nothing is drawn (objectStoreCapacityExceeded)"
    (isErr .objectStoreCapacityExceeded
      (dispatchSyscallAsCurrent (decodeCarve slotUtRetype frameTag carveVsp.toNat slotCarved)
        carveOwner Concurrency.bootCoreId st))
  -- The syscall gate checks the capability's type before its right (seL4
  -- dispatches on the cap type first), so a VSpace-root cap is refused there.
  assertBool "a `.retype` capability to a non-untyped object is refused on its type (invalidCapability)"
    (isErr (.invalidCapability 0)
      (dispatchSyscallAsCurrent (decodeCarve slotVspRetype frameTag 953 slotCarved)
        carveOwner Concurrency.bootCoreId st))
  -- An exhausted untyped: three pages, then nothing.
  let carveN : SystemState → Nat → Except KernelError (Unit × SystemState) :=
    fun s n => dispatchSyscallAsCurrent (decodeCarve slotUtRetype frameTag n (n - 950))
      carveOwner Concurrency.bootCoreId s
  match carveN st 960 with
  | .error _ => assertBool "the first of three carves succeeds" false
  | .ok ((), a) => match carveN a 961 with
    | .error _ => assertBool "the second of three carves succeeds" false
    | .ok ((), b) => match carveN b 962 with
      | .error _ => assertBool "the third of three carves succeeds" false
      | .ok ((), c) =>
        assertBool "a fourth carve of a three-page untyped is refused (untypedRegionExhausted)"
          (isErr (.untypedRegionExhausted 0) (carveN c 963))
  assertBool "the carve refusals are refusals (no success path leaks through)"
    (refused (dispatchSyscallAsCurrent (decodeCarve slotVspRetype frameTag 953 slotCarved)
      carveOwner Concurrency.bootCoreId st))

-- ============================================================================
-- §5e  WS-BP BP7.1 (`v0.36.6`) — memory returns to its untyped
-- ============================================================================

/-- Whether the next carve through the untyped capability at `slot` of the
owner's CSpace root resets it, as seL4's `Untyped_Retype` resets a capability
with no derivation child (`retypeFreeIndex`): the slot has no derivation child
and the untyped records no carved object (`retypeResetAdmitted`). -/
private def carveResets (st : SystemState) (slot : Nat) : Bool :=
  let addr : CSpaceAddr := { cnode := carveCn, slot := SeLe4n.Slot.ofNat slot }
  match SystemState.lookupSlotCap st addr with
  | some cap =>
    match cap.target with
    | .object id =>
      match st.getUntyped? id with
      | some ut => !hasCdtChildren st addr && retypeResetAdmitted st addr ut
      | none => false
    | _ => false
  | none => false

/-- `.cspaceRevoke` of `slot` in the owner's CSpace root, invoked on the
writable root capability. -/
private def decodeRevoke (slot : Nat) : SyscallDecodeResult :=
  { capAddr   := SeLe4n.CPtr.ofNat slotOwnCnRW
  , msgInfo   := { length := 1, extraCaps := 0, label := 0 }
  , syscallId := .cspaceRevoke
  , msgRegs   := #[SeLe4n.RegValue.ofNat slot] }

/-- `.cspaceCopy` of `src` to `dst` in the owner's CSpace root, in seL4's
order (`destIndex`, `destDepth`, `srcIndex`, `srcDepth`, rights), invoked on the
grant-bearing root capability, which is also the source root, the invocation's
extra capability 0 (named in the owner's IPC buffer, `carveScenario`); both
indices are resolved at the root's `radix` bits (it has no guard), and the
copy's rights mask is every right (seL4's `seL4_AllRights`), so the copy keeps
the source's. -/
private def decodeCopyAt (radix src dst : Nat) : SyscallDecodeResult :=
  { capAddr   := SeLe4n.CPtr.ofNat slotOwnCnGrant
  , msgInfo   := { length := 5, extraCaps := 1, label := 0 }
  , syscallId := .cspaceCopy
  , msgRegs   := #[SeLe4n.RegValue.ofNat dst, SeLe4n.RegValue.ofNat radix,
                   SeLe4n.RegValue.ofNat src, SeLe4n.RegValue.ofNat radix,
                   SeLe4n.RegValue.ofNat 31] }

/-- `decodeCopyAt` in the 4-bit root every scenario but the table scenario
uses. -/
private def decodeCopy (src dst : Nat) : SyscallDecodeResult := decodeCopyAt 4 src dst

/-- `.tcbSetSpace` on the TCB capability at `tcbSlot`, in seL4-MCS's shape:
MR0 the CSpace root data word (`0`: the root keeps its source capability's
guard), MR1 the VSpace root data word, and three extra capabilities — the
fault endpoint, the new CSpace root, the new VSpace root (`setSpaceAs` stages
them). -/
private def setSpaceDecoded (tcbSlot : Nat) (rootData : Nat := 0) : SyscallDecodeResult :=
  { capAddr   := SeLe4n.CPtr.ofNat tcbSlot
  , msgInfo   := { length := 2, extraCaps := 3, label := 0 }
  , syscallId := .tcbSetSpace
  , msgRegs   := #[SeLe4n.RegValue.ofNat rootData, SeLe4n.RegValue.ofNat 0] }

/-- A slot of the owner's CSpace root no SetSpace scenario fills before it
runs: naming it as the fault endpoint leaves the thread without a handler. -/
private def slotNoFaultHandler : Nat := 15

/-- The owner's `.tcbSetSpace` on the TCB capability at `tcbSlot`, the
capabilities at `cnSlot` and `vrSlot` staged as the new roots (extra
capabilities 1 and 2) and `slotNoFaultHandler` as the fault endpoint (extra
capability 0); the IPC buffer names `slotOwnCnGrant` again after, as
`ownerStaged`. -/
private def setSpaceAs (tcbSlot cnSlot vrSlot : Nat) (rootData : Nat := 0) (st : SystemState) :
    Except KernelError (Unit × SystemState) :=
  match dispatchSyscallAsCurrent (setSpaceDecoded tcbSlot rootData) carveOwner Concurrency.bootCoreId
      (SeLe4n.Testing.withSenderCapAddrs st carveOwner
        #[SeLe4n.CPtr.ofNat slotNoFaultHandler, SeLe4n.CPtr.ofNat cnSlot, SeLe4n.CPtr.ofNat vrSlot]) with
  | .error e => .error e
  | .ok ((), st') =>
    .ok ((), SeLe4n.Testing.withSenderCapAddrs st' carveOwner #[SeLe4n.CPtr.ofNat slotOwnCnGrant])

/-- One step of `runAll`: an invocation run as decoded, or a SetSpace whose
roots `setSpaceAs` stages as extra capabilities. -/
private inductive OwnerStep where
  | call (d : SeededCall)
  | setSpace (tcbSlot cnSlot vrSlot : Nat)
  /-- The page-table entry at `vaddr` in the owner's address space is removed
  by the address space's own unmap transition, leaving every capability's
  record as it was — a record made stale without its capability. -/
  | staleEntry (vaddr : Nat)
  /-- WS-SX SX53.2 part 4: the carved root `root` given pool 0's first free
  ASID (`Architecture.asidPoolAssign`; the dispatched assign is §5q's). -/
  | assign (root : Nat)

instance : Coe SeededCall OwnerStep := ⟨OwnerStep.call⟩
instance : Coe SyscallDecodeResult OwnerStep := ⟨fun d => OwnerStep.call d⟩

/-- The SetSpace step on the TCB capability at `tcbSlot`. -/
private def decodeSetSpace (tcbSlot cnSlot vrSlot : Nat) : OwnerStep :=
  .setSpace tcbSlot cnSlot vrSlot

/-- Run a list of dispatches in order, stopping at the first refusal. -/
private def runAll (st : SystemState) :
    List OwnerStep → Except KernelError SystemState
  | [] => .ok st
  | .setSpace t cn vr :: ds =>
    match setSpaceAs t cn vr 0 st with
    | .error e => .error e
    | .ok ((), st') => runAll st' ds
  | .assign root :: ds =>
    match Architecture.asidPoolAssign (SeLe4n.Testing.BootstrapBuilder.builderAsidPoolId 0)
        (SeLe4n.ObjId.ofNat root) st with
    | .error e => .error e
    | .ok ((), st') => runAll st' ds
  | .staleEntry va :: ds =>
    match Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast Concurrency.bootCoreId
        carveAsid (SeLe4n.Testing.fixtureUserVAddr va) st with
    | .error e => .error e
    | .ok ((), st') => runAll st' ds
  | .call d :: ds =>
    -- WS-SX SX6.3 (D6): a map names the owner's address space as extra
    -- capability 0.
    let r := match d.d.syscallId with
      | .vspaceMap => ownerStaged d.d slotOwnVsp st
      | _ => dispatchSyscallAsCurrent d carveOwner Concurrency.bootCoreId st
    match r with
    | .error e => .error e
    | .ok ((), st') => runAll st' ds

/-- WS-ZA ZA5.4 part 13, seL4's derivation rule on a childless untyped
capability. -/
private def runUntypedCopyChecks : IO Unit := do
  IO.println "-- §5d `.cspaceCopy` of a childless untyped capability sets the source full (WS-ZA ZA5.4)"
  let st := carveScenario
  let isErr (e : KernelError) (r : Except KernelError (Unit × SystemState)) : Bool :=
    match r with | .error e' => e' == e | .ok _ => false
  -- WS-ZA ZA5.4 part 13, seL4's derivation rule on a CHILDLESS untyped
  -- capability: the copy takes the source's free index and the source is set
  -- full (`setUntypedCapAsFull`), so the copy carves and the source cannot.
  match dispatchSyscallAsCurrent (decodeCopy slotUtRetype 10) carveOwner Concurrency.bootCoreId st with
  | .error e => assertBool s!"a copy of a childless untyped capability succeeds (got {repr e})" false
  | .ok ((), stCopy) => do
    assertBool "after the copy the source is full and the copy holds the source's index"
      (freeIndexAt stCopy slotUtRetype == some 0x3000 && freeIndexAt stCopy 10 == some 0)
    assertBool "a carve through the full source is refused (untypedRegionExhausted)"
      (isErr (.untypedRegionExhausted 0)
        (dispatchSyscallAsCurrent (decodeCarve slotUtRetype frameTag 953 11)
          carveOwner Concurrency.bootCoreId stCopy))
    match dispatchSyscallAsCurrent (decodeCarve 10 frameTag 953 11)
        carveOwner Concurrency.bootCoreId stCopy with
    | .error e => assertBool s!"the copy carves (got {repr e})" false
    | .ok ((), stCarved) =>
      assertBool "the copy carves the region's first page and its free index advances"
        (frameAt stCarved 953 == some { base := SeLe4n.PAddr.ofNat carveUtBase } &&
         freeIndexAt stCarved 10 == some SeLe4n.pageBytes)

/-- Memory returns to its untyped by revocation and the next carve: the
revocation removes the frame capabilities and the mappings they recorded, and a
carve through the then childless capability resets it (seL4's
`decodeUntypedInvocation`), reusing the page, zeroed again, and the child id. -/
private def runRevokeThenCarveChecks : IO Unit := do
  IO.println "-- §5e revocation and the next carve hand an untyped's memory back (WS-BP BP7.1)"
  -- Carve two frames, map the first, and map a DEVICE frame from the other
  -- untyped: the revocation must remove the first mapping and keep the device one.
  match runAll carveScenario
      [decodeCarve slotUtRetype frameTag 950 slotCarved,
       decodeCarve slotUtRetype frameTag 951 9,
       decodeOwnMap 0x60000 slotCarved permsRWUC,
       decodeCarve slotDevUt frameTag 952 11,
       decodeOwnMap 0x70000 11 11] with
  | .error e => assertBool s!"the carve-and-map setup succeeds (got {repr e})" false
  | .ok st => do
    assertBool "setup: the carved page is mapped at 0x60000"
      (mappedPaddr st carveAsid (SeLe4n.Testing.fixtureUserVAddr 0x60000) == some carveUtBase)
    assertBool "setup: the device page is mapped at 0x70000"
      (mappedPaddr st carveAsid (SeLe4n.Testing.fixtureUserVAddr 0x70000) == some carveDevBase)
    -- WS-ZA ZA5.4 part 13, seL4's derivation rule: slot 0 has carved, so the
    -- frames in slots 8 and 9 are its derivation children, and a copy of it is
    -- refused (`ensureNoChildren` in `deriveCap`).
    assertBool "a copy of an untyped capability with children is refused (revocationRequired)"
      (match dispatchSyscallAsCurrent (decodeCopy slotUtRetype 10) carveOwner Concurrency.bootCoreId st with
       | .error .revocationRequired => true
       | _ => false)
    assertBool "while the frame capabilities survive the next carve does not reset"
      (!carveResets st slotUtRetype)
    match dispatchSyscallAsCurrent (decodeRevoke slotUtRetype) carveOwner Concurrency.bootCoreId st with
    | .error e => assertBool s!"revoking the untyped capability succeeds (got {repr e})" false
    | .ok ((), stRev) => do
      assertBool "revocation removed both frame capabilities"
        (SystemState.lookupSlotCap stRev { cnode := carveCn, slot := SeLe4n.Slot.ofNat slotCarved }
          == none &&
         SystemState.lookupSlotCap stRev { cnode := carveCn, slot := SeLe4n.Slot.ofNat 9 } == none)
      -- WS-BP BP7.1 (`v0.36.7`): the revocation also REMOVES the mapping the
      -- destroyed frame capability made — seL4's `finaliseCap` → `unmapPage`.
      -- The mapping is read live in the pre-state, so the assertion is known to
      -- discriminate.
      assertBool "before the revocation the destroyed frame capability's mapping is live"
        (mappedPaddr st carveAsid (SeLe4n.Testing.fixtureUserVAddr 0x60000) == some carveUtBase)
      assertBool "the revocation removes the mapping the destroyed frame capability recorded"
        (mappedPaddr stRev carveAsid (SeLe4n.Testing.fixtureUserVAddr 0x60000) == none)
      assertBool "and it leaves the mapping of a page no destroyed capability recorded alone"
        (mappedPaddr stRev carveAsid (SeLe4n.Testing.fixtureUserVAddr 0x70000) == some carveDevBase)
      assertBool "the revoked frames are retired from the object store"
        ((stRev.objects[SeLe4n.ObjId.ofNat 950]?).isNone &&
         (stRev.objects[SeLe4n.ObjId.ofNat 951]?).isNone)
      -- A thread wrote through its mapping before the revocation: the next
      -- owner of the page must not see it.
      let stDirty := { stRev with
        machine := SeLe4n.writeMem stRev.machine (SeLe4n.PAddr.ofNat carveUtBase) 0x5A }
      match dispatchSyscallAsCurrent (decodeCarve slotUtRetype frameTag 950 slotCarved)
          carveOwner Concurrency.bootCoreId stDirty with
      | .error e => assertBool s!"a carve after the revocation succeeds (got {repr e})" false
      | .ok ((), stAgain) => do
        assertBool "the next carve reuses the region's first page and the retired child id"
          (frameAt stAgain 950 == some { base := SeLe4n.PAddr.ofNat carveUtBase })
        assertBool "and the page is zeroed again — the previous owner's write is gone"
          (SeLe4n.readMem stAgain.machine (SeLe4n.PAddr.ofNat carveUtBase) == 0)
        assertBool "the device frame, carved from ANOTHER untyped, is untouched"
          -- mapped once, writable, at 0x70000, so its mapping epoch has advanced
          -- to 1 and its mode is write (WS-SX SX43)
          (frameAt stAgain 952 == some { base := SeLe4n.PAddr.ofNat carveDevBase, isDevice := true,
                                         mapEpoch := 1, writeMode := true })

/-- WS-ZA ZA5.4 part 41: **the carve resets a capability with no derivation
child**, as seL4's `decodeUntypedInvocation` does: through such a capability the
carve starts at index 0, through one with a child at its free index, and an
untyped whose child list still records a carved object is refused as the reset
refuses it. -/
private def runRetypeResetChecks : IO Unit := do
  IO.println "-- §5e `.untypedRetype` through a childless capability resets it (WS-ZA ZA5.4)"
  let isErr (e : KernelError) (r : Except KernelError (Unit × SystemState)) : Bool :=
    match r with | .error e' => e' == e | .ok _ => false
  let carve (slot child dst : Nat) (s : SystemState) :=
    dispatchSyscallAsCurrent (decodeCarve slot frameTag child dst) carveOwner
      Concurrency.bootCoreId s
  match runAll carveScenario
      [decodeCarve slotUtRetype frameTag 950 slotCarved,
       decodeCarve slotUtRetype frameTag 951 9] with
  | .error e => assertBool s!"the two-carve setup succeeds (got {repr e})" false
  | .ok st => do
    assertBool "setup: two carves advanced the invoked capability's free index by two pages"
      (freeIndexAt st slotUtRetype == some (2 * SeLe4n.pageBytes))
    -- The capability has derivation children (the two frames), so the carve
    -- starts at its free index.
    match carve slotUtRetype 952 10 st with
    | .error e => assertBool s!"a third carve succeeds (got {repr e})" false
    | .ok ((), stNext) =>
      assertBool "a carve through a capability with a child carves at its free index"
        (frameAt stNext 952 == some { base := SeLe4n.PAddr.ofNat (carveUtBase + 2 * SeLe4n.pageBytes) } &&
         freeIndexAt stNext slotUtRetype == some (3 * SeLe4n.pageBytes))
    -- A duplicate placed with no derivation of its own is childless, but the
    -- untyped records the frames carved through slot 0: the carve resets, and
    -- the reset refuses.
    match SystemState.lookupSlotCap st { cnode := carveCn, slot := SeLe4n.Slot.ofNat slotUtRetype } with
    | none => assertBool "the untyped capability is in slot 0" false
    | some utCap =>
      match SeLe4n.Kernel.cspaceInsertSlot { cnode := carveCn, slot := SeLe4n.Slot.ofNat 10 }
          (utCap.withFreeIndex 0) st with
      | .error e => assertBool s!"placing the duplicate succeeds (got {repr e})" false
      | .ok ((), stDup) =>
        assertBool "a carve through a childless duplicate over recorded objects is refused (revocationRequired)"
          (isErr .revocationRequired (carve 10 953 11 stDup))
    -- Revoke the frames: the capability is childless, its index still two pages
    -- in, and the untyped records nothing.
    match dispatchSyscallAsCurrent (decodeRevoke slotUtRetype) carveOwner Concurrency.bootCoreId st with
    | .error e => assertBool s!"revoking the untyped capability succeeds (got {repr e})" false
    | .ok ((), stRev) => do
      assertBool "after the revocation the capability keeps its index and the untyped records nothing"
        (freeIndexAt stRev slotUtRetype == some (2 * SeLe4n.pageBytes) &&
         (stRev.getUntyped? carveUt).map (·.children.length) == some 0)
      match carve slotUtRetype 954 slotCarved stRev with
      | .error e => assertBool s!"a carve through the childless capability succeeds (got {repr e})" false
      | .ok ((), stCarved) => do
        assertBool "a carve through a childless capability carves at index 0 (the region's first page)"
          (frameAt stCarved 954 == some { base := SeLe4n.PAddr.ofNat carveUtBase } &&
           freeIndexAt stCarved slotUtRetype == some SeLe4n.pageBytes)
  -- An untyped whose child list records a carved object, under a capability
  -- with no derivation child: the carve resets, and is refused as the reset is.
  let utWithObjChild : UntypedObject :=
    { regionBase := SeLe4n.PAddr.ofNat carveUtBase, regionSize := 0x3000,
      children := [{ objId := carveVsp, offset := 0, size := SeLe4n.pageBytes }] }
  match storeObject carveUt (.untyped utWithObjChild) carveScenario with
  | .error _ => assertBool "the recorded-object fixture stores" false
  | .ok ((), stObj) =>
    assertBool "a carve over an untyped recording a carved object is refused (revocationRequired)"
      (isErr .revocationRequired (carve slotUtRetype 955 slotCarved stObj))

-- ============================================================================
-- §5g  WS-BP BP7.1 slice 4 (`v0.36.8`) — child untypeds, and subtree resets
-- ============================================================================

/-- The untyped tag with a size in MR0's upper bits. -/
private def untypedTagOfSize (sizeBits : Nat) : Nat := 5 + sizeBits * 256

private def runChildUntypedChecks : IO Unit := do
  IO.println "-- §5g `.untypedRetype` carves child untypeds, and a revocation returns the subtree (WS-BP BP7.1)"
  let st := carveScenario
  let isErr (e : KernelError) (r : Except KernelError (Unit × SystemState)) : Bool :=
    match r with | .error e' => e' == e | .ok _ => false
  -- The sizes the decode refuses, before anything is resolved.
  assertBool "a child untyped smaller than a page is refused (invalidArgument)"
    (isErr (.invalidArgument 0) (dispatchSyscallAsCurrent
      (decodeCarve slotUtRetype (untypedTagOfSize 11) 970 12) carveOwner Concurrency.bootCoreId st))
  assertBool "a child untyped above seL4_MaxUntypedBits is refused (invalidArgument)"
    (isErr (.invalidArgument 0) (dispatchSyscallAsCurrent
      (decodeCarve slotUtRetype (untypedTagOfSize 48) 970 12) carveOwner Concurrency.bootCoreId st))
  assertBool "a frame with a non-zero size is refused (invalidArgument) — a frame is one page"
    (isErr (.invalidArgument 0) (dispatchSyscallAsCurrent
      (decodeCarve slotUtRetype (frameTag + 12 * 256) 970 12) carveOwner Concurrency.bootCoreId st))
  -- seL4's `NotEnoughMemory` answers the bytes the untyped has left: all of
  -- its three pages (0x3000), nothing carved yet.
  assertBool "a child larger than the parent's free region is refused (untypedRegionExhausted 0x3000)"
    (isErr (.untypedRegionExhausted 0x3000) (dispatchSyscallAsCurrent
      (decodeCarve slotUtRetype (untypedTagOfSize 14) 970 12) carveOwner Concurrency.bootCoreId st))
  -- Carve a one-page child untyped into slot 12, a frame out of it into slot 13,
  -- and map the frame.
  match dispatchSyscallAsCurrent (decodeCarve slotUtRetype (untypedTagOfSize 12) 970 12)
      carveOwner Concurrency.bootCoreId st with
  | .error e => assertBool s!"the child-untyped carve succeeds (got {repr e})" false
  | .ok ((), st1) => do
    assertBool "the child untyped is the parent's first page, parent stamped, nothing carved"
      ((st1.getUntyped? (SeLe4n.ObjId.ofNat 970)).map
          (fun u => (u.regionBase.toNat, u.regionSize, u.parent,
                     u.children.length, u.isDevice))
        == some (carveUtBase, SeLe4n.pageBytes, some carveUt, 0, false) &&
       freeIndexAt st1 12 == some 0)
    assertBool "the parent capability's free index advances by the child's size"
      (freeIndexAt st1 slotUtRetype == some SeLe4n.pageBytes)
    assertBool "carving an untyped writes none of its memory (the frame carve zeroes a page)"
      (SeLe4n.readMem st1.machine (SeLe4n.PAddr.ofNat carveUtBase) == 0xAB)
    assertBool "the destination holds a read/write/retype capability to the child"
      (SystemState.lookupSlotCap st1 { cnode := carveCn, slot := SeLe4n.Slot.ofNat 12 }
        == some (untypedCapability (SeLe4n.ObjId.ofNat 970)))
    assertBool "the child's id left the range with the carve, so nothing overwrites it (objectStoreCapacityExceeded)"
      (isErr .objectStoreCapacityExceeded (dispatchSyscallAsCurrent
        (decodeCarve slotUtRetype frameTag 970 13).d carveOwner Concurrency.bootCoreId st1))
    match runAll st1
        [decodeCarve 12 frameTag 971 13,
         decodeOwnMap 0x60000 13 permsRWUC] with
    | .error e => assertBool s!"carving a frame from the child and mapping it succeeds (got {repr e})" false
    | .ok st2 => do
      assertBool "the grandchild frame is the child's first page (mapped once, writable: epoch 1, mode write)"
        (frameAt st2 971 == some { base := SeLe4n.PAddr.ofNat carveUtBase, mapEpoch := 1, writeMode := true })
      assertBool "and the frame carve zeroed it"
        (SeLe4n.readMem st2.machine (SeLe4n.PAddr.ofNat carveUtBase) == 0)
      assertBool "and it maps"
        (mappedPaddr st2 carveAsid (SeLe4n.Testing.fixtureUserVAddr 0x60000) == some carveUtBase)
      assertBool "the child is exhausted after one page (untypedRegionExhausted)"
        (isErr (.untypedRegionExhausted 0)
          (dispatchSyscallAsCurrent (decodeCarve 12 frameTag 972 14) carveOwner Concurrency.bootCoreId st2))
      -- One revocation of the parent capability reaches the child's capability
      -- AND the grandchild frame's, which was derived from it.
      match dispatchSyscallAsCurrent (decodeRevoke slotUtRetype) carveOwner Concurrency.bootCoreId st2 with
      | .error e => assertBool s!"revoking the parent capability succeeds (got {repr e})" false
      | .ok ((), stRev) => do
        assertBool "the revocation removed the child's and the grandchild frame's capabilities"
          (SystemState.lookupSlotCap stRev { cnode := carveCn, slot := SeLe4n.Slot.ofNat 12 }
            == none &&
           SystemState.lookupSlotCap stRev { cnode := carveCn, slot := SeLe4n.Slot.ofNat 13 }
            == none)
        -- The revocation deleted the child untyped's last capability, so the
        -- final delete retired the child with it (WS-ZA ZA5.4 part 26: an
        -- untyped is retired and spliced out of the derivation tree), the
        -- grandchild frame having been retired with its own capability: the
        -- parent records no child, and no memory is stranded.
        assertBool "the revocation retires the child untyped and the grandchild frame"
          ((stRev.objects[SeLe4n.ObjId.ofNat 970]?).isNone &&
           (stRev.objects[SeLe4n.ObjId.ofNat 971]?).isNone &&
           (stRev.getUntyped? carveUt).map (·.children.length) == some 0)
        assertBool "and the grandchild's page is mapped nowhere"
          (mappedPaddr stRev carveAsid (SeLe4n.Testing.fixtureUserVAddr 0x60000) == none)
        -- Both ids and the memory are reusable: carve a larger child in the same place.
        match dispatchSyscallAsCurrent
            (decodeCarve slotUtRetype (untypedTagOfSize 13) 971 12)
            carveOwner Concurrency.bootCoreId stRev with
        | .error e => assertBool s!"a carve after the subtree revocation succeeds (got {repr e})" false
        | .ok ((), stAgain) =>
          assertBool "the next child reuses the region's start and a retired id"
            ((stAgain.getUntyped? (SeLe4n.ObjId.ofNat 971)).map
                (fun u => (u.regionBase.toNat, u.regionSize))
              == some (carveUtBase, 2 * SeLe4n.pageBytes))
  -- A device untyped yields a device child, and that child a device frame.
  match runAll st
      [decodeCarve slotDevUt (untypedTagOfSize 12) 975 12,
       decodeCarve 12 frameTag 976 13] with
  | .error e => assertBool s!"a device child and its frame carve (got {repr e})" false
  | .ok stD => do
    assertBool "a device untyped's child untyped is a device untyped"
      ((stD.getUntyped? (SeLe4n.ObjId.ofNat 975)).map (·.isDevice) == some true)
    assertBool "and its frame is a device frame, left unscrubbed"
      (frameAt stD 976 == some { base := SeLe4n.PAddr.ofNat carveDevBase, isDevice := true } &&
       SeLe4n.readMem stD.machine (SeLe4n.PAddr.ofNat carveDevBase) == 0xCD)

-- ============================================================================
-- §5f  WS-BP BP7.1 (`v0.36.7`) — a frame capability owns the mapping it made
-- ============================================================================

/-- `.cspaceDelete` of `slot` in the owner's CSpace root, invoked on the
writable root capability. -/
private def decodeDelete (slot : Nat) : SyscallDecodeResult :=
  { capAddr   := SeLe4n.CPtr.ofNat slotOwnCnRW
  , msgInfo   := { length := 1, extraCaps := 0, label := 0 }
  , syscallId := .cspaceDelete
  , msgRegs   := #[SeLe4n.RegValue.ofNat slot] }

/-- `Page_Unmap` (`.vspaceUnmap`) on the owner's frame capability at
`frameSlot`, with no message word: it removes the mapping that capability
records and clears the record. -/
private def decodeOwnUnmap (frameSlot : Nat) : SyscallDecodeResult :=
  { capAddr   := SeLe4n.CPtr.ofNat frameSlot
  , msgInfo   := { length := 0, extraCaps := 0, label := 0 }
  , syscallId := .vspaceUnmap
  , msgRegs   := #[] }

/-- The mapping record on the capability in the owner's root at `slot`. -/
private def recordAt (st : SystemState) (slot : Nat) : Option FrameMapping :=
  (SystemState.lookupSlotCap st { cnode := carveCn, slot := SeLe4n.Slot.ofNat slot }).bind
    (·.mapping)

/-- Is the mapping a slot's capability records still its own?  The live reading. -/
private def recordLive (st : SystemState) (slot : Nat) : Bool :=
  match SystemState.lookupSlotCap st { cnode := carveCn, slot := SeLe4n.Slot.ofNat slot } with
  | some cap => capabilityMappingLive st cap
  | none => false

/-- The retired reading (before PR #904's review, `v0.36.41`): a record is live
whenever its ASID still maps its address to its frame's page — the mapping epoch
ignored.  Spelled here and nowhere else, so the witness can show the difference. -/
private def retiredRecordLive (st : SystemState) (slot : Nat) : Bool :=
  match SystemState.lookupSlotCap st { cnode := carveCn, slot := SeLe4n.Slot.ofNat slot } with
  | some cap =>
    match capabilityMappedPage st cap with
    | some p => mappedPageLive st { p with epoch := none }
    | none => false
  | none => false

-- ============================================================================
-- §5i  WS-BP BP7.1 slice 4b (`v0.36.10`) — an address space is carved memory
-- ============================================================================

/-- The VSpace-root tag. -/
private def vspaceRootTag : Nat := 4

/-- `.vspaceMap` of the frame at `frameSlot` into the address space at
`rootSlot` (extra capability 0, under that root's own ASID: WS-SX SX6.3, D6),
at `vaddr` past the user window's base. -/
private def mapVia (rootSlot vaddr frameSlot perms : Nat) (st : SystemState) :
    Except KernelError (Unit × SystemState) :=
  ownerStaged (decodeOwnMap vaddr frameSlot perms) rootSlot st

/-- The root stored at `oid`, if one is. -/
private def rootAt (st : SystemState) (oid : Nat) : Option VSpaceRoot :=
  st.getVSpaceRoot? (SeLe4n.ObjId.ofNat oid)

private def runCarvedRootChecks : IO Unit := do
  IO.println "-- §5i `.untypedRetype` carves a VSpace root, and its final delete retires it (WS-BP BP7.1)"
  let st := carveScenario
  let isErr (e : KernelError) (r : Except KernelError (Unit × SystemState)) : Bool :=
    match r with | .error e' => e' == e | .ok _ => false
  let one := SeLe4n.ASID.ofNat 1
  assertBool "a VSpace root with a non-zero size is refused (invalidArgument) — a root is one page"
    (isErr (.invalidArgument 0) (dispatchSyscallAsCurrent
      (decodeCarve slotUtRetype (vspaceRootTag + 256) 980 12) carveOwner Concurrency.bootCoreId st))
  assertBool "a device untyped cannot back a VSpace root (untypedDeviceRestriction) — a table is RAM"
    (isErr .untypedDeviceRestriction (dispatchSyscallAsCurrent
      (decodeCarve slotDevUt vspaceRootTag 980 12) carveOwner Concurrency.bootCoreId st))
  match runAll st
      [decodeCarve slotUtRetype vspaceRootTag 980 12,
       decodeCarve slotUtRetype vspaceRootTag 981 13,
       decodeCarve slotUtRetype frameTag 982 14] with
  | .error e => assertBool s!"carving two roots and a frame succeeds (got {repr e})" false
  | .ok st0 => do
    assertBool "a carved root holds no ASID and the table binds nothing for it"
      ((rootAt st0 980).map (·.asid) == some SeLe4n.ASID.invalid &&
       (rootAt st0 981).map (·.asid) == some SeLe4n.ASID.invalid &&
       st0.asidLookup one == none)
    -- Two unassigned roots share `ASID.invalid` beside the boot root's
    -- assigned ASID; the runtime uniqueness check, like `vspaceAsidRootsUnique`,
    -- ranges over assigned ASIDs only, so it passes on every root.
    let rootIds := [SeLe4n.ObjId.ofNat 980, SeLe4n.ObjId.ofNat 981, carveVsp]
    let uniq0 := vspaceAsidUniquenessChecks rootIds st0
    assertBool "two unassigned roots beside an assigned one pass the ASID uniqueness check"
      (uniq0.all (·.2) && uniq0.length == 1)
    -- The check still refuses two roots that share an assigned ASID.
    let clash := st0.withObjectStored (SeLe4n.ObjId.ofNat 981)
      (.vspaceRoot (fixtureMappableRoot carveAsid (SeLe4n.PAddr.ofNat 0x7E000)))
    let uniqClash := vspaceAsidUniquenessChecks rootIds clash
    assertBool "two roots sharing an assigned ASID fail the ASID uniqueness check"
      (uniqClash.length == 2 && uniqClash.all (!·.2))
    let .ok st1 := runAll st0 [.assign 980, .assign 981]
      | assertBool "assigning both carved roots succeeds" false
    assertBool "the first root assigned takes pool 0's least free ASID (1), not 0"
      ((rootAt st1 980).map (·.asid) == some one && st1.asidLookup one == some (SeLe4n.ObjId.ofNat 980))
    assertBool "the second root takes the next free ASID (2)"
      ((rootAt st1 981).map (·.asid) == some (SeLe4n.ASID.ofNat 2))
    assertBool "the boot-configured root keeps its own ASID"
      (st1.asidLookup carveAsid == some carveVsp)
    assertBool "the first root's table base is the untyped's first page"
      ((rootAt st1 980).bind (·.tableBase) == some (SeLe4n.PAddr.ofNat carveUtBase))
    assertBool "and the carve zeroed that page (it held 0xAB)"
      (SeLe4n.readMem st1.machine (SeLe4n.PAddr.ofNat carveUtBase) == 0)
    assertBool "the destination holds a read/write capability to the root"
      (SystemState.lookupSlotCap st1 { cnode := carveCn, slot := SeLe4n.Slot.ofNat 12 }
        == some (vspaceRootCapability (SeLe4n.ObjId.ofNat 980)))
    -- `v0.36.12`: a carved address space holds no table below its root until
    -- one is installed (§5k), so the frame has no walk to hang from.
    assertBool "the frame is refused in a carved address space with no tables (translationFault)"
      (isErr .translationFault (mapVia 12 0x70000 14 permsRWUC st1))
    -- WS-ZA ZA5.4 part 21: the live revocation retires each carved object with
    -- its last capability, the roots' ASIDs with them.
    match dispatchSyscallAsCurrent (decodeRevoke slotUtRetype) carveOwner Concurrency.bootCoreId st1 with
    | .error e => assertBool s!"revoking the untyped capability succeeds (got {repr e})" false
    | .ok ((), stLive) => do
      assertBool "the revocation retires both roots and the frame, releasing the roots' ASIDs"
        ((stLive.objects[SeLe4n.ObjId.ofNat 980]?).isNone &&
         (stLive.objects[SeLe4n.ObjId.ofNat 981]?).isNone &&
         (stLive.objects[SeLe4n.ObjId.ofNat 982]?).isNone &&
         stLive.asidLookup one == none && stLive.asidLookup (SeLe4n.ASID.ofNat 2) == none &&
         (Architecture.shootdownPostedOps st1 stLive).contains (Architecture.encodeAsidInvalidation one))
      -- Nothing carved survives, so the next carve through the childless
      -- capability resets it (seL4 resets inside Retype).
      match runAll stLive [decodeCarve slotUtRetype vspaceRootTag 980 12, .assign 980] with
      | .error e => assertBool s!"a root carve and assign after the revocation succeeds (got {repr e})" false
      | .ok stAgain =>
        assertBool "the next root reuses the released ASID and the region's first page"
          ((rootAt stAgain 980).map (fun r => (r.asid, r.tableBase))
            == some (one, some (SeLe4n.PAddr.ofNat carveUtBase)) &&
           stAgain.asidLookup carveAsid == some carveVsp)

private def runFrameFinaliseChecks : IO Unit := do
  IO.println "-- §5f a frame capability owns the mapping it made (WS-BP BP7.1)"
  let isErr (e : KernelError) (r : Except KernelError (Unit × SystemState)) : Bool :=
    match r with | .error e' => e' == e | .ok _ => false
  -- Carve two frames (slots 8, 9), map the first through slot 8 at 0x60000,
  -- and copy slot 8 to slot 12.
  match runAll carveScenario
      [decodeCarve slotUtRetype frameTag 950 slotCarved,
       decodeCarve slotUtRetype frameTag 951 9,
       decodeOwnMap 0x60000 slotCarved permsRWUC,
       decodeCopy slotCarved 12] with
  | .error e => assertBool s!"the carve-map-copy setup succeeds (got {repr e})" false
  | .ok st => do
    assertBool "the map records the mapping on the capability that made it"
      (recordAt st slotCarved == some { asid := carveAsid, vaddr := SeLe4n.Testing.fixtureUserVAddr 0x60000 })
    assertBool "a copy carries no mapping record (seL4's `deriveCap`)"
      (recordAt st 12 == none &&
       (SystemState.lookupSlotCap st { cnode := carveCn, slot := SeLe4n.Slot.ofNat 12 }).isSome)
    -- seL4's `Page_Map` on a capability whose mapping is live: another
    -- address is refused (`InvalidArgument`); its own address is a remap with
    -- the new rights, the record unchanged.
    assertBool "a capability whose mapping is live cannot map at another address (invalidArgument 0, the address word)"
      (isErr (.invalidArgument 0)
        (ownerStaged (decodeOwnMap 0x61000 slotCarved permsRWUC) slotOwnVsp st))
    let va := SeLe4n.Testing.fixtureUserVAddr 0x60000
    match ownerStaged (decodeOwnMap 0x60000 slotCarved permsRUC) slotOwnVsp st with
    | .error e => assertBool s!"a remap at the capability's own address succeeds (got {repr e})" false
    | .ok ((), stR) =>
      assertBool "the remap keeps the page, now read-only, recorded live at the same ASID and address"
        (mappedPaddr stR carveAsid va == mappedPaddr st carveAsid va &&
         (match resolveAsidRoot stR carveAsid with
          | some (_, root) => (VSpaceRoot.lookup root va).map (fun p => p.2.write) == some false
          | none => false) &&
         (recordAt stR slotCarved).map (fun m => (m.asid, m.vaddr)) == some (carveAsid, va) &&
         recordLive stR slotCarved)
    -- The copy maps the same frame a second time, and deleting the COPY removes
    -- exactly the mapping the copy made.
    match ownerStaged (decodeOwnMap 0x61000 12 permsRWUC) slotOwnVsp st with
    | .error e => assertBool s!"the copy maps the frame again (got {repr e})" false
    | .ok ((), st2) => do
      assertBool "setup: the frame is mapped twice"
        (mappedPaddr st2 carveAsid (SeLe4n.Testing.fixtureUserVAddr 0x60000) == some carveUtBase &&
         mappedPaddr st2 carveAsid (SeLe4n.Testing.fixtureUserVAddr 0x61000) == some carveUtBase)
      match dispatchSyscallAsCurrent (decodeDelete 12) carveOwner Concurrency.bootCoreId st2 with
      | .error e => assertBool s!"deleting the copy succeeds (got {repr e})" false
      | .ok ((), st3) => do
        assertBool "deleting a frame capability removes the mapping it made"
          (mappedPaddr st3 carveAsid (SeLe4n.Testing.fixtureUserVAddr 0x61000) == none)
        assertBool "and leaves the mapping another capability made alone"
          (mappedPaddr st3 carveAsid (SeLe4n.Testing.fixtureUserVAddr 0x60000) == some carveUtBase)
        assertBool "RETIRED: the non-finalising delete left the deleted capability's mapping in place"
          (match cspaceDeleteSlot { cnode := carveCn, slot := SeLe4n.Slot.ofNat 12 } st2 with
            | .ok ((), stOld) =>
                mappedPaddr stOld carveAsid (SeLe4n.Testing.fixtureUserVAddr 0x61000) == some carveUtBase
            | .error _ => false)
  -- A STALE record: the entry at 0x60000 goes without slot 8's capability
  -- (seL4 reaches this when `Page_Map` writes another frame over the entry),
  -- and the OTHER frame is mapped there.  Deleting slot 8 — whose record still
  -- names 0x60000 — must not remove a mapping it did not make.  (A fresh
  -- chain, with no copy of slot 8: a deleted copy's CDT node keeps its parent
  -- a derivation parent until a revocation, as it always has.)
  match runAll carveScenario
      [decodeCarve slotUtRetype frameTag 950 slotCarved,
       decodeCarve slotUtRetype frameTag 951 9,
       decodeOwnMap 0x60000 slotCarved permsRWUC,
       .staleEntry 0x60000,
       decodeOwnMap 0x60000 9 permsRWUC] with
  | .error e => assertBool s!"the map-stale-remap setup succeeds (got {repr e})" false
  | .ok st4 => do
    assertBool "setup: 0x60000 now maps the second frame, and slot 8's record is stale"
      (mappedPaddr st4 carveAsid (SeLe4n.Testing.fixtureUserVAddr 0x60000)
          == some (carveUtBase + SeLe4n.pageBytes) &&
       recordAt st4 slotCarved == some { asid := carveAsid, vaddr := SeLe4n.Testing.fixtureUserVAddr 0x60000 })
    -- seL4's `performPageInvocationUnmap` on the stale capability: `unmapPage`
    -- finds the entry holds another frame and leaves it; the record is cleared.
    match dispatchSyscallAsCurrent (decodeOwnUnmap slotCarved) carveOwner Concurrency.bootCoreId st4 with
    | .error e => assertBool s!"Page_Unmap of the stale-record capability succeeds (got {repr e})" false
    | .ok ((), stU) =>
      assertBool "Page_Unmap of a stale record leaves the other frame's mapping and clears the record"
        (mappedPaddr stU carveAsid (SeLe4n.Testing.fixtureUserVAddr 0x60000)
            == some (carveUtBase + SeLe4n.pageBytes) &&
         recordAt stU slotCarved == none &&
         recordAt stU 9 == recordAt st4 9)
    match dispatchSyscallAsCurrent (decodeDelete slotCarved) carveOwner Concurrency.bootCoreId st4 with
    | .error e => assertBool s!"deleting the stale-record capability succeeds (got {repr e})" false
    | .ok ((), st5) =>
      assertBool "a stale record removes nothing: the other frame's mapping survives"
        (mappedPaddr st5 carveAsid (SeLe4n.Testing.fixtureUserVAddr 0x60000)
          == some (carveUtBase + SeLe4n.pageBytes))
    -- A stale record does not block a fresh map of its capability.
    match ownerStaged (decodeOwnMap 0x62000 slotCarved permsRWUC) slotOwnVsp st4 with
    | .error e => assertBool s!"a capability with a stale record maps again (got {repr e})" false
    | .ok ((), st6) =>
      assertBool "and the new mapping replaces the stale record (the frame's second: epoch 1)"
        (recordAt st6 slotCarved
          == some { asid := carveAsid, vaddr := SeLe4n.Testing.fixtureUserVAddr 0x62000,
                    epoch := 1 })
  -- PR #904 review (`v0.36.41`): the SAME frame remapped at the SAME address,
  -- through another capability to it, after the first mapping's entry went
  -- without its capability.  A record naming only the ASID, the address and the page
  -- cannot tell the second mapping from its own; the mapping epoch can.  The
  -- copy is taken before either mapping (so it carries no record) and is the one
  -- whose record goes stale — a leaf, so it can be deleted without a revocation.
  -- The retired reading is computed beside the live one.
  match runAll carveScenario
      [decodeCarve slotUtRetype frameTag 950 slotCarved,
       decodeCopy slotCarved 15,
       decodeOwnMap 0x60000 15 permsRWUC,
       .staleEntry 0x60000,
       decodeOwnMap 0x60000 slotCarved permsRWUC] with
  | .error e => assertBool s!"the same-frame remap setup succeeds (got {repr e})" false
  | .ok st7 => do
    let va := SeLe4n.Testing.fixtureUserVAddr 0x60000
    assertBool "setup: the copy records epoch 0, slot 8 epoch 1, and one translation"
      (recordAt st7 15 == some { asid := carveAsid, vaddr := va, epoch := 0 } &&
       recordAt st7 slotCarved == some { asid := carveAsid, vaddr := va, epoch := 1 } &&
       mappedPaddr st7 carveAsid va == some carveUtBase)
    assertBool "RETIRED: an ASID/address/page record takes the copy's stale record for live"
      (retiredRecordLive st7 15)
    assertBool "LIVE: the epoch says the copy's record is stale and slot 8's is live"
      (!recordLive st7 15 && recordLive st7 slotCarved)
    match dispatchSyscallAsCurrent (decodeDelete 15) carveOwner Concurrency.bootCoreId st7 with
    | .error e => assertBool s!"deleting the stale capability succeeds (got {repr e})" false
    | .ok ((), st8) => do
      assertBool "deleting the stale capability leaves the other capability's mapping in place"
        (mappedPaddr st8 carveAsid va == some carveUtBase)
      -- (A deleted copy's CDT node keeps slot 8 a derivation parent until a
      -- revocation, so slot 8 is revoked, then deleted.)
      match runAll st8 [decodeRevoke slotCarved, decodeDelete slotCarved] with
      | .error e => assertBool s!"deleting the mapping's own capability succeeds (got {repr e})" false
      | .ok st9 =>
        assertBool "and deleting the capability that made the mapping removes it"
          (mappedPaddr st9 carveAsid va == none)
  -- A CNode whose ONLY obstacle to an in-place retype is a mapping record: a
  -- fresh CNode holding one frame capability with no CDT node at all, so no
  -- derivation-parent guard can be what refuses it.  The control is the same
  -- CNode with the record stripped.
  let recCap : Capability :=
    (frameCapability (SeLe4n.ObjId.ofNat 950)).withMapping
      (some { asid := carveAsid, vaddr := SeLe4n.Testing.fixtureUserVAddr 0x60000 })
  let lone (cap : Capability) : CNode :=
    CNode.ofList 4 [(SeLe4n.Slot.ofNat 0, cap)]
  let retypeLone (cap : Capability) : Bool :=
    match storeObject (SeLe4n.ObjId.ofNat 970) (.cnode (lone cap)) carveScenario with
    | .error _ => false
    | .ok ((), stL) =>
      match lifecyclePreRetypeCleanup stL (SeLe4n.ObjId.ofNat 970) (.cnode (lone cap))
          (.endpoint {}) with
      | .error .revocationRequired => false
      | .error _ => false
      | .ok _ => true
  assertBool "the destroy cleanup refuses a CNode holding a capability that records a mapping"
    (!retypeLone recCap)
  assertBool "CONTROL: the same CNode with the record stripped is cleaned"
    (retypeLone recCap.withoutMapping)
  -- The boot admits no configured record: every mapping is one a capability made.
  assertBool "the boot refuses a configured capability that records a mapping"
    (!SeLe4n.Platform.Boot.bootSafeCapCheck
      ((frameCapability (SeLe4n.ObjId.ofNat 950)).withMapping
        (some { asid := carveAsid, vaddr := SeLe4n.Testing.fixtureUserVAddr 0x60000 })))
  assertBool "CONTROL: and admits the same capability with no record"
    (SeLe4n.Platform.Boot.bootSafeCapCheck (frameCapability (SeLe4n.ObjId.ofNat 950)))

private def runAuthorizedChecks : IO Unit := do
  IO.println "-- §6 authorized callers still succeed"
  match scenario victimRootCap with
  | none => assertBool "the authorized scenario builds" false
  | some st => do
    -- `.vspaceUnifyInstruction` with genuine authority over the victim's
    -- address space.
    match dispatchSyscallAsCurrent (decode2 .vspaceUnifyInstruction 7 0x40000) attacker Concurrency.bootCoreId st with
    | .error _ => assertBool "authorized `.vspaceUnifyInstruction` succeeds" false
    | .ok ((), st') => do
      assertBool "authorized `.vspaceUnifyInstruction` succeeds" true
      assertBool "and records the unify operand for the victim's page"
        (st'.pendingIcacheMaintenance == [ICacheInvalidation.unifyPage victimPaddr])
    -- `.vspaceMap` into the address space the capability names.
    match mapAs (decodeMap 0x50000 slotFrameRO) st with
    | .error _ => assertBool "authorized `.vspaceMap` succeeds" false
    | .ok ((), st') => do
      assertBool "authorized `.vspaceMap` succeeds" true
      assertBool "and the new mapping is installed"
        (stillMapped st' victimAsid freshVaddr)
      assertBool "and stamps a mapping epoch for it"
        (holdsEpoch st' victimAsid freshVaddr)
      assertBool "and records the mapping on the frame capability that made it"
        ((attackerRecord st' slotFrameRO).map (·.vaddr) == some freshVaddr)
      -- Another capability to the same frame records no mapping, so its unmap
      -- removes nothing (seL4: `capFMappedASID` is zero, `unmapPage` is skipped).
      match dispatchSyscallAsCurrent (decodeFrameUnmap slotFrameRW) attacker Concurrency.bootCoreId st' with
      | .error e => assertBool s!"unmapping through a capability with no record succeeds (got {repr e})" false
      | .ok ((), sOther) =>
        assertBool "and leaves the other capability's mapping and record in place"
          (stillMapped sOther victimAsid freshVaddr &&
           (attackerRecord sOther slotFrameRO).map (·.vaddr) == some freshVaddr)
      -- Map then unmap through the mapping's own capability leaves no entry
      -- behind, so the epoch table stays bounded by the live mappings, and the
      -- capability's record is cleared (seL4's `performPageInvocationUnmap`).
      match dispatchSyscallAsCurrent (decodeFrameUnmap slotFrameRO) attacker Concurrency.bootCoreId st' with
      | .error e => assertBool s!"unmapping through the mapping's own capability succeeds (got {repr e})" false
      | .ok ((), st'') => do
        assertBool "unmapping removes the mapping and erases its mapping-epoch entry"
          (!(stillMapped st'' victimAsid freshVaddr) && !(holdsEpoch st'' victimAsid freshVaddr))
        assertBool "and clears the capability's mapping record"
          (attackerRecord st'' slotFrameRO == none)
        assertBool "the victim's other page is untouched"
          (stillMapped st'' victimAsid victimVaddr)
        assertBool "a second unmap of the same capability succeeds and changes no mapping"
          (match dispatchSyscallAsCurrent (decodeFrameUnmap slotFrameRO) attacker Concurrency.bootCoreId st'' with
           | .ok ((), s3) => !(stillMapped s3 victimAsid freshVaddr) && stillMapped s3 victimAsid victimVaddr &&
               attackerRecord s3 slotFrameRO == none
           | .error _ => false)
        assertBool "and the capability maps again once its record is cleared"
          ((mapAs (decodeMap 0x50000 slotFrameRO) st'').isOk)
  -- A caller acting on its OWN address space with its own root capability.
  match scenario ownRootCap with
  | none => assertBool "the own-AS scenario builds" false
  | some st =>
    assertBool "a caller may map into its OWN address space with its own root cap"
      (match mapAs (decodeMap 0x50000 slotFrameRO) st with
        | .ok ((), st') => stillMapped st' attackerAsid freshVaddr
        | .error _ => false)

-- ============================================================================
-- §5j  WS-BP BP7.1 (`v0.36.11`) — a thread runs in a carved address space
-- ============================================================================

private def spaceWorker : SeLe4n.ThreadId := ⟨945⟩
private def slotWorkerTcb : Nat := 10  -- a writable capability to the suspended worker
private def slotOwnerTcb  : Nat := 11  -- a writable capability to the running owner

/-- §5d's scenario with a **suspended** worker thread and two TCB capabilities
in the owner's CSpace root: one to the worker, one to the owner itself.  The
worker's space slots start empty, as a carved thread's do (WS-ZA ZA5.4 part
14): a capability written into them by hand would be in no derivation tree, so
its slot would read as the final capability to the owner's own roots (part
20's `capIsFinal` reads the slot's links), and its replace would retire them
(part 22). -/
private def spaceScenario : SystemState :=
  let st := carveScenario
  let worker : TCB :=
    { tid := spaceWorker, priority := ⟨10⟩, domain := ⟨0⟩,
      ipcBuffer := SeLe4n.VAddr.ofNat 4096 }
  let st1 := match storeObject spaceWorker.toObjId (.tcb worker) st with
    | .ok ((), s) => s
    | .error _ => st
  match st1.getCNode? carveCn with
  | none => st1
  | some cn =>
    let cn' := (cn.insert (SeLe4n.Slot.ofNat slotWorkerTcb)
        (frameCapTo spaceWorker.toObjId [.read, .write])).insert
      (SeLe4n.Slot.ofNat slotOwnerTcb) (frameCapTo carveOwner.toObjId [.read, .write])
    match storeObject carveCn (.cnode cn') st1 with
    | .ok ((), s) => s
    | .error _ => st1

/-- The retired reading of "suspended": the stored flag alone.  Spelled here and
nowhere else, so the witness can show the live check discriminates. -/
private def flagOnlySuspended (st : SystemState) (tid : SeLe4n.ThreadId) : Bool :=
  match st.getTcb? tid with
  | some t => t.threadState == .Inactive
  | none => false

/-- The roots a thread names, if it is stored. -/
private def rootsOf (st : SystemState) (tid : SeLe4n.ThreadId) : Option (SeLe4n.ObjId × SeLe4n.ObjId) :=
  (st.getTcb? tid).map (fun t => (t.cspaceRoot, t.vspaceRoot))

/-- The thread is stored and its space slot `slot` holds no capability. -/
private def spaceSlotEmpty (st : SystemState) (tid : SeLe4n.ThreadId) (slot : SeLe4n.Slot) : Bool :=
  match st.getTcb? tid with
  | some t => (t.spaceSlotCap slot).isNone
  | none => false

private def runSetSpaceChecks : IO Unit := do
  IO.println "-- §5j `.tcbSetSpace` puts a suspended thread in a carved address space (WS-BP BP7.1)"
  let st := spaceScenario
  let isErr (e : KernelError) (r : Except KernelError (Unit × SystemState)) : Bool :=
    match r with | .error e' => e' == e | .ok _ => false
  let root := SeLe4n.ObjId.ofNat 980
  match runAll st [decodeCarve slotUtRetype vspaceRootTag 980 12, .assign 980] with
  | .error e => assertBool s!"carving and assigning a root succeeds (got {repr e})" false
  | .ok st1 => do
    -- The refusals, each on the state the success runs on.
    -- seL4's `decodeSetSpace` asks no right of either root (its CNode and
    -- VSpace capabilities carry none): a read-only CSpace root and a VSpace
    -- root without `.write` are admitted, and each installed copy keeps only
    -- the rights its source holds.
    let slotRights (st' : SystemState) (slot : SeLe4n.Slot) : Option (List AccessRight) :=
      ((st'.getTcb? spaceWorker).bind (·.spaceSlotCap slot)).map
        (fun c => [AccessRight.read, .write, .grant, .grantReply, .retype].filter c.hasRight)
    match setSpaceAs slotWorkerTcb slotOwnCnRW 12 0 st1 with
    | .error e => assertBool s!"a CSpace-root capability without .grant is admitted (got {repr e})" false
    | .ok ((), stW) =>
      assertBool "a CSpace-root capability without .grant is admitted; the copy holds read and write only"
        (slotRights stW TCB.cspaceRootSlot == some [.read, .write])
    match setSpaceAs slotWorkerTcb slotOwnCnRO slotVspRetype 0 st1 with
    | .error e => assertBool s!"a read-only CSpace root and a VSpace root without .write are admitted (got {repr e})" false
    | .ok ((), stR) => do
      assertBool "the read-only CSpace root's copy holds read only"
        (slotRights stR TCB.cspaceRootSlot == some [.read])
      assertBool "the VSpace root's copy holds read only (its source's .retype is outside the root's rights)"
        (slotRights stR TCB.vspaceRootSlot == some [.read])
      assertBool "and the worker names that CSpace root and VSpace root"
        (rootsOf stR spaceWorker == some (carveCn, carveVsp))
    assertBool "a CNode capability named as the VSpace root is refused (illegalState, seL4's IllegalOperation)"
      (isErr .illegalState
        (setSpaceAs slotWorkerTcb slotOwnCnGrant slotOwnCnRW 0 st1))
    assertBool "an untyped capability named as the VSpace root is refused (illegalState, seL4's IllegalOperation)"
      (isErr .illegalState
        (setSpaceAs slotWorkerTcb slotOwnCnGrant slotUtRetype 0 st1))
    assertBool "one message register is refused"
      (isErr .truncatedMessage (dispatchSyscallAsCurrent ({ setSpaceDecoded slotWorkerTcb with
          msgInfo := { length := 1, extraCaps := 3, label := 0 },
          msgRegs := #[SeLe4n.RegValue.ofNat 0] } : SyscallDecodeResult) carveOwner Concurrency.bootCoreId
          (SeLe4n.Testing.withSenderCapAddrs st1 carveOwner
            #[SeLe4n.CPtr.ofNat slotNoFaultHandler, SeLe4n.CPtr.ofNat slotOwnCnGrant, SeLe4n.CPtr.ofNat 12])))
    assertBool "two extra capabilities are refused (truncatedMessage)"
      (isErr .truncatedMessage (dispatchSyscallAsCurrent ({ setSpaceDecoded slotWorkerTcb with
          msgInfo := { length := 2, extraCaps := 2, label := 0 } } : SyscallDecodeResult) carveOwner Concurrency.bootCoreId
          (SeLe4n.Testing.withSenderCapAddrs st1 carveOwner
            #[SeLe4n.CPtr.ofNat slotNoFaultHandler, SeLe4n.CPtr.ofNat slotOwnCnGrant])))
    -- The decisive case: the running owner's stored flag is the default
    -- `.Inactive`, so the retired flag-only reading would admit it.
    assertBool "CONTROL: the running owner's stored flag reads .Inactive (the retired reading admits it)"
      (flagOnlySuspended st1 carveOwner)
    assertBool "a thread the scheduler runs is refused (illegalState), whatever its flag says"
      (isErr .illegalState (setSpaceAs slotOwnerTcb slotOwnCnGrant 12 0 st1))
    -- seL4's `cspace_root_data` (MR2): a nonzero word sets the new root's guard
    -- through `updateCapData`; a guard size that does not fit beside the
    -- CNode's radix is refused `.illegalState` before anything is written.
    let radix := ((st1.getCNode? carveCn).map (·.radixWidth)).getD 0
    let fitSize := 64 - radix
    let fitData := (5 <<< 6) ||| fitSize
    assertBool "CONTROL: the CSpace root's CNode has a radix of at least 2"
      (2 ≤ radix)
    assertBool "a root data guard size that overflows the word beside the radix is refused (illegalState)"
      (isErr .illegalState (setSpaceAs slotWorkerTcb slotOwnCnGrant 12 ((5 <<< 6) ||| 63) st1))
    match setSpaceAs slotWorkerTcb slotOwnCnGrant 12 fitData st1 with
    | .error e => assertBool s!"a fitting root data word is admitted (got {repr e})" false
    | .ok ((), stG) =>
      assertBool "the new CSpace root carries the data word's guard and guard size"
        (((stG.getTcb? spaceWorker).bind (·.spaceSlotCap TCB.cspaceRootSlot)).map
          (fun c => (c.cnodeGuard.toNat, c.cnodeGuardSize.toNat)) == some (5, fitSize))
    match setSpaceAs slotWorkerTcb slotOwnCnGrant 12 0 st1 with
    | .error e => assertBool s!"setting the suspended worker's space succeeds (got {repr e})" false
    | .ok ((), st2) => do
      assertBool "the worker now names the carved root and the CSpace root"
        (rootsOf st2 spaceWorker == some (carveCn, root))
      assertBool "and nothing else about it moved"
        ((st2.getTcb? spaceWorker).map (fun t => (t.priority, t.ipcState, t.threadState))
          == (st1.getTcb? spaceWorker).map (fun t => (t.priority, t.ipcState, t.threadState)))
      assertBool "the owner is untouched"
        (rootsOf st2 carveOwner == rootsOf st1 carveOwner)
      -- The worker's slots hold copies derived from the caller's capabilities
      -- (seL4's `cteInsert` in `invokeTCB_ThreadControl`): revoking the
      -- source capability deletes the copy, as it deletes any descendant.
      match dispatchSyscallAsCurrent (decodeRevoke 12) carveOwner Concurrency.bootCoreId st2 with
      | .error e => assertBool s!"revoking the VSpace root's source capability succeeds (got {repr e})" false
      | .ok ((), stSrc) => do
        assertBool "revoking the VSpace root's source capability empties the worker's VSpace slot"
          (spaceSlotEmpty stSrc spaceWorker TCB.vspaceRootSlot)
        assertBool "and leaves its CSpace slot, copied from a capability the revoke does not reach"
          ((stSrc.getTcb? spaceWorker).map (·.cspaceRoot) == some carveCn)
        assertBool "and leaves the source capability itself"
          (stSrc.lookupSlotCap { cnode := carveCn, slot := SeLe4n.Slot.ofNat 12 }).isSome
      match dispatchSyscallAsCurrent (decodeRevoke slotUtRetype) carveOwner Concurrency.bootCoreId st2 with
      | .error e => assertBool s!"revoking the untyped capability succeeds (got {repr e})" false
      | .ok ((), stRev) => do
        -- The copy in the worker's VSpace slot derives from the carved root's
        -- capability, which derives from the untyped: the revoke reaches it.
        assertBool "revoking the untyped capability empties the worker's VSpace slot too"
          (spaceSlotEmpty stRev spaceWorker TCB.vspaceRootSlot)
        assertBool "CONTROL: with no thread in it, the carved root is retired and the next carve resets"
          ((stRev.objects[root]?).isNone && carveResets stRev slotUtRetype)
        match setSpaceAs slotWorkerTcb slotOwnCnGrant slotOwnVsp 0 stRev with
        | .error e => assertBool s!"moving the worker back to the boot root succeeds (got {repr e})" false
        | .ok ((), stBack) =>
          assertBool "the worker names the boot root again"
            (rootsOf stBack spaceWorker == some (carveCn, carveVsp))

-- ============================================================================
-- §5k  WS-BP BP7.1 (`v0.36.12`) — intermediate page tables
-- ============================================================================

/-- The page-table tag. -/
private def pageTableTag : Nat := 9

/-- §5d's scenario with a sixteen-page untyped — room for a root, four tables,
a frame and a child untyped — and a 32-slot CSpace root to hold their
capabilities (slots 16..20 would be refused by a 16-slot root's radix). -/
private def tableScenario : SystemState :=
  let st := carveScenario
  let st1 := match st.getUntyped? carveUt with
    | some ut =>
      match storeObject carveUt (.untyped { ut with regionSize := 0x10000 }) st with
      | .ok ((), s) => s
      | .error _ => st
    | none => st
  match st1.getCNode? carveCn with
  | some cn =>
    -- WS-ZA ZA5.3: a wider radix needs a wider slot array, so the root is
    -- rebuilt at radix 5 holding the same capabilities, and (WS-SX SX2) the
    -- owner's root capability narrows its guard to 59 bits so that guard and
    -- radix still cover the 64-bit address in one level.
    match storeObject carveCn
        (.cnode (CNode.ofList 5 cn.occupiedSlots)) st1 with
    | .ok ((), s) =>
      match s.getTcb? carveOwner with
      | some t =>
        match storeObject carveOwner.toObjId
            (.tcb (TCB.withGuardedCSpaceRoot t carveCn 59)) s with
        | .ok ((), s') => s'
        | .error _ => s
      | none => s
    | .error _ => st1
  | none => st1

/-- `.pageTableMap` on the table capability at `tableSlot`: MR0 the virtual
address, MR1 the attributes word; the address space is extra capability 0
(WS-SX SX6.3), staged by `ownerStaged`. -/
private def decodeTableMap (tableSlot vaddr : Nat) : SyscallDecodeResult :=
  { capAddr   := SeLe4n.CPtr.ofNat tableSlot
  , msgInfo   := { length := 2, extraCaps := 1, label := 0 }
  , syscallId := .pageTableMap
  , msgRegs   := #[SeLe4n.RegValue.ofNat (SeLe4n.VAddr.userWindowBase + vaddr), SeLe4n.RegValue.ofNat 0] }

/-- WS-BP BP7.2: `.vspaceMap` of the frame at `frameSlot` naming the raw
virtual address `rawVaddr` — no user-window offset, so a scenario can name an
address below the window, or an unaligned one; the address space is staged by
`ownerStaged`. -/
private def decodeRawMap (rawVaddr frameSlot perms : Nat) : SyscallDecodeResult :=
  { capAddr   := SeLe4n.CPtr.ofNat frameSlot
  , msgInfo   := { length := 3, extraCaps := 1, label := 0 }
  , syscallId := .vspaceMap
  , msgRegs   := pageMapRegs rawVaddr perms }

/-- WS-BP BP7.2: `.pageTableMap` naming the raw virtual address `rawVaddr`. -/
private def decodeRawTableMap (tableSlot rawVaddr : Nat) : SyscallDecodeResult :=
  { capAddr   := SeLe4n.CPtr.ofNat tableSlot
  , msgInfo   := { length := 2, extraCaps := 1, label := 0 }
  , syscallId := .pageTableMap
  , msgRegs   := #[SeLe4n.RegValue.ofNat rawVaddr, SeLe4n.RegValue.ofNat 0] }

/-- `.pageTableMap` of the table at `tableSlot` into the address space at
`rootSlot`, at `vaddr` past the user window's base. -/
private def tableMap (tableSlot rootSlot vaddr : Nat) (st : SystemState) :
    Except KernelError (Unit × SystemState) :=
  ownerStaged (decodeTableMap tableSlot vaddr) rootSlot st

/-- `tableMap`, keeping the state. -/
private def tableMapSt (tableSlot rootSlot vaddr : Nat) (st : SystemState) :
    Except KernelError SystemState :=
  (tableMap tableSlot rootSlot vaddr st).map (·.2)

/-- `.pageTableUnmap` on the table capability at `tableSlot`. -/
private def decodeTableUnmap (tableSlot : Nat) : SyscallDecodeResult :=
  { capAddr   := SeLe4n.CPtr.ofNat tableSlot
  , msgInfo   := { length := 0, extraCaps := 0, label := 0 }
  , syscallId := .pageTableUnmap
  , msgRegs   := #[] }

/-- Where the table at `oid` records itself installed. -/
private def installOf (st : SystemState) (oid : Nat) : Option PageTableInstall :=
  (st.getPageTable? (SeLe4n.ObjId.ofNat oid)).bind (·.installedIn)

/-- The (level, table) slots a root holds. -/
private def slotsOf (st : SystemState) (oid : Nat) : Option (List (Nat × Nat)) :=
  (rootAt st oid).map (fun r => r.tables.map (fun s => (s.level, s.table.toNat)))

private def runPageTableChecks : IO Unit := do
  IO.println "-- §5k intermediate page tables: `.pageTableMap` / `.pageTableUnmap` (WS-BP BP7.1)"
  let st := tableScenario
  let isErr (e : KernelError) (r : Except KernelError (Unit × SystemState)) : Bool :=
    match r with | .error e' => e' == e | .ok _ => false
  let one := SeLe4n.ASID.ofNat 1
  let va : Nat := 0x70000
  assertBool "a page table with a non-zero size is refused (invalidArgument) — a table is one page"
    (isErr (.invalidArgument 0) (dispatchSyscallAsCurrent
      (decodeCarve slotUtRetype (pageTableTag + 256) 983 15) carveOwner Concurrency.bootCoreId st))
  assertBool "a device untyped cannot back a page table (untypedDeviceRestriction)"
    (isErr .untypedDeviceRestriction (dispatchSyscallAsCurrent
      (decodeCarve slotDevUt pageTableTag 983 15) carveOwner Concurrency.bootCoreId st))
  match runAll st
      [decodeCarve slotUtRetype vspaceRootTag 980 12, .assign 980,
       decodeCarve slotUtRetype frameTag 982 14,
       decodeCarve slotUtRetype pageTableTag 983 15,
       decodeCarve slotUtRetype pageTableTag 984 16,
       decodeCarve slotUtRetype pageTableTag 985 17,
       decodeCarve slotUtRetype pageTableTag 986 18] with
  | .error e => assertBool s!"carving a root, a frame and four tables succeeds (got {repr e})" false
  | .ok st1 => do
    assertBool "a carved table is installed nowhere, and its page is zeroed"
      (installOf st1 983 == none &&
       ((st1.getPageTable? (SeLe4n.ObjId.ofNat 983)).map (·.base)).any
         (fun b => SeLe4n.readMem st1.machine b == 0))
    assertBool "the table capability is read/write"
      (SystemState.lookupSlotCap st1 { cnode := carveCn, slot := SeLe4n.Slot.ofNat 15 }
        == some (pageTableCapability (SeLe4n.ObjId.ofNat 983)))
    assertBool "a frame is refused where the walk has no tables (translationFault)"
      (isErr .translationFault (mapVia 12 va 14 permsRWUC st1))
    -- A root with no table page — the kernel's own boot root is the one such
    -- root a booted kernel holds — has nowhere for a table to hang from.
    assertBool "a table is refused in a root that owns no page (invalidArgument)"
      (match storeObject carveVsp (.vspaceRoot { asid := SeLe4n.ASID.ofNat 3, mappings := {} }) st1 with
       | .ok ((), s) => isErr (.invalidArgument 0) (tableMap 15 slotOwnVsp va s)
       | .error _ => false)
    -- The root's ASID bound to it in its pool, as an assign binds it (the
    -- store binds none), so the map reaches the walk.
    assertBool "...and a frame is refused there too (translationFault): no table, no walk"
      (match storeObject carveVsp (.vspaceRoot { asid := SeLe4n.ASID.ofNat 3, mappings := {} })
          (Architecture.withAsidBound st1 (SeLe4n.ASID.ofNat 3) carveVsp) with
       | .ok ((), s) => isErr .translationFault (mapVia slotOwnVsp va 14 permsRWUC s)
       | .error _ => false)
    -- seL4's `decodeARMPageTableInvocation`: past the user top is
    -- `InvalidArgument 0`, before the model's user-window check.
    assertBool "an address past the 48-bit space is refused (invalidArgument 0)"
      (isErr (.invalidArgument 0) (tableMap 15 12 (2 ^ 48) st1))
    assertBool "a root capability without .write is refused"
      ((tableMap 15 slotOwnCnRO va st1).toOption.isNone)
    match (tableMapSt 15 12 va st1).bind (tableMapSt 16 12 va) with
    | .error e => assertBool s!"installing two tables succeeds (got {repr e})" false
    | .ok st2 => do
      assertBool "they land at levels 1 and 2, shallowest first, and each records its slot"
        (slotsOf st2 980 == some [(1, 983), (2, 984)] &&
         (installOf st2 983).map (fun i => (i.root.toNat, i.level)) == some (980, 1) &&
         (installOf st2 984).map (fun i => (i.root.toNat, i.level)) == some (980, 2))
      assertBool "a table already installed is refused a second install (invalidCapability)"
        (isErr (.invalidCapability 0) (tableMap 15 12 va st2))
      assertBool "two levels are not a walk: the frame is still refused (translationFault)"
        (isErr .translationFault (mapVia 12 va 14 permsRWUC st2))
      match (tableMapSt 17 12 va st2).bind (fun s => (mapVia 12 va 14 permsRWUC s).map (·.2)) with
      | .error e => assertBool s!"the third table completes the walk and the frame maps (got {repr e})" false
      | .ok st3 => do
        assertBool "the third table is at level 3, and the frame maps"
          (slotsOf st3 980 == some [(1, 983), (2, 984), (3, 985)] &&
           mappedPaddr st3 one (SeLe4n.Testing.fixtureUserVAddr va) == some (carveUtBase + SeLe4n.pageBytes))
        assertBool "a complete walk has no room for a fourth table (targetSlotOccupied, seL4 DeleteFirst)"
          (isErr .targetSlotOccupied (tableMap 18 12 va st3))
        -- WS-BP BP7.2: the user window.  Level-0 entry 0 of every user root
        -- is the kernel's own window, so neither a table nor a frame may go
        -- below `VAddr.userWindowBase`; and a mapping's virtual address is
        -- page-aligned, as its physical address is.
        assertBool "the user window starts at 2^39 and ends at the canonical bound"
          (!(SeLe4n.VAddr.ofNat (SeLe4n.VAddr.userWindowBase - 1)).inUserWindow &&
           (SeLe4n.VAddr.ofNat SeLe4n.VAddr.userWindowBase).inUserWindow &&
           (SeLe4n.VAddr.ofNat (2 ^ 48 - SeLe4n.pageBytes)).inUserWindow &&
           !(SeLe4n.VAddr.ofNat (2 ^ 48)).inUserWindow)
        assertBool "a table below the user window is refused (addressOutOfBounds)"
          (isErr .addressOutOfBounds (ownerStaged (decodeRawTableMap 18 va) 12 st3))
        assertBool "a frame below the user window is refused (addressOutOfBounds)"
          (isErr .addressOutOfBounds
            (ownerStaged (decodeRawMap va 14 permsRWUC) 12 st2))
        -- A copy carries no mapping record, so it may map the frame again;
        -- only the address is wrong.
        assertBool "an unaligned virtual address inside a complete walk is refused (alignmentError)"
          (match runAll st3 [decodeCopyAt 5 14 22] with
           | .ok sCopy =>
               isErr .alignmentError
                 (ownerStaged
                   (decodeRawMap (SeLe4n.VAddr.userWindowBase + va + SeLe4n.pageBytes + 8) 22
                     permsRWUC) 12 sCopy) &&
               -- CONTROL: the same copy at the aligned page beside it maps.
               (ownerStaged
                   (decodeRawMap (SeLe4n.VAddr.userWindowBase + va + SeLe4n.pageBytes) 22
                     permsRWUC) 12 sCopy).isOk
           | .error _ => false)
        -- WS-SX SX42.1 (D71): seL4's `performPageTableInvocationUnmap`.  A
        -- table a mapping passes through is unmapped with it, and a table
        -- with deeper tables beneath is unmapped with its whole subtree.
        assertBool "a table a mapping passes through is unmapped, and the mapping goes with it"
          (match dispatchSyscallAsCurrent (decodeTableUnmap 17) carveOwner Concurrency.bootCoreId st3 with
           | .ok ((), s) =>
               slotsOf s 980 == some [(1, 983), (2, 984)] &&
               mappedPaddr s one (SeLe4n.Testing.fixtureUserVAddr va) == none
           | .error _ => false)
        assertBool "a table with deeper tables beneath is unmapped with its subtree"
          (match dispatchSyscallAsCurrent (decodeTableUnmap 15) carveOwner Concurrency.bootCoreId st3 with
           | .ok ((), s) =>
               slotsOf s 980 == some [] &&
               mappedPaddr s one (SeLe4n.Testing.fixtureUserVAddr va) == none
           | .error _ => false)
        assertBool "while the capabilities live the next carve does not reset"
          (!carveResets st3 slotUtRetype)
        -- Finalisation (`finaliseDestroyedCapabilities`): destroying a page
        -- table's LAST capability takes it out of its address space, with every
        -- mapping and every table beneath it; destroying one of several leaves
        -- it installed.
        let at15 : CSpaceAddr := { cnode := carveCn, slot := SeLe4n.Slot.ofNat 15 }
        match runAll st3 [decodeCopyAt 5 15 21, decodeDelete 21] with
        | .error e => assertBool s!"copying the level-1 table capability, then deleting the copy, succeeds (got {repr e})" false
        | .ok sCopy =>
          assertBool "a table another capability still names stays installed, with everything beneath it"
            (slotsOf sCopy 980 == slotsOf st3 980 &&
             mappedPaddr sCopy one (SeLe4n.Testing.fixtureUserVAddr va) == some (carveUtBase + SeLe4n.pageBytes))
        -- Finality is read off the slot's derivation links (`capIsFinal`, seL4's
        -- `isFinalCapability`): the copy is the original's first child, so
        -- neither is final while both live, and the one left is final again.
        match runAll st3 [decodeCopyAt 5 15 21] with
        | .error e => assertBool s!"copying the level-1 table capability succeeds (got {repr e})" false
        | .ok sTwo => do
          assertBool "while a copy lives, neither the original nor the copy is final"
            (st3.capIsFinal carveCn (SeLe4n.Slot.ofNat 15) &&
             !sTwo.capIsFinal carveCn (SeLe4n.Slot.ofNat 15) &&
             !sTwo.capIsFinal carveCn (SeLe4n.Slot.ofNat 21))
          match dispatchSyscallAsCurrent (decodeDelete 15) carveOwner Concurrency.bootCoreId sTwo with
          | .error e => assertBool s!"deleting the original while its copy lives succeeds (got {repr e})" false
          | .ok ((), sOrig) =>
            assertBool "deleting the original while its copy lives leaves the table installed, and the copy final"
              (slotsOf sOrig 980 == slotsOf st3 980 &&
               mappedPaddr sOrig one (SeLe4n.Testing.fixtureUserVAddr va) ==
                 some (carveUtBase + SeLe4n.pageBytes) &&
               sOrig.capIsFinal carveCn (SeLe4n.Slot.ofNat 21))
        match dispatchSyscallAsCurrent (decodeDelete 15) carveOwner Concurrency.bootCoreId st3 with
        | .error e => assertBool s!"deleting the level-1 table's only capability succeeds (got {repr e})" false
        | .ok ((), sDel) => do
          assertBool "deleting a table's last capability takes it, and the two tables beneath it, out of the root"
            (slotsOf sDel 980 == some [] &&
             [983, 984, 985].all (fun n => !Architecture.pageTableInstallLive sDel (SeLe4n.ObjId.ofNat n)))
          assertBool "...and the mapping whose walk passed through it"
            (mappedPaddr sDel one (SeLe4n.Testing.fixtureUserVAddr va) == none)
          assertBool "RETIRED: the bare delete — no finalisation — left all three tables and the mapping in place"
            (match cspaceDeleteSlot at15 st3 with
             | .ok ((), r) => slotsOf r 980 == slotsOf st3 980 &&
                 mappedPaddr r one (SeLe4n.Testing.fixtureUserVAddr va) == some (carveUtBase + SeLe4n.pageBytes)
             | .error _ => false)
          assertBool "a table left with a stale record installs again, at the shallowest missing level"
            (match tableMap 16 12 va sDel with
             | .ok ((), r) => slotsOf r 980 == some [(1, 984)] &&
                 (installOf r 984).map (·.level) == some 1
             | .error _ => false)
          assertBool "a CNode holding an installed table's capability is one the destroy cleanup refuses"
            (match st3.objects[carveCn]? with
             | some (.cnode cn) => Architecture.cnodeHoldsInstalledPageTableCap st3 cn
             | _ => false)
        match runAll st3 [decodeOwnUnmap 14, decodeTableUnmap 17] with
        | .error e => assertBool s!"unmapping the frame, then the level-3 table, succeeds (got {repr e})" false
        | .ok st4 => do
          assertBool "the level-3 slot is gone and the table is installed nowhere"
            (slotsOf st4 980 == some [(1, 983), (2, 984)] && installOf st4 985 == none)
          assertBool "unmapping a table installed nowhere succeeds and changes nothing"
            (match dispatchSyscallAsCurrent (decodeTableUnmap 17) carveOwner Concurrency.bootCoreId st4 with
             | .ok ((), s) => slotsOf s 980 == slotsOf st4 980 && installOf s 985 == none
             | .error _ => false)
          -- A table carved from a CHILD untyped and installed in the parent's
          -- root: revoking the child's capability destroys the table's last
          -- capability, so the table leaves the root and the child resets alone.
          match (runAll st4
              [decodeCarve slotUtRetype (untypedTagOfSize 12) 990 19,
               decodeCarve 19 pageTableTag 991 20]).bind
              (tableMapSt 20 12 (2 ^ 39)) with
          | .error e => assertBool s!"carving a child untyped and a table from it, and installing it, succeeds (got {repr e})" false
          | .ok stA => do
            assertBool "before the revocation the child's table is installed in the parent's root"
              ((slotsOf stA 980).any (·.contains (1, 991)))
            match dispatchSyscallAsCurrent (decodeRevoke 19) carveOwner Concurrency.bootCoreId stA with
            | .error e => assertBool s!"revoking the child's capability succeeds (got {repr e})" false
            | .ok ((), st5Live) => do
              -- WS-ZA ZA5.4 part 21: the table goes with its last capability.
              assertBool "the revocation retires the child's table and its record"
                ((st5Live.objects[SeLe4n.ObjId.ofNat 991]?).isNone &&
                 (st5Live.getUntyped? (SeLe4n.ObjId.ofNat 990)).map (·.children.length) == some 0)
              assertBool "the revocation took the child's table out of the parent's root"
                (slotsOf st5Live 980 == slotsOf st4 980)
              assertBool "the next carve through the child resets it"
                (carveResets st5Live 19)
              let st5r := st5Live
              do
                -- An address space carved from the child holding a table carved
                -- from the parent, whose capability survives the child's
                -- revocation: the root goes with its last capability, the table
                -- outlives it, and the child resets.
                match (runAll st5r
                    [decodeCarve 19 vspaceRootTag 993 21, .assign 993,
                     decodeCarve slotUtRetype pageTableTag 994 22]).bind
                    (tableMapSt 22 21 va) with
                | .error e => assertBool s!"carving a root from the child and installing a parent table in it succeeds (got {repr e})" false
                | .ok st6pre => do
                  assertBool "while its root's capability lives the next carve through the child does not reset"
                    (!carveResets st6pre 19)
                  match dispatchSyscallAsCurrent (decodeRevoke 19) carveOwner Concurrency.bootCoreId st6pre with
                  | .error e => assertBool s!"revoking the child succeeds (got {repr e})" false
                  | .ok ((), st6) => do
                    -- v0.36.132: the revocation destroys the root's final
                    -- capability, so it retires the root and its record.
                    assertBool "the child's revocation retires its root and the child's record of it"
                      ((st6.objects[SeLe4n.ObjId.ofNat 993]?).isNone &&
                       (match st6.getUntyped? (SeLe4n.ObjId.ofNat 990) with
                        | some u => !(u.children.any (fun c => c.objId == SeLe4n.ObjId.ofNat 993))
                        | none => false))
                    assertBool "the parent's table survives the root it was installed in"
                      ((st6.objects[SeLe4n.ObjId.ofNat 994]?).isSome)
                    assertBool "so the child, with nothing carved from it surviving, resets on the next carve"
                      (carveResets st6 19)
                    match runAll st6 [decodeRevoke slotUtRetype] with
                    | .error e => assertBool s!"CONTROL: the parent's revocation succeeds (got {repr e})" false
                    | .ok st7 =>
                      assertBool "CONTROL: the roots, every table, the frame and the child are retired"
                        ([980, 982, 983, 984, 985, 986, 990, 993, 994].all
                          (fun n => (st7.objects[SeLe4n.ObjId.ofNat n]?).isNone))

-- ============================================================================
-- §5l  WS-BP BP7.2 (`v0.36.15`) — the physical writes a transition records
-- ============================================================================

/-- The writes a step appended to the ledger. -/
private def recordedBy (before after : SystemState) : List Architecture.PhysicalWrite :=
  (SeLe4n.Testing.pendingWrites after).drop (SeLe4n.Testing.pendingWrites before).length

private def store (entry : Nat) (value : UInt64) : Architecture.PhysicalWrite :=
  .storeDescriptor (SeLe4n.PAddr.ofNat entry) value

/-- A table-descriptor store (tag 4): an entry of a level 0–2 table page. -/
private def tstore (entry : Nat) (value : UInt64) : Architecture.PhysicalWrite :=
  .storeTableDescriptor (SeLe4n.PAddr.ofNat entry) value

private def zero (page : Nat) : Architecture.PhysicalWrite :=
  .zeroPage (SeLe4n.PAddr.ofNat page)

/-- A table descriptor, spelled from the architecture rather than from the model's
encoder: the page's address and `0b11` (ARM ARM D8.3.1). -/
private def tableDesc (page : Nat) : UInt64 := page.toUInt64 ||| (0b11 : UInt64)

-- ============================================================================
-- §5q  WS-SX SX53.2 part 3 — `seL4_ARM_ASIDPool_Assign`
-- ============================================================================

private def assignCn     : SeLe4n.ObjId    := ⟨1500⟩
private def assignRoot   : SeLe4n.ObjId    := ⟨1501⟩
private def assignNamed  : SeLe4n.ObjId    := ⟨1502⟩
private def assignCaller : SeLe4n.ThreadId := ⟨1503⟩

/-- The pool slot the fixture's table holds taken; slot 2 is not. -/
private def assignPoolSlot : Nat := 1

/-- An id the fixture leaves empty, where the stray-pool check stores a pool
object the table does not name. -/
private def assignStrayPool : SeLe4n.ObjId := ⟨1504⟩

/-- The caller's CSpace: slot 0 the taken pool's capability, slot 1 an unnamed
root's, slot 2 a named root's, slot 3 a capability naming the pool object slot
2 would hold (none is stored), slot 4 a read-only capability to the unnamed
root, slot 6 a capability naming `assignStrayPool`.  WS-SX SX53.2 part 9: a
pool capability names its pool object, as seL4's names the pool. -/
private def assignScenario : SystemState :=
  let capTo (t : CapTarget) (rs : List AccessRight) : Capability :=
    { target := t, rights := AccessRightSet.ofList rs }
  let unnamed : VSpaceRoot :=
    { asid := SeLe4n.ASID.invalid, mappings := SeLe4n.Kernel.RobinHood.RHTable.empty 16 }
  let base :=
    (BootstrapBuilder.empty
      |>.withObject assignRoot (.vspaceRoot unnamed)
      |>.withObject assignNamed (.vspaceRoot (fixtureMappableRoot (SeLe4n.ASID.ofNat 7)))
      |>.withObject assignCn (.cnode
          (CNode.ofList 4
            [(SeLe4n.Slot.ofNat 0,
                capTo (.asidPool (SeLe4n.Testing.BootstrapBuilder.builderAsidPoolId assignPoolSlot))
                  [.read, .write]),
             (SeLe4n.Slot.ofNat 1, capTo (.object assignRoot) [.read, .write]),
             (SeLe4n.Slot.ofNat 2, capTo (.object assignNamed) [.read, .write]),
             (SeLe4n.Slot.ofNat 3,
                capTo (.asidPool (SeLe4n.Testing.BootstrapBuilder.builderAsidPoolId 2))
                  [.read, .write]),
             (SeLe4n.Slot.ofNat 4, capTo (.object assignRoot) [.read]),
             (SeLe4n.Slot.ofNat 6, capTo (.asidPool assignStrayPool) [.read, .write])]))
      |>.withObject assignCaller.toObjId (.tcb
          { tid := assignCaller, priority := ⟨40⟩, domain := ⟨0⟩,
            spaceCells := SeLe4n.Model.TCB.spaceCellsOf assignCn assignNamed,
            ipcBuffer := SeLe4n.VAddr.ofNat 4096 })
      |>.withRunnable [assignCaller]
      |>.build)
  SeLe4n.Testing.BootstrapBuilder.withAsidPoolSlots base [assignPoolSlot]

/-- `.asidPoolAssign` on the pool capability at `poolSlot`, the root named as
extra capability 0 (`extraCaps` of them staged). -/
private def decodeAssign (poolSlot : Nat) (extraCaps : Nat := 1) : SyscallDecodeResult :=
  { capAddr   := SeLe4n.CPtr.ofNat poolSlot
  , msgInfo   := { length := 0, extraCaps := extraCaps, label := 0 }
  , syscallId := .asidPoolAssign
  , msgRegs   := #[] }

/-- The assign under `ctx`, the root the capability at `rootSlot`. -/
private def assignUnder (ctx : SeLe4n.Kernel.LabelingContext) (d : SyscallDecodeResult)
    (rootSlot : Nat) (st : SystemState) : Except KernelError (Unit × SystemState) :=
  dispatchSyscallCheckedAsCurrent ctx d assignCaller Concurrency.bootCoreId
    (SeLe4n.Testing.withSenderCapAddrs st assignCaller #[SeLe4n.CPtr.ofNat rootSlot])

private def assignAs (d : SyscallDecodeResult) (rootSlot : Nat) (st : SystemState) :
    Except KernelError (Unit × SystemState) :=
  assignUnder SeLe4n.Kernel.harnessLabelingContext d rootSlot st

private def runAsidPoolAssignChecks : IO Unit := do
  IO.println "-- §5q `seL4_ARM_ASIDPool_Assign` names an unnamed root from the pool (WS-SX SX53.2 part 3)"
  let st := assignScenario
  let isErr (e : KernelError) (r : Except KernelError (Unit × SystemState)) : Bool :=
    match r with | .error e' => e' == e | .ok _ => false
  let first := SeLe4n.ASID.ofNat (assignPoolSlot * asidPoolSize)
  match assignAs (decodeAssign 0) 1 st with
  | .error e => throw (IO.userError s!"  FAIL: the assign of an unnamed root was refused: {repr e}")
  | .ok ((), st') =>
    assertBool "the assign names the root with the pool's first free ASID"
      ((rootAt st' assignRoot.toNat).map (·.asid) == some first)
    assertBool "the ASID table binds that ASID to the root"
      ((resolveAsidRoot st' first).map (·.1) == some assignRoot)
    assertBool "NEGATIVE: the same root assigned again is refused (invalidCapability 1) — it has an ASID"
      (isErr (.invalidCapability 1) (assignAs (decodeAssign 0) 1 st'))
  assertBool "NEGATIVE: a root that already has an ASID is refused (invalidCapability 1)"
    (isErr (.invalidCapability 1) (assignAs (decodeAssign 0) 2 st))
  assertBool "NEGATIVE: a pool capability whose object is no pool is refused (failedLookup)"
    (isErr (.failedLookup false .invalidRoot) (assignAs (decodeAssign 3) 1 st))
  assertBool "NEGATIVE: an id that holds nothing is refused (failedLookup)"
    (isErr (.failedLookup false .invalidRoot) (assignAs (decodeAssign 6) 1 st))
  -- seL4's `pool != capASIDPool` check: a pool object made for a slot the
  -- table names another pool at.
  let stray : SystemState :=
    match storeObject assignStrayPool (.asidPool
        { slot := assignPoolSlot, entries := AsidPoolTable.freshPool asidPoolSize }) st with
    | .ok ((), s) => s
    | .error _ => st
  assertBool "NEGATIVE: a pool the table does not name at its base is refused (invalidCapability 0)"
    (isErr (.invalidCapability 0) (assignAs (decodeAssign 6) 1 stray))
  assertBool "NEGATIVE: a message naming no root capability is refused (truncatedMessage)"
    (isErr .truncatedMessage (assignAs (decodeAssign 0 0) 1 st))
  assertBool "NEGATIVE: a root capability without the write right is refused"
    (match assignAs (decodeAssign 0) 4 st with | .error _ => true | .ok _ => false)
  -- Every entry of the pool bound: seL4's `DeleteFirst`.
  let full : SystemState :=
    match st.asidPools.poolAt? assignPoolSlot with
    | some oid =>
      match storeObject oid (.asidPool
          { slot := assignPoolSlot,
            entries := Vector.replicate asidPoolSize (asidEntryWord assignNamed) }) st with
      | .ok ((), s) => s
      | .error _ => st
    | none => st
  assertBool "NEGATIVE: a pool whose every entry is bound is refused (targetSlotOccupied)"
    (isErr .targetSlotOccupied (assignAs (decodeAssign 0) 1 full))
  -- D89: the root's label must be the pool's, the label of the pool object
  -- the table names (part 8).
  let harness := SeLe4n.Kernel.harnessLabelingContext
  let poolObj := SeLe4n.Testing.BootstrapBuilder.builderAsidPoolId assignPoolSlot
  let split : SeLe4n.Kernel.LabelingContext :=
    { harness with objectLabelOf := fun o =>
        if poolObj = o then SecurityLabel.kernelTrusted else harness.objectLabelOf o }
  assertBool "CONTROL: the table names the capability's pool object at its slot"
    (st.asidPools.poolAt? assignPoolSlot == some poolObj)
  assertBool "CONTROL: under the harness labels the root's label is the pool's"
    (asidPoolAssignLabelAdmits SeLe4n.Kernel.harnessLabelingContext poolObj assignRoot)
  assertBool "NEGATIVE: a root labelled other than the pool is refused (flowDenied)"
    (isErr .flowDenied (assignUnder split (decodeAssign 0) 1 st))
  assertBool "NEGATIVE: seL4's own refusals answer first under the split labels"
    (isErr (.invalidCapability 1) (assignUnder split (decodeAssign 0) 2 st))

/-- **WS-SX SX53.2 part 4: an unassigned root is read as seL4 reads it.**  The
page map's root operand refused `invalidCapability 1` (`isValidNativeRoot`),
`TCB_SetSpace`'s VSpace source refused (seL4's `IllegalOperation`), and a
thread on it translating through the global VSpace (seL4's `setVMRoot`
fallback); each CONTROL is the same root once assigned. -/
private def runUnassignedRootChecks : IO Unit := do
  IO.println "-- §5r an unassigned VSpace root is refused as a map or space root (WS-SX SX53.2 part 4)"
  let st := assignScenario
  let words : SeLe4n.Kernel.Architecture.SyscallArgDecode.PageMapArgs := { vaddr := 0x1000, rights := 3, attr := 0 }
  let frameCap : Capability := { target := .object assignNamed, rights := AccessRightSet.ofList [.read, .write] }
  let mapRefused (s : SystemState) : Bool :=
    match resolvePageMapOperands assignCaller (SeLe4n.CPtr.ofNat 2) (SeLe4n.CPtr.ofNat 1)
        frameCap words s with
    | .error e => e == .invalidCapability 1
    | .ok _ => false
  let src : CSpaceAddr := ⟨assignCn, SeLe4n.Slot.ofNat 1⟩
  let onRoot (s : SystemState) : SystemState :=
    match s.getTcb? assignCaller with
    | some t => s.updateTcb assignCaller fun _ =>
        { t with spaceCells := SeLe4n.Model.TCB.spaceCellsOf assignCn assignRoot }
    | none => s
  assertBool "NEGATIVE: a page map naming an unassigned root is refused (invalidCapability 1)"
    (mapRefused st)
  assertBool "NEGATIVE: TCB_SetSpace refuses an unassigned root as the VSpace source"
    (!vspaceRootSourceAdmitted st src)
  assertBool "a thread on an unassigned root translates through the global VSpace"
    (threadTranslationOperands (onRoot st) assignCaller == globalVSpaceOperands)
  match assignAs (decodeAssign 0) 1 st with
  | .error e => throw (IO.userError s!"  FAIL: the assign of an unnamed root was refused: {repr e}")
  | .ok ((), st') =>
    assertBool "CONTROL: the assigned root is no longer refused invalidCapability 1 as a map root"
      (!mapRefused st')
    assertBool "CONTROL: TCB_SetSpace admits the assigned root as the VSpace source"
      (vspaceRootSourceAdmitted st' src)

-- ============================================================================
-- §5s  WS-SX SX53.2 part 6 — `seL4_ARM_ASIDControl_MakePool`
-- ============================================================================

private def makeCn     : SeLe4n.ObjId    := ⟨1510⟩
private def makeUt     : SeLe4n.ObjId    := ⟨1511⟩
private def makeBigUt  : SeLe4n.ObjId    := ⟨1512⟩
private def makeVs     : SeLe4n.ObjId    := ⟨1513⟩
private def makeCaller : SeLe4n.ThreadId := ⟨1514⟩

/-- The caller's CSpace: slot 0 the ASID-control capability, slot 1 a 4 KiB
untyped's, slot 2 the CNode's own (the destination root), slot 3 an 8 KiB
untyped's; slot 5 is empty.  Pool-table slots 0 and 1 are taken, so a
make-pool takes slot 2, the table's first free slot. -/
private def makeScenario : SystemState :=
  let capTo (t : CapTarget) (rs : List AccessRight) : Capability :=
    { target := t, rights := AccessRightSet.ofList rs }
  let base :=
    (BootstrapBuilder.empty
      |>.withObject makeUt (.untyped
          { regionBase := SeLe4n.PAddr.ofNat 0x200000, regionSize := asidPoolBytes })
      |>.withObject makeBigUt (.untyped
          { regionBase := SeLe4n.PAddr.ofNat 0x210000, regionSize := 2 * asidPoolBytes })
      |>.withObject makeVs (.vspaceRoot (fixtureMappableRoot (SeLe4n.ASID.ofNat 7)))
      |>.withObject makeCn (.cnode
          (CNode.ofList 4
            [(SeLe4n.Slot.ofNat 0, Capability.asidControl),
             (SeLe4n.Slot.ofNat 1, capTo (.object makeUt) [.read, .write]),
             (SeLe4n.Slot.ofNat 2, capTo (.object makeCn) [.read, .write]),
             (SeLe4n.Slot.ofNat 3, capTo (.object makeBigUt) [.read, .write])]))
      |>.withObject makeCaller.toObjId (.tcb
          { tid := makeCaller, priority := ⟨40⟩, domain := ⟨0⟩,
            spaceCells := SeLe4n.Model.TCB.spaceCellsOf makeCn makeVs,
            ipcBuffer := SeLe4n.VAddr.ofNat 4096 })
      |>.withRunnable [makeCaller]
      |>.build)
  let st := SeLe4n.Testing.withNextObjId base 0x8000
  SeLe4n.Testing.BootstrapBuilder.withAsidPoolSlots st [0, 1]

/-- `.asidControlMakePool` on the control capability, the destination slot
`dst` at depth 4 (the CNode's radix), `extraCaps` capabilities staged. -/
private def decodeMakePool (dst : Nat) (extraCaps : Nat := 2) : SyscallDecodeResult :=
  { capAddr   := SeLe4n.CPtr.ofNat 0
  , msgInfo   := { length := 2, extraCaps := extraCaps, label := 0 }
  , syscallId := .asidControlMakePool
  , msgRegs   := #[SeLe4n.RegValue.ofNat dst, SeLe4n.RegValue.ofNat 4] }

/-- The make-pool with the untyped at `utSlot` and the root at slot 2. -/
private def makePoolAs (d : SyscallDecodeResult) (utSlot : Nat) (st : SystemState) :
    Except KernelError (Unit × SystemState) :=
  dispatchSyscallCheckedAsCurrent SeLe4n.Kernel.harnessLabelingContext d makeCaller
    Concurrency.bootCoreId
    (SeLe4n.Testing.withSenderCapAddrs st makeCaller
      #[SeLe4n.CPtr.ofNat utSlot, SeLe4n.CPtr.ofNat 2])

private def runAsidControlMakePoolChecks : IO Unit := do
  IO.println "-- §5s `seL4_ARM_ASIDControl_MakePool` makes a pool in the table's first free slot (WS-SX SX53.2 part 6)"
  let st := makeScenario
  let isErr (e : KernelError) (r : Except KernelError (Unit × SystemState)) : Bool :=
    match r with | .error e' => e' == e | .ok _ => false
  let capAt (s : SystemState) (slot : Nat) :=
    SystemState.lookupSlotCap s { cnode := makeCn, slot := SeLe4n.Slot.ofNat slot }
  let taken (s : SystemState) (k : Nat) : Bool := (s.asidPools.poolAt? k).isSome
  assertBool "CONTROL: slots 0 and 1 are taken and slot 2 is free before the make-pool"
    (taken st 0 && taken st 1 && !taken st 2)
  match makePoolAs (decodeMakePool 5) 1 st with
  | .error e => throw (IO.userError s!"  FAIL: the make-pool was refused: {repr e}")
  | .ok ((), st') =>
    assertBool "the pool takes the table's first free slot"
      (taken st' 2 && !taken st' 3)
    assertBool "the slot names a pool object carved for it, at an id that held nothing"
      (match st'.asidPools.poolAt? 2 with
       | some oid => (st'.asidPoolAt? oid).any (·.slot == 2) && (st.objects[oid]?).isNone
       | none => false)
    assertBool "the destination holds the capability to the pool object (seL4's ASIDPoolCap)"
      (match st'.asidPools.poolAt? 2 with
       | some oid => capAt st' 5 == some (Capability.asidPoolOf oid)
       | none => false)
    assertBool "the untyped is used up (its free index its region's size)"
      ((capAt st' 1).map (·.freeIndex) == some asidPoolBytes)
    assertBool "NEGATIVE: the untyped, now with a derivation child, is refused (revocationRequired)"
      (isErr .revocationRequired (makePoolAs (decodeMakePool 6) 1 st'))
  assertBool "NEGATIVE: an 8 KiB untyped is refused (invalidCapability 1)"
    (isErr (.invalidCapability 1) (makePoolAs (decodeMakePool 5) 3 st))
  assertBool "NEGATIVE: a capability that names no untyped is refused (invalidCapability 1)"
    (isErr (.invalidCapability 1) (makePoolAs (decodeMakePool 5) 2 st))
  assertBool "NEGATIVE: an occupied destination is refused (targetSlotOccupied)"
    (isErr .targetSlotOccupied (makePoolAs (decodeMakePool 3) 1 st))
  assertBool "NEGATIVE: a message naming one capability is refused (truncatedMessage)"
    (isErr .truncatedMessage (makePoolAs (decodeMakePool 5 1) 1 st))
  -- The pick is seL4's global scan: with every slot but 100 taken, the pool
  -- takes slot 100, wherever the untyped's id lies.
  let allBut := SeLe4n.Testing.BootstrapBuilder.withAsidPoolSlots st
    ((List.range asidPoolCount).filter (· != 100))
  match makePoolAs (decodeMakePool 5) 1 allBut with
  | .error e => throw (IO.userError s!"  FAIL: the make-pool into slot 100 was refused: {repr e}")
  | .ok ((), st'') =>
    assertBool "the pool takes the one free slot, slot 100"
      (match st''.asidPools.poolAt? 100 with
       | some oid => capAt st'' 5 == some (Capability.asidPoolOf oid)
       | none => false)
  -- seL4's first check: a full table refuses before the untyped is read.
  let tableFull := SeLe4n.Testing.BootstrapBuilder.withAsidPoolSlots st
    (List.range asidPoolCount)
  assertBool "NEGATIVE: a full table is refused first (targetSlotOccupied, not invalidCapability)"
    (isErr .targetSlotOccupied (makePoolAs (decodeMakePool 5) 3 tableFull))

-- ============================================================================
-- §5t  WS-SX SX53.2 part 10 — a pool's delete (seL4's `deleteASIDPool`)
-- ============================================================================

private def poolDelR1 : SeLe4n.ObjId := ⟨1515⟩
private def poolDelR2 : SeLe4n.ObjId := ⟨1516⟩

/-- `makeScenario`'s caller, untyped and pool table, with two unassigned
roots: slot 3 a capability to the first, slot 4 to the second; slot 5 is the
pool's destination. -/
private def poolDeleteScenario : SystemState :=
  let capTo (t : CapTarget) (rs : List AccessRight) : Capability :=
    { target := t, rights := AccessRightSet.ofList rs }
  let unnamed : VSpaceRoot :=
    { asid := SeLe4n.ASID.invalid, mappings := SeLe4n.Kernel.RobinHood.RHTable.empty 16 }
  let base :=
    (BootstrapBuilder.empty
      |>.withObject makeUt (.untyped
          { regionBase := SeLe4n.PAddr.ofNat 0x200000, regionSize := asidPoolBytes })
      |>.withObject makeVs (.vspaceRoot (fixtureMappableRoot (SeLe4n.ASID.ofNat 7)))
      |>.withObject poolDelR1 (.vspaceRoot unnamed)
      |>.withObject poolDelR2 (.vspaceRoot unnamed)
      |>.withObject makeCn (.cnode
          (CNode.ofList 4
            [(SeLe4n.Slot.ofNat 0, Capability.asidControl),
             (SeLe4n.Slot.ofNat 1, capTo (.object makeUt) [.read, .write]),
             (SeLe4n.Slot.ofNat 2, capTo (.object makeCn) [.read, .write]),
             (SeLe4n.Slot.ofNat 3, capTo (.object poolDelR1) [.read, .write]),
             (SeLe4n.Slot.ofNat 4, capTo (.object poolDelR2) [.read, .write])]))
      |>.withObject makeCaller.toObjId (.tcb
          { tid := makeCaller, priority := ⟨40⟩, domain := ⟨0⟩,
            spaceCells := SeLe4n.Model.TCB.spaceCellsOf makeCn makeVs,
            ipcBuffer := SeLe4n.VAddr.ofNat 4096 })
      |>.withRunnable [makeCaller]
      |>.build)
  let st := SeLe4n.Testing.withNextObjId base 0x8000
  SeLe4n.Testing.BootstrapBuilder.withAsidPoolSlots st [0, 1]

/-- The caller's call `d`, the capability addresses `caps` staged. -/
private def poolDeleteCall (d : SyscallDecodeResult) (caps : Array Nat) (st : SystemState) :
    Except KernelError (Unit × SystemState) :=
  dispatchSyscallCheckedAsCurrent SeLe4n.Kernel.harnessLabelingContext d makeCaller
    Concurrency.bootCoreId
    (SeLe4n.Testing.withSenderCapAddrs st makeCaller (caps.map SeLe4n.CPtr.ofNat))

/-- `.cspaceDelete` of `slot`, invoked on the CNode's own capability (slot 2). -/
private def decodePoolDelete (slot : Nat) : SyscallDecodeResult :=
  { capAddr   := SeLe4n.CPtr.ofNat 2
  , msgInfo   := { length := 1, extraCaps := 0, label := 0 }
  , syscallId := .cspaceDelete
  , msgRegs   := #[SeLe4n.RegValue.ofNat slot] }

/-- The pool deleted, made again into its slot, the same ASID assigned to
another root, and the root the deleted pool bound deleted: seL4's
`deleteASIDPool` frees the slot and erases the pool, writing no root, so the
stale root keeps its ASID and its delete leaves the new binding in place. -/
private def runAsidPoolDeleteChecks : IO Unit := do
  IO.println "-- §5t a pool's delete frees its slot and leaves a later binding of its ASIDs (WS-SX SX53.2 part 10)"
  let ok (label : String) (r : Except KernelError (Unit × SystemState)) : IO SystemState :=
    match r with
    | .ok ((), s) => pure s
    | .error e => throw (IO.userError s!"  FAIL: {label}: {repr e}")
  let a := SeLe4n.ASID.ofNat (2 * asidPoolSize)
  let poolId (s : SystemState) : Option SeLe4n.ObjId := s.asidPools.poolAt? 2
  let st0 := poolDeleteScenario
  let st1 ← ok "the make-pool" (poolDeleteCall (decodeMakePool 5) #[1, 2] st0)
  let p1 := poolId st1
  assertBool "CONTROL: the pool takes slot 2" p1.isSome
  let st2 ← ok "the first assign" (poolDeleteCall (decodeAssign 5) #[3] st1)
  assertBool "CONTROL: the first root takes the pool's first ASID, which binds it"
    ((rootAt st2 poolDelR1.toNat).map (·.asid) == some a &&
      (resolveAsidRoot st2 a).map (·.1) == some poolDelR1)
  let st3 ← ok "the pool capability's delete" (poolDeleteCall (decodePoolDelete 5) #[] st2)
  assertBool "the pool's last capability deleted frees its table slot"
    (poolId st3).isNone
  assertBool "and erases the pool object"
    (match p1 with | some oid => (st3.objects[oid]?).isNone | none => false)
  assertBool "no root is written: the first root keeps its ASID, which binds nothing now"
    ((rootAt st3 poolDelR1.toNat).map (·.asid) == some a && (resolveAsidRoot st3 a).isNone)
  let st4 ← ok "the make-pool into the freed slot" (poolDeleteCall (decodeMakePool 5) #[1, 2] st3)
  assertBool "the pool is made again into slot 2" (poolId st4).isSome
  let st5 ← ok "the second assign" (poolDeleteCall (decodeAssign 5) #[4] st4)
  assertBool "the second root takes the same ASID, which binds it"
    ((rootAt st5 poolDelR2.toNat).map (·.asid) == some a &&
      (resolveAsidRoot st5 a).map (·.1) == some poolDelR2)
  let st6 ← ok "the stale root's delete" (poolDeleteCall (decodePoolDelete 3) #[] st5)
  assertBool "the stale root's delete erases it"
    (rootAt st6 poolDelR1.toNat).isNone
  assertBool "and leaves the new binding of its ASID in place"
    ((resolveAsidRoot st6 a).map (·.1) == some poolDelR2 && (poolId st6) == (poolId st5))

private def runPhysicalWriteChecks : IO Unit := do
  IO.println "-- §5l the physical writes a transition records (WS-BP BP7.2)"
  let st := tableScenario
  let va : Nat := 0x70000
  -- Carve order fixes each page: the root at the untyped's base, then the
  -- frame, then the four tables, one page each.
  let root := carveUtBase
  let frame := carveUtBase + SeLe4n.pageBytes
  let l1 := carveUtBase + 2 * SeLe4n.pageBytes
  let l2 := carveUtBase + 3 * SeLe4n.pageBytes
  let l3 := carveUtBase + 4 * SeLe4n.pageBytes
  let spare := carveUtBase + 5 * SeLe4n.pageBytes
  assertBool "the scenario starts with nothing owed"
    (SeLe4n.Testing.pendingWrites st == [])
  match runAll st
      [decodeCarve slotUtRetype vspaceRootTag 980 12, .assign 980,
       decodeCarve slotUtRetype frameTag 982 14,
       decodeCarve slotUtRetype pageTableTag 983 15,
       decodeCarve slotUtRetype pageTableTag 984 16,
       decodeCarve slotUtRetype pageTableTag 985 17,
       decodeCarve slotUtRetype pageTableTag 986 18] with
  | .error e => assertBool s!"carving a root, a frame and four tables succeeds (got {repr e})" false
  | .ok st1 => do
    assertBool "every carved page is zeroed in memory, in carve order"
      (recordedBy st st1 == [zero root, zero frame, zero l1, zero l2, zero l3, zero spare])
    -- v0.36.32: each zeroing owes its own page's clean to the Point of
    -- Unification and a domain-wide `IC IALLUIS` — the carved frame could be
    -- mapped executable next, and the zeroes must reach the instruction side
    -- before its previous contents can be fetched.  A write that owed nothing
    -- (the pre-v0.36.32 ledger) answers `none` here and fails the check.
    assertBool "every carve zeroing owes a clean-to-PoU of exactly its own page"
      ((recordedBy st st1).all fun w =>
        match w with
        | .zeroPage base =>
          w.icacheMaintenance
            == some (Architecture.ICacheInvalidation.cleanRangeIallu base SeLe4n.pageBytes)
        | _ => false)
    assertBool "and a descriptor store owes none (only a zeroing can precede a fetch)"
      ((tstore (root + 8) (tableDesc l1)).icacheMaintenance == none)
    match tableMap 15 12 va st1 with
    | .error e => assertBool s!"installing the level-1 table succeeds (got {repr e})" false
    | .ok ((), st2) => do
      -- 2^39 + 0x70000: level-0 index 1 (entry 0 is the kernel window).
      assertBool "a level-1 install stores its table descriptor at entry 1 of the root's page"
        (recordedBy st1 st2 == [tstore (root + 8) (tableDesc l1)])
      match (tableMapSt 16 12 va st2).bind (tableMapSt 17 12 va) with
      | .error e => assertBool s!"installing levels 2 and 3 succeeds (got {repr e})" false
      | .ok st3 => do
        assertBool "levels 2 and 3 store at entry 0 of the table above each"
          (recordedBy st2 st3 == [tstore l1 (tableDesc l2), tstore l2 (tableDesc l3)])
        match mapVia 12 va 14 permsRWUC st3 with
        | .error e => assertBool s!"mapping the frame succeeds (got {repr e})" false
        | .ok ((), st4) => do
          -- The page descriptor, bit by bit: the frame's address; valid page
          -- (0b11); AttrIndx 0 (Normal); AP 0b01 (EL0 read/write); SH inner;
          -- AF; nG (ASID-tagged); PXN (the kernel never executes it); UXN
          -- (not executable — no execute right).
          let bit (n : UInt64) : UInt64 := (1 : UInt64) <<< n
          let desc : UInt64 := frame.toUInt64 ||| (0b11 : UInt64) ||| bit 6 ||| (0b11 <<< (8 : UInt64)) |||
            bit 10 ||| bit 11 ||| bit 53 ||| bit 54
          assertBool "a mapping stores its page descriptor at the frame's level-3 entry (0x70 → +0x380)"
            (recordedBy st3 st4 == [store (l3 + 0x380) desc])
          match dispatchSyscallAsCurrent (decodeOwnUnmap 14) carveOwner Concurrency.bootCoreId st4 with
          | .error e => assertBool s!"unmapping the frame succeeds (got {repr e})" false
          | .ok ((), st5) => do
            assertBool "an unmap stores the invalid descriptor at the same entry"
              (recordedBy st4 st5 == [store (l3 + 0x380) 0])
            match dispatchSyscallAsCurrent (decodeTableUnmap 17) carveOwner Concurrency.bootCoreId st5 with
            | .error e => assertBool s!"unmapping the level-3 table succeeds (got {repr e})" false
            | .ok ((), st6) =>
              -- WS-SX SX42.1: as seL4's `performPageTableInvocationUnmap`
              -- clears the table it unmaps, the table's page is zeroed.
              assertBool "a table unmap clears its entry in the table above, zeroes the table, then drops the ASID's cached walks"
                (recordedBy st5 st6 == [tstore l2 0, zero l3, .invalidateAsid (SeLe4n.ASID.ofNat 1)])
          match dispatchSyscallAsCurrent (decodeDelete 15) carveOwner Concurrency.bootCoreId st4 with
          | .error e => assertBool s!"deleting the level-1 table's last capability succeeds (got {repr e})" false
          | .ok ((), sDel) => do
            let ws := recordedBy st4 sDel
            assertBool "destroying a table's last capability clears the root's entry for it"
              (ws.contains (tstore (root + 8) 0))
            assertBool "...zeroes the three table pages it takes out, so a stale one re-installs empty"
              ([l1, l2, l3].all (fun p => ws.contains (zero p)))
            assertBool "...and ends by dropping the ASID's cached walks"
              (ws.getLast? == some (.invalidateAsid (SeLe4n.ASID.ofNat 1)))
            assertBool "the untouched spare table's page is not rewritten"
              (!ws.contains (zero spare))
    -- A root with no table page records no descriptor: the walker has no page
    -- to read, so there is nothing to make agree.
    assertBool "a root that owns no page records no descriptor store"
      (match storeObject carveVsp (.vspaceRoot { asid := SeLe4n.ASID.ofNat 3, mappings := {} }) st1 with
       | .ok ((), s) =>
           match s.getVSpaceRoot? carveVsp with
           | some r => Architecture.mappingStore? s r (SeLe4n.Testing.fixtureUserVAddr va) == none &&
                       Architecture.slotStore? s r 1 1 == none
           | none => false
       | .error _ => false)
  -- The thread-translation operands: a thread whose root owns a page and a
  -- non-kernel ASID installs that page and ASID; any other runs under the
  -- kernel's translation, `(0, 0)`.
  -- The worker is put in the fixture's root first, through the set-space that
  -- copies the owner's capabilities into its slots.
  match runAll spaceScenario
      [decodeSetSpace slotWorkerTcb slotOwnCnGrant slotOwnVsp,
       decodeCarve slotUtRetype vspaceRootTag 980 12, .assign 980] with
  | .error e => assertBool s!"placing the worker and carving a root in the §5j scenario succeeds (got {repr e})" false
  | .ok sp1 => do
    assertBool "a thread in the fixture's mappable root installs that root's page and ASID"
      (Architecture.threadTranslationOperands sp1 spaceWorker ==
        ((0x7D000 : UInt64), carveAsid.toNat.toUInt64))
    assertBool "a thread whose root owns no page runs under the kernel's translation (0, 0)"
      (match storeObject carveVsp (.vspaceRoot { asid := carveAsid, mappings := {} }) sp1 with
       | .ok ((), s) => Architecture.threadTranslationOperands s spaceWorker == (0, 0)
       | .error _ => false)
    assertBool "a thread id that resolves to no thread runs under the kernel's translation (0, 0)"
      (Architecture.threadTranslationOperands sp1 ⟨99999⟩ == (0, 0))
    match setSpaceAs slotWorkerTcb slotOwnCnGrant 12 0 sp1 with
    | .error e => assertBool s!"moving the worker into the carved root succeeds (got {repr e})" false
    | .ok ((), sp2) =>
      assertBool "moved into the carved root, it installs that root's page under ASID 1"
        (Architecture.threadTranslationOperands sp2 spaceWorker == (carveUtBase.toUInt64, (1 : UInt64)))

-- ============================================================================
-- §5l  WS-ZA ZA5.4 part 21 — a memory object goes with its final capability
-- ============================================================================

/-- Does untyped `ut` record `oid` among its children? -/
private def recordsChildAt (st : SystemState) (ut : SeLe4n.ObjId) (oid : Nat) : Bool :=
  match st.getUntyped? ut with
  | some u => u.children.any (·.objId == SeLe4n.ObjId.ofNat oid)
  | none => false

private def runFinalDeleteRetireChecks : IO Unit := do
  IO.println "-- §5l the final capability's delete retires its memory object (WS-ZA ZA5.4)"
  -- A frame and a copy of its capability: the copy's delete is not final.
  match runAll carveScenario
      [decodeCarve slotUtRetype frameTag 950 slotCarved,
       decodeCopy slotCarved 12] with
  | .error e => assertBool s!"the carve-copy setup succeeds (got {repr e})" false
  | .ok st => do
    assertBool "setup: the untyped records the frame"
      (recordsChildAt st carveUt 950 && (frameAt st 950).isSome)
    match dispatchSyscallAsCurrent (decodeDelete 12) carveOwner Concurrency.bootCoreId st with
    | .error e => assertBool s!"deleting the copy succeeds (got {repr e})" false
    | .ok ((), st1) => do
      assertBool "deleting a capability that is not the last keeps the frame and its record"
        ((frameAt st1 950).isSome && recordsChildAt st1 carveUt 950)
      match dispatchSyscallAsCurrent (decodeDelete slotCarved) carveOwner Concurrency.bootCoreId st1 with
      | .error e => assertBool s!"deleting the last capability succeeds (got {repr e})" false
      | .ok ((), st2) => do
        assertBool "deleting the last capability retires the frame from the store"
          ((st2.objects[SeLe4n.ObjId.ofNat 950]?).isNone)
        assertBool "and from the untyped's child list"
          (!recordsChildAt st2 carveUt 950 && (st2.getUntyped? carveUt).isSome)
        assertBool "RETIRED: the plain delete left the frame in the store and recorded"
          (match cspaceDeleteSlot { cnode := carveCn, slot := SeLe4n.Slot.ofNat slotCarved } st1 with
            | .ok ((), stOld) => (frameAt stOld 950).isSome && recordsChildAt stOld carveUt 950
            | .error _ => false)
  -- A carved address space: its last capability's delete retires it and
  -- releases its ASID.
  match runAll carveScenario [decodeCarve slotUtRetype vspaceRootTag 980 12, .assign 980] with
  | .error e => assertBool s!"the root carve and assign succeed (got {repr e})" false
  | .ok st => do
    let one := SeLe4n.ASID.ofNat 1
    assertBool "setup: the root holds ASID 1"
      (st.asidLookup one == some (SeLe4n.ObjId.ofNat 980))
    match dispatchSyscallAsCurrent (decodeDelete 12) carveOwner Concurrency.bootCoreId st with
    | .error e => assertBool s!"deleting the root's capability succeeds (got {repr e})" false
    | .ok ((), st1) => do
      assertBool "the root is retired, its ASID released and unrecorded"
        ((rootAt st1 980).isNone && st1.asidLookup one == none && !recordsChildAt st1 carveUt 980)
      assertBool "and its ASID gets an acknowledged .aside1 round"
        ((Architecture.shootdownPostedOps st st1).contains (Architecture.encodeAsidInvalidation one))
  -- An unassigned root (carved, never given an ASID): its last capability's
  -- delete retires it and releases nothing, so the ledger owes no ASID
  -- invalidation (seL4's `deleteASID` runs only for a mapped root; the HAL
  -- refuses an invalidation of the kernel's ASID 0).
  match runAll carveScenario [decodeCarve slotUtRetype vspaceRootTag 980 12] with
  | .error e => assertBool s!"the unassigned root's carve succeeds (got {repr e})" false
  | .ok st => do
    assertBool "setup: the carved root holds no ASID"
      ((rootAt st 980).map (·.asid) == some SeLe4n.ASID.invalid)
    match dispatchSyscallAsCurrent (decodeDelete 12) carveOwner Concurrency.bootCoreId st with
    | .error e => assertBool s!"deleting the unassigned root's capability succeeds (got {repr e})" false
    | .ok ((), st1) => do
      assertBool "the unassigned root is retired and unrecorded"
        ((rootAt st1 980).isNone && !recordsChildAt st1 carveUt 980)
      let owed := (Architecture.decodeLedger st1.physicalWrites.bytes
        st1.physicalWrites.count).drop st.physicalWrites.count
      assertBool "and its delete owes no ASID invalidation"
        (owed.all fun w => w.1 != 2)
  -- A child untyped that still records a frame goes with its capability,
  -- spliced out of the derivation tree (WS-ZA ZA5.4 part 26): its parent
  -- records the frame in its place, and the frame goes with its own.
  match runAll carveScenario
      [decodeCarve slotUtRetype (untypedTagOfSize 12) 970 12,
       decodeCarve 12 frameTag 971 13] with
  | .error e => assertBool s!"the child-untyped setup succeeds (got {repr e})" false
  | .ok st => do
    match runAll st [decodeDelete 12] with
    | .error e => assertBool s!"deleting the child untyped's capability succeeds (got {repr e})" false
    | .ok st1 => do
      assertBool "an untyped recording a child is retired with its capability, its parent adopting the child"
        ((st1.objects[SeLe4n.ObjId.ofNat 970]?).isNone && !recordsChildAt st1 carveUt 970 &&
         recordsChildAt st1 carveUt 971 && (frameAt st1 971).isSome)
      match runAll st1 [decodeDelete 13] with
      | .error e => assertBool s!"deleting the frame's capability succeeds (got {repr e})" false
      | .ok st2 =>
        assertBool "the frame is retired from the adopting parent's list"
          ((frameAt st2 971).isNone && !recordsChildAt st2 carveUt 971)
  -- An empty child untyped goes with its last capability.
  match runAll carveScenario
      [decodeCarve slotUtRetype (untypedTagOfSize 12) 970 12, decodeDelete 12] with
  | .error e => assertBool s!"the child-untyped carve and delete succeed (got {repr e})" false
  | .ok st =>
    assertBool "a childless untyped is retired with its last capability"
      ((st.getUntyped? (SeLe4n.ObjId.ofNat 970)).isNone && !recordsChildAt st carveUt 970)
  -- A page table installed nowhere goes with its last capability.
  match runAll carveScenario
      [decodeCarve slotUtRetype pageTableTag 990 12, decodeDelete 12] with
  | .error e => assertBool s!"the table carve and delete succeed (got {repr e})" false
  | .ok st =>
    assertBool "a page table is retired with its last capability"
      ((st.getPageTable? (SeLe4n.ObjId.ofNat 990)).isNone && !recordsChildAt st carveUt 990)

-- ============================================================================
-- §5m  WS-ZA ZA5.4 part 22 — a quiescent kernel object goes with its final
-- capability, and so does what a space-slot replace destroys
-- ============================================================================

private def endpointTag : Nat := 1
private def notificationTag : Nat := 2
private def replyTag : Nat := 7
/-- A CNode of `2 ^ radix` slots. -/
private def cnodeTagOfRadix (radix : Nat) : Nat := 3 + radix * 256

/-- `.tcbBindNotification` on the TCB capability at `tcbSlot`; the
notification's capability address is extra capability 0 (WS-SX SX6.4), named in
the owner's IPC buffer by `bindStep`. -/
private def decodeBindNotification (tcbSlot : Nat) : SyscallDecodeResult :=
  { capAddr   := SeLe4n.CPtr.ofNat tcbSlot
  , msgInfo   := { length := 0, extraCaps := 1, label := 0 }
  , syscallId := .tcbBindNotification
  , msgRegs   := #[] }

/-- Dispatch `d` with `extra` named as its extra capability 0 in the owner's IPC
buffer, then name the grant-bearing root there again, the source root every
copy reads (`carveScenario`). -/
private def bindStep (d : SyscallDecodeResult) (extra : Nat) (st : SystemState) :
    Except KernelError SystemState :=
  match dispatchSyscallAsCurrent d carveOwner Concurrency.bootCoreId
      (SeLe4n.Testing.withSenderCapAddrs st carveOwner #[SeLe4n.CPtr.ofNat extra]) with
  | .error e => .error e
  | .ok ((), st') =>
    .ok (SeLe4n.Testing.withSenderCapAddrs st' carveOwner #[SeLe4n.CPtr.ofNat slotOwnCnGrant])

/-- Is an object stored at `oid`? -/
private def storedAt (st : SystemState) (oid : Nat) : Bool :=
  (st.objects[SeLe4n.ObjId.ofNat oid]?).isSome

private def runPassiveRetireChecks : IO Unit := do
  IO.println "-- §5m the final capability's delete retires a quiescent kernel object (WS-ZA ZA5.4)"
  for (name, tag) in [("endpoint", endpointTag), ("notification", notificationTag),
      ("reply", replyTag), ("CNode", cnodeTagOfRadix 2)] do
    match runAll carveScenario [decodeCarve slotUtRetype tag 960 12] with
    | .error e => assertBool s!"carving the {name} succeeds (got {repr e})" false
    | .ok st => do
      assertBool s!"setup: the untyped records the {name}"
        (recordsChildAt st carveUt 960 && storedAt st 960)
      match runAll st [decodeCopy 12 13, decodeDelete 13] with
      | .error e => assertBool s!"copying and deleting the {name}'s capability succeeds (got {repr e})" false
      | .ok st1 => do
        assertBool s!"deleting a capability to the {name} that is not the last keeps it"
          (storedAt st1 960 && recordsChildAt st1 carveUt 960)
        match runAll st1 [decodeDelete 12] with
        | .error e => assertBool s!"deleting the {name}'s last capability succeeds (got {repr e})" false
        | .ok st2 => do
          assertBool s!"deleting the {name}'s last capability retires it from the store and the untyped's list"
            (!storedAt st2 960 && !recordsChildAt st2 carveUt 960 && (st2.getUntyped? carveUt).isSome)
          assertBool s!"RETIRED: the plain delete left the {name} in the store and recorded"
            (match cspaceDeleteSlot { cnode := carveCn, slot := SeLe4n.Slot.ofNat 12 } st1 with
              | .ok ((), stOld) => storedAt stOld 960 && recordsChildAt stOld carveUt 960
              | .error _ => false)
          assertBool s!"the retired {name}'s id carves again"
            ((runAll st2 [decodeCarve slotUtRetype tag 960 12]).toOption.isSome)
  -- A registered endpoint is finalised before it is retired: its last
  -- capability's delete drops the registration it carries
  -- (`releaseFinalRegistration`, seL4's `finaliseCap` tearing down what the
  -- endpoint holds), so the endpoint is retired and its untyped resets.
  -- Before, the recorded `serviceRegistered` kept the endpoint out of the
  -- retirable kinds and no capability was left to revoke the service
  -- through, so the endpoint and its untyped's space were held for good.
  match runAll carveScenario [decodeCarve slotUtRetype endpointTag 960 12] with
  | .error e => assertBool s!"carving the endpoint to register succeeds (got {repr e})" false
  | .ok st0 =>
    match SystemState.lookupSlotCap st0 { cnode := carveCn, slot := SeLe4n.Slot.ofNat 12 } with
    | none => assertBool "the carved endpoint's capability is in slot 12" false
    | some epCap =>
      let iface : InterfaceSpec :=
        { ifaceId := ⟨1⟩, methodCount := 1, maxMessageSize := 1, maxResponseSize := 1,
          requiresGrant := false }
      let sid : ServiceId := ⟨960⟩
      let stI := { st0 with interfaceRegistry := st0.interfaceRegistry.insert iface.ifaceId iface }
      match registerService { iface := iface, endpointCap := epCap } stI with
      | .error e => assertBool s!"registering a service on the carved endpoint succeeds (got {repr e})" false
      | .ok ((), st) => do
        assertBool "setup: the registry holds the service and the endpoint records it"
          (st.serviceRegistry[sid]?.isSome &&
            (match st.getObject? (SeLe4n.ObjId.ofNat 960) with
              | some (.endpoint ep) => ep.serviceRegistered
              | _ => false))
        match runAll st [decodeDelete 12] with
        | .error e => assertBool s!"deleting the registered endpoint's last capability succeeds (got {repr e})" false
        | .ok st1 => do
          assertBool "deleting a registered endpoint's last capability drops its registration"
            (st1.serviceRegistry[sid]?.isNone)
          assertBool "...and retires the endpoint from the store and the untyped's list"
            (!storedAt st1 960 && !recordsChildAt st1 carveUt 960)
          assertBool "...so the next carve resets the untyped"
            (carveResets st1 slotUtRetype)
          assertBool "the registration alone keeps the endpoint from the retirable kinds (what the release drops)"
            (!passiveObjectRetirable st (SeLe4n.ObjId.ofNat 960))
  -- A notification bound to a thread is finalised before it is retired: its
  -- last capability's delete unbinds the thread (seL4's
  -- `unbindMaybeNotification`, `finaliseFinalObject`), and the then quiescent
  -- notification is retired (WS-ZA ZA5.4 part 23).
  match runAll spaceScenario
      [decodeCarve slotUtRetype notificationTag 960 12] >>=
      bindStep (decodeBindNotification slotWorkerTcb) 12 with
  | .error e => assertBool s!"carving and binding a notification succeeds (got {repr e})" false
  | .ok st => do
    assertBool "setup: the worker is bound to the carved notification"
      ((st.getTcb? spaceWorker).map (·.boundNotification) == some (some (SeLe4n.ObjId.ofNat 960)))
    match runAll st [decodeDelete 12] with
    | .error e => assertBool s!"deleting the bound notification's capability succeeds (got {repr e})" false
    | .ok st1 => do
      assertBool "deleting a bound notification's last capability unbinds its thread"
        ((st1.getTcb? spaceWorker).map (·.boundNotification) == some none)
      assertBool "...and retires it from the store and the untyped's list"
        (!storedAt st1 960 && !recordsChildAt st1 carveUt 960)
  -- The space-slot replace destroys what the slot held: a VSpace root whose
  -- last capability is the worker's slot is retired with it.
  match runAll spaceScenario
      [decodeCarve slotUtRetype vspaceRootTag 980 12, .assign 980,
       decodeSetSpace slotWorkerTcb slotOwnCnGrant 12,
       decodeDelete 12] with
  | .error e => assertBool s!"carving a root, moving the worker into it and deleting the source succeeds (got {repr e})" false
  | .ok st => do
    assertBool "setup: the worker's VSpace slot holds the carved root's last capability"
      ((rootAt st 980).isSome && rootsOf st spaceWorker == some (carveCn, SeLe4n.ObjId.ofNat 980))
    match runAll st [decodeSetSpace slotWorkerTcb slotOwnCnGrant slotOwnVsp] with
    | .error e => assertBool s!"moving the worker back to the boot root succeeds (got {repr e})" false
    | .ok st1 => do
      assertBool "the replace retires the root, releases its ASID and unrecords it"
        ((rootAt st1 980).isNone && st1.asidLookup (SeLe4n.ASID.ofNat 1) == none &&
          !recordsChildAt st1 carveUt 980)
      assertBool "and the worker names the boot root"
        (rootsOf st1 spaceWorker == some (carveCn, carveVsp))
  -- A replace that is not the last capability's destroy retires nothing.
  match runAll spaceScenario
      [decodeCarve slotUtRetype vspaceRootTag 980 12, .assign 980,
       decodeSetSpace slotWorkerTcb slotOwnCnGrant 12,
       decodeSetSpace slotWorkerTcb slotOwnCnGrant slotOwnVsp] with
  | .error e => assertBool s!"setting and replacing the worker's root succeeds (got {repr e})" false
  | .ok st =>
    assertBool "replacing a slot whose root another slot still names keeps the root"
      ((rootAt st 980).isSome && recordsChildAt st carveUt 980)

-- ============================================================================
-- §5n  WS-ZA ZA5.4 part 24 — a thread and a scheduling context are finalised
-- by their last capability's delete
-- ============================================================================

private def tcbTag : Nat := 0
/-- A scheduling context of `2 ^ 7` bytes, the least the carve takes
(`minSchedContextSizeBits`). -/
private def schedContextTag : Nat := 6 + 7 * 256

/-- `.schedContextBind` on the scheduling-context capability at `scSlot`; the
thread's capability address is extra capability 0 (WS-SX SX6.4), named in the
owner's IPC buffer by `bindStep`. -/
private def decodeBindSchedContext (scSlot : Nat) : SyscallDecodeResult :=
  { capAddr   := SeLe4n.CPtr.ofNat scSlot
  , msgInfo   := { length := 0, extraCaps := 1, label := 0 }
  , syscallId := .schedContextBind
  , msgRegs   := #[] }

/-- The scheduling-context code of the thread at `oid` (its id plus one, `0`
when unbound). -/
private def scCodeOf (st : SystemState) (oid : Nat) : Option Nat :=
  (st.getTcb? ⟨oid⟩).map (·.scBindingScCode)

/-- The thread at `oid` in the scheduler state `ts`, the state its IPC block
leaves it in. -/
private def stageThreadState (st : SystemState) (oid : Nat) (ts : ThreadState) : SystemState :=
  st.updateTcb ⟨oid⟩ fun t => { t with threadState := ts }

/-- A kernel step's state, its result dropped. -/
private def kernelState {α : Type} (r : Except KernelError (α × SystemState)) :
    Except KernelError SystemState :=
  match r with
  | .ok (_, s) => .ok s
  | .error e => .error e

private def runThreadFinaliseChecks : IO Unit := do
  IO.println "-- §5n the final capability's delete finalises a thread or a scheduling context (WS-ZA ZA5.4 part 24)"
  for (name, tag) in [("thread", tcbTag), ("scheduling context", schedContextTag)] do
    match runAll carveScenario [decodeCarve slotUtRetype tag 960 12] with
    | .error e => assertBool s!"carving the {name} succeeds (got {repr e})" false
    | .ok st => do
      assertBool s!"setup: the untyped records the {name}"
        (recordsChildAt st carveUt 960 && storedAt st 960)
      match runAll st [decodeCopy 12 13, decodeDelete 13] with
      | .error e => assertBool s!"copying and deleting the {name}'s capability succeeds (got {repr e})" false
      | .ok st1 => do
        assertBool s!"deleting a capability to the {name} that is not the last keeps it"
          (storedAt st1 960 && recordsChildAt st1 carveUt 960)
        match runAll st1 [decodeDelete 12] with
        | .error e => assertBool s!"deleting the {name}'s last capability succeeds (got {repr e})" false
        | .ok st2 => do
          assertBool s!"deleting the {name}'s last capability finalises it and retires it from the store and the untyped's list"
            (!storedAt st2 960 && !recordsChildAt st2 carveUt 960 && (st2.getUntyped? carveUt).isSome)
          assertBool s!"the finalised {name}'s id carves again"
            ((runAll st2 [decodeCarve slotUtRetype tag 960 12]).toOption.isSome)
  -- A thread bound to a notification is unbound from it (seL4's
  -- `unbindNotification`) before it is retired; the notification stays.
  match runAll carveScenario
      [decodeCarve slotUtRetype tcbTag 960 12,
       decodeCarve slotUtRetype notificationTag 961 13] >>=
      bindStep (decodeBindNotification 12) 13 with
  | .error e => assertBool s!"carving a thread and a notification and binding them succeeds (got {repr e})" false
  | .ok st => do
    assertBool "setup: the carved thread is bound to the carved notification"
      ((st.getTcb? ⟨960⟩).map (·.boundNotification) == some (some (SeLe4n.ObjId.ofNat 961)))
    match runAll st [decodeDelete 12] with
    | .error e => assertBool s!"deleting the bound thread's last capability succeeds (got {repr e})" false
    | .ok st1 =>
      assertBool "deleting a bound thread's last capability unbinds its notification and retires the thread"
        (!storedAt st1 960 && !recordsChildAt st1 carveUt 960 && storedAt st1 961 &&
          (st1.getNotification? (SeLe4n.ObjId.ofNat 961)).map (·.boundTCB) == some none)
  -- A scheduling context bound to a thread: either side's last capability's
  -- delete unbinds the two (seL4's `schedContext_unbindAllTCBs` /
  -- `unbindFromSC`) and retires only the destroyed side.
  match runAll carveScenario
      [decodeCarve slotUtRetype tcbTag 960 12,
       decodeCarve slotUtRetype schedContextTag 961 13] >>=
      bindStep (decodeBindSchedContext 13) 12 with
  | .error e => assertBool s!"carving a thread and a scheduling context and binding them succeeds (got {repr e})" false
  | .ok st => do
    assertBool "setup: the carved thread is bound to the carved scheduling context"
      (scCodeOf st 960 == some 962)
    match runAll st [decodeDelete 13] with
    | .error e => assertBool s!"deleting the bound scheduling context's last capability succeeds (got {repr e})" false
    | .ok st1 =>
      assertBool "deleting a bound scheduling context's last capability unbinds its thread and retires the context"
        (!storedAt st1 961 && !recordsChildAt st1 carveUt 961 && scCodeOf st1 960 == some 0)
    match runAll st [decodeDelete 12] with
    | .error e => assertBool s!"deleting the bound thread's last capability succeeds (got {repr e})" false
    | .ok st1 =>
      assertBool "deleting a bound thread's last capability unbinds its scheduling context and retires the thread"
        (!storedAt st1 960 && !recordsChildAt st1 carveUt 960 && storedAt st1 961 &&
          (st1.getSchedContext? ⟨961⟩).map (·.boundThreadCode) == some 0)
    -- The context's thread resumed, so queued on a core: the context's delete
    -- takes it off the run queue (seL4's `schedContext_unbindTCB` →
    -- `tcbSchedDequeue`) before the unbind, then retires the context; the
    -- thread stays, unbound and runnable on no core.  (WS-ZA ZA5.4 part 25)
    let resumeSc : SyscallDecodeResult :=
      { capAddr := SeLe4n.CPtr.ofNat 12, msgInfo := { length := 0, extraCaps := 0, label := 0 },
        syscallId := .tcbResume, msgRegs := #[] }
    -- A carved context holds no budget until it is configured, and seL4's
    -- resume enqueues a thread only when its context is schedulable
    -- (`schedContext_resume`, WS-ZA ZA6.33), so the context is given a budget
    -- in place of the configure this suite does not drive.
    let stBudget := st.updateSchedContext (SeLe4n.SchedContextId.ofNat 961) fun sc =>
      { sc with budget := ⟨10⟩, period := ⟨100⟩, budgetRemaining := ⟨10⟩, isActive := true }
    match runAll stBudget [resumeSc] with
    | .error e => assertBool s!"resuming the bound thread succeeds (got {repr e})" false
    | .ok stR => do
      assertBool "setup: the resumed bound thread is queued on some core"
        (runnableOnSomeCore stR ⟨960⟩ && scCodeOf stR 960 == some 962)
      match runAll stR [decodeDelete 13] with
      | .error e => assertBool s!"deleting a queued thread's scheduling context's last capability succeeds (got {repr e})" false
      | .ok st1 =>
        assertBool "deleting a queued thread's scheduling context dequeues and unbinds the thread and retires the context"
          (!storedAt st1 961 && !recordsChildAt st1 carveUt 961 && storedAt st1 960 &&
            scCodeOf st1 960 == some 0 && !runnableOnSomeCore st1 ⟨960⟩)
  -- A thread blocked on a notification as its head waiter has its wait
  -- cancelled (seL4's `suspend` → `cancelIPC`) and is retired, leaving the
  -- notification's queue empty.  No syscall blocks a thread whose space slots
  -- are empty (their finalising delete is a later row), so the wait is staged
  -- through the kernel's own wait on the carved thread.
  match runAll carveScenario
      [decodeCarve slotUtRetype tcbTag 960 12,
       decodeCarve slotUtRetype notificationTag 961 13] with
  | .error e => assertBool s!"carving a thread and a notification succeeds (got {repr e})" false
  | .ok st0 =>
    let staged := st0.updateTcb ⟨960⟩ fun t => { t with threadState := .BlockedNotif }
    match SeLe4n.Kernel.notificationWait (SeLe4n.ObjId.ofNat 961) ⟨960⟩ staged with
    | .error e => assertBool s!"the carved thread's wait on the carved notification blocks (got {repr e})" false
    | .ok (_, st) => do
      assertBool "setup: the carved thread is the carved notification's head waiter"
        ((st.getNotification? (SeLe4n.ObjId.ofNat 961)).map (·.waitHead) == some (some ⟨960⟩))
      match runAll st [decodeDelete 12] with
      | .error e => assertBool s!"deleting the blocked thread's last capability succeeds (got {repr e})" false
      | .ok st1 =>
        assertBool "deleting a blocked thread's last capability cancels its wait and retires it"
          (!storedAt st1 960 && !recordsChildAt st1 carveUt 960 &&
            (st1.getNotification? (SeLe4n.ObjId.ofNat 961)).map (·.waitHead) == some none)
  -- A thread a core holds is finalised as seL4's `finaliseCap` finalises it:
  -- suspended (taken off the run queue it waits on, or off the current slot of
  -- the core running it, that core's reschedule flag raised), every core's
  -- FP/SIMD and resident hold on it released, and retired.  Each placement is
  -- staged through the kernel's own writers on the carved thread.
  match runAll carveScenario [decodeCarve slotUtRetype tcbTag 960 12] with
  | .error e => assertBool s!"carving a thread succeeds (got {repr e})" false
  | .ok st0 => do
    let tid : SeLe4n.ThreadId := ⟨960⟩
    let c0 := Concurrency.bootCoreId
    let c1 : Concurrency.CoreId := ⟨1, by decide⟩
    let ready := st0.updateTcb tid fun t => { t with threadState := .Ready }
    -- Queued on the executing core.
    let queued := enqueueRunnableOnCore ready c0 tid
    assertBool "setup: the carved thread is queued on the executing core"
      (queued.queuedOn c0 tid)
    match runAll queued [decodeDelete 12] with
    | .error e => assertBool s!"deleting a queued thread's last capability succeeds (got {repr e})" false
    | .ok st1 =>
      assertBool "deleting a queued thread's last capability dequeues it and retires it"
        (!storedAt st1 960 && !recordsChildAt st1 carveUt 960 && !st1.queuedOn c0 tid)
    -- Resumed by the syscall (the QEMU exerciser's sequence), so queued
    -- wherever its placement puts it.
    let resume : SyscallDecodeResult :=
      { capAddr := SeLe4n.CPtr.ofNat 12, msgInfo := { length := 0, extraCaps := 0, label := 0 },
        syscallId := .tcbResume, msgRegs := #[] }
    match runAll st0 [resume] with
    | .error e => assertBool s!"resuming the carved thread succeeds (got {repr e})" false
    | .ok stR => do
      assertBool "setup: the resumed thread is queued on some core"
        (runnableOnSomeCore stR tid)
      match runAll stR [decodeDelete 12] with
      | .error e => assertBool s!"deleting a resumed thread's last capability succeeds (got {repr e})" false
      | .ok st1 =>
        assertBool "deleting a resumed thread's last capability dequeues it and retires it"
          (!storedAt st1 960 && !recordsChildAt st1 carveUt 960 && !runnableOnSomeCore st1 tid)
    -- Current on another core, that core's FP/SIMD owner and its resident.
    let remote : SystemState :=
      { ready with
        scheduler := ready.scheduler.setCurrentOnCore c1 (some tid)
        machine := (ready.machine.setFpOwnerOnCore c1 (some tid)).setResidentOnCore c1 (some tid) }
    assertBool "setup: the carved thread is current, FP owner and resident on core 1"
      (remote.scheduler.currentOnCore c1 == some tid && remote.machine.fpOwnerOnCore c1 == some tid &&
        remote.machine.residentOnCore c1 == some tid)
    match runAll remote [decodeDelete 12] with
    | .error e => assertBool s!"deleting a remotely running thread's last capability succeeds (got {repr e})" false
    | .ok st1 =>
      assertBool "deleting a thread running on another core retires it, empties that core's slot and its FP/SIMD and resident records, and flags that core to reschedule"
        (!storedAt st1 960 && !recordsChildAt st1 carveUt 960 &&
          st1.scheduler.currentOnCore c1 == none && st1.machine.fpOwnerOnCore c1 == none &&
          st1.machine.residentOnCore c1 == none && st1.scheduler.reschedulePendingOnCore c1)
    -- Current on the executing core itself, the self-delete's state, the
    -- finalisation run on the state directly (the syscall end to end, from a
    -- thread holding its spaces, is §5p's).  It vacates the core's own slot and
    -- flags the core, so the syscall step chooses a successor before it
    -- returns, and leaves the thread retirable; a destroyed caller's return
    -- frame is written nowhere (`stageCallerReturnFor_destroyed`).
    let ownCore : SystemState :=
      { ready with
        scheduler := ready.scheduler.setCurrentOnCore c0 (some tid)
        machine := (ready.machine.setFpOwnerOnCore c0 (some tid)).setResidentOnCore c0 (some tid) }
    let st1 := SeLe4n.Kernel.finaliseFinalObject 961 ownCore
    assertBool "finalising the executing core's current thread empties the core's slot and its FP/SIMD and resident records, flags the core to reschedule, and leaves the thread retirable"
      (st1.scheduler.currentOnCore c0 == none && st1.machine.fpOwnerOnCore c0 == none &&
        st1.machine.residentOnCore c0 == none && st1.scheduler.reschedulePendingOnCore c0 &&
        SeLe4n.Kernel.threadRetirable st1 (SeLe4n.ObjId.ofNat 960))
  -- A thread suspended while it shared a run queue with another is retired by
  -- its last capability's delete: the dequeue the suspend runs clears the
  -- thread's own run links with its core code (`TCB.detachRun`), so the
  -- already-`.Inactive` thread is quiescent; the other thread stays queued.
  match runAll carveScenario
      [decodeCarve slotUtRetype tcbTag 960 12,
       decodeCarve slotUtRetype tcbTag 961 13] with
  | .error e => assertBool s!"carving two threads succeeds (got {repr e})" false
  | .ok st0 => do
    let c0 := Concurrency.bootCoreId
    let ready := (st0.updateTcb ⟨960⟩ fun t => { t with threadState := .Ready }).updateTcb ⟨961⟩
      fun t => { t with threadState := .Ready }
    let shared := enqueueRunnableOnCore (enqueueRunnableOnCore ready c0 ⟨960⟩) c0 ⟨961⟩
    assertBool "setup: the two carved threads share the executing core's run queue"
      (shared.queuedOn c0 ⟨960⟩ && shared.queuedOn c0 ⟨961⟩ &&
        (shared.getTcb? ⟨960⟩).map (·.runNextCode) == some 962)
    let suspend : SyscallDecodeResult :=
      { capAddr := SeLe4n.CPtr.ofNat 12, msgInfo := { length := 0, extraCaps := 0, label := 0 },
        syscallId := .tcbSuspend, msgRegs := #[] }
    match runAll shared [suspend] with
    | .error e => assertBool s!"suspending the first queued thread succeeds (got {repr e})" false
    | .ok stS => do
      assertBool "the suspended thread is `.Inactive`, on no queue, and keeps no run link"
        (((stS.getTcb? ⟨960⟩).map fun t => t.threadState == .Inactive && t.runCoreCode == 0 &&
            t.runPrevCode == 0 && t.runNextCode == 0 && t.runBucketPrevCode == 0 &&
            t.runBucketNextCode == 0) == some true && stS.queuedOn c0 ⟨961⟩)
      match runAll stS [decodeDelete 12] with
      | .error e => assertBool s!"deleting the suspended thread's last capability succeeds (got {repr e})" false
      | .ok st1 =>
        assertBool "deleting a suspended thread's last capability retires it, the other thread still queued"
          (!storedAt st1 960 && !recordsChildAt st1 carveUt 960 && storedAt st1 961 &&
            st1.queuedOn c0 ⟨961⟩)
  -- A thread blocked on an endpoint (receiving, sending or calling) is
  -- cancelled off its queue wherever it waits there (seL4's `suspend` →
  -- `cancelIPC` → `blockedCancelIPC`), ended `.ready` with no message, and
  -- retired; its neighbours are linked to each other and stay blocked.  As for
  -- the notification wait, each block is staged through the kernel's own IPC on
  -- the carved threads, three waiting in carve order: the middle one's delete
  -- comes first, then the head's, then the tail's.
  let threeThreads : List OwnerStep :=
    [decodeCarve slotUtRetype tcbTag 960 12,
     decodeCarve slotUtRetype tcbTag 961 13,
     decodeCarve slotUtRetype tcbTag 962 14]
  let epId := SeLe4n.ObjId.ofNat 963
  let blocks : List (String × ThreadState × Bool × ThreadIpcState ×
      (SeLe4n.ThreadId → SystemState → Except KernelError SystemState)) :=
    [("receiving", .BlockedRecv, true, .blockedOnReceive epId,
       fun t st => kernelState (SeLe4n.Kernel.endpointReceiveDual epId t none st)),
     ("sending", .BlockedSend, false, .blockedOnSend epId,
       fun t st => kernelState (SeLe4n.Kernel.endpointSendDual epId t (.frame none false true) st)),
     ("calling", .BlockedCall, false, .blockedOnCall epId,
       fun t st => kernelState (SeLe4n.Kernel.endpointCall epId t (.frame none false true) st))]
  for (name, ts, isRecv, blocked, block) in blocks do
    match runAll carveScenario (threeThreads ++ [OwnerStep.call <| decodeCarve slotUtRetype endpointTag 963 15]) with
    | .error e => assertBool s!"carving three threads and an endpoint succeeds (got {repr e})" false
    | .ok st0 =>
      let staged := [960, 961, 962].foldl (fun s oid => stageThreadState s oid ts) st0
      let queued := [960, 961, 962].foldlM (fun s oid => block ⟨oid⟩ s) staged
      match queued with
      | .error e => assertBool s!"the carved threads' {name} on the carved endpoint blocks (got {repr e})" false
      | .ok st => do
        let queueOf (s : SystemState) := (s.getEndpoint? epId).map fun ep =>
          if isRecv then ep.receiveQ else ep.sendQ
        let blockedAt (s : SystemState) (oid : Nat) :=
          (s.getTcb? ⟨oid⟩).map (·.ipcState) == some blocked
        assertBool s!"setup: the three carved threads wait {name} on the carved endpoint in carve order"
          (queueOf st == some { head := some ⟨960⟩, tail := some ⟨962⟩ } &&
            blockedAt st 960 && blockedAt st 961 && blockedAt st 962)
        match runAll st [decodeDelete 13] with
        | .error e => assertBool s!"deleting the middle {name} thread's last capability succeeds (got {repr e})" false
        | .ok st1 => do
          assertBool s!"deleting a thread's last capability while it waits {name} mid-queue cancels it off the queue and retires it, its neighbours linked and still blocked"
            (!storedAt st1 961 && !recordsChildAt st1 carveUt 961 &&
              queueOf st1 == some { head := some ⟨960⟩, tail := some ⟨962⟩ } &&
              (st1.getTcb? ⟨960⟩).map (·.queueNext) == some (some ⟨962⟩) &&
              (match (st1.getTcb? ⟨962⟩).map (·.queuePPrev) with
                | some (some (QueuePPrev.tcbNext p)) => p == ⟨960⟩
                | _ => false) &&
              blockedAt st1 960 && blockedAt st1 962)
          match runAll st1 [decodeDelete 12] with
          | .error e => assertBool s!"deleting the head {name} thread's last capability succeeds (got {repr e})" false
          | .ok st2 => do
            assertBool s!"deleting the head {name} thread's last capability retires it and leaves the tail alone at the queue"
              (!storedAt st2 960 && queueOf st2 == some { head := some ⟨962⟩, tail := some ⟨962⟩ } &&
                blockedAt st2 962)
            match runAll st2 [decodeDelete 14] with
            | .error e => assertBool s!"deleting the last {name} thread's last capability succeeds (got {repr e})" false
            | .ok st3 =>
              assertBool s!"deleting the last {name} thread's last capability retires it and empties the queue"
                (!storedAt st3 962 && queueOf st3 == some {})
  -- A ready thread holding a delivered message it has not yet read is
  -- finalised and retired, its message dropped with it (seL4 keeps a delivered
  -- message only in the receiver's registers and IPC buffer); so is a
  -- suspended one still holding one.  The message is staged on the carved
  -- thread directly, as a payload wake leaves it.
  for (name, ts) in [("ready", ThreadState.Ready), ("suspended", ThreadState.Inactive)] do
    match runAll carveScenario [decodeCarve slotUtRetype tcbTag 960 12] with
    | .error e => assertBool s!"carving a thread succeeds (got {repr e})" false
    | .ok st0 => do
      let msg : IpcMessage := { registers := #[SeLe4n.RegValue.ofNat 7] }
      let staged := st0.updateTcb ⟨960⟩ fun t => { t with threadState := ts, pendingMessage := some msg }
      assertBool s!"setup: the carved {name} thread holds a pending message"
        ((staged.getTcb? ⟨960⟩).map (·.pendingMessage.isSome) == some true)
      match runAll staged [decodeDelete 12] with
      | .error e => assertBool s!"deleting the {name} thread's last capability succeeds (got {repr e})" false
      | .ok st1 =>
        assertBool s!"deleting a {name} thread's last capability while it holds a pending message finalises and retires it"
          (!storedAt st1 960 && !recordsChildAt st1 carveUt 960)
  -- A thread waiting on a notification behind another is cancelled off the
  -- queue just as its head is, wherever it waits: the middle waiter's delete,
  -- then the tail's.
  match runAll carveScenario (threeThreads ++ [OwnerStep.call <| decodeCarve slotUtRetype notificationTag 963 15]) with
  | .error e => assertBool s!"carving three threads and a notification succeeds (got {repr e})" false
  | .ok st0 =>
    let staged := [960, 961, 962].foldl (fun s oid => stageThreadState s oid .BlockedNotif) st0
    let queued := [960, 961, 962].foldlM (fun s oid =>
      kernelState (SeLe4n.Kernel.notificationWait (SeLe4n.ObjId.ofNat 963) ⟨oid⟩ s)) staged
    match queued with
    | .error e => assertBool s!"the carved threads' waits on the carved notification block (got {repr e})" false
    | .ok st => do
      let endsOf (s : SystemState) := (s.getNotification? (SeLe4n.ObjId.ofNat 963)).map fun n =>
        (n.waitHead, n.waitTail)
      assertBool "setup: the three carved threads wait on the carved notification in carve order"
        (endsOf st == some (some ⟨960⟩, some ⟨962⟩))
      match runAll st [decodeDelete 13] with
      | .error e => assertBool s!"deleting the middle waiter's last capability succeeds (got {repr e})" false
      | .ok st1 => do
        assertBool "deleting a mid-queue notification waiter's last capability cancels its wait and retires it, its neighbours linked"
          (!storedAt st1 961 && !recordsChildAt st1 carveUt 961 &&
            endsOf st1 == some (some ⟨960⟩, some ⟨962⟩) &&
            (st1.getTcb? ⟨960⟩).map (·.ntfnNext) == some (some ⟨962⟩) &&
            (st1.getTcb? ⟨962⟩).map (·.ntfnPrev) == some (some ⟨960⟩))
        match runAll st1 [decodeDelete 14] with
        | .error e => assertBool s!"deleting the tail waiter's last capability succeeds (got {repr e})" false
        | .ok st2 =>
          assertBool "deleting the tail notification waiter's last capability retires it, the head now the tail"
            (!storedAt st2 962 && endsOf st2 == some (some ⟨960⟩, some ⟨960⟩) &&
              (st2.getTcb? ⟨960⟩).map (·.ntfnNext) == some none)

/-- The reply at `oid`, if one is stored there. -/
private def replyAt (st : SystemState) (oid : Nat) : Option SeLe4n.Kernel.Reply :=
  st.getReply? ⟨oid⟩

/-- Stage the carved thread at `960` as a caller blocked, after a call on the
endpoint at `ep`, on the carved reply at `rid`, whose server is `server?`: no
syscall blocks a thread whose space slots are empty (their finalising delete is
a later row), so the call's two writes are the kernel's own — the caller's
`.blockedOnReply` state, then `linkCallerReply`'s two links. -/
private def stageCallerOn (st : SystemState) (caller ep rid : Nat)
    (server? : Option SeLe4n.ThreadId) : Option SystemState :=
  let st1 := st.updateTcb ⟨caller⟩ fun t =>
    { (t.setIpcState (.blockedOnReply (SeLe4n.ObjId.ofNat ep) server?)) with
        threadState := .BlockedCall }
  match SystemState.linkCallerReply ⟨caller⟩ ⟨rid⟩ st1 with
  | .ok ((), st2) => some st2
  | .error _ => none

/-- `stageCallerOn` for the carved caller at `960`. -/
private def stageReplyCallerOn (st : SystemState) (ep rid : Nat)
    (server? : Option SeLe4n.ThreadId) : Option SystemState :=
  stageCallerOn st 960 ep rid server?

/-- The callers `(caller, reply)` each staged on its reply with the server
`sv`, each joining `sv`'s reply-waiter queue as its call makes it. -/
private def stageWaitersOn (st : SystemState) (sv : SeLe4n.ThreadId) :
    List (Nat × Nat) → Option SystemState
  | [] => some st
  | (c, r) :: rest =>
    match stageCallerOn st c 0 r (some sv) with
    | some st1 => stageWaitersOn (SystemState.linkReplyWaiter st1 ⟨c⟩ sv) sv rest
    | none => none

/-- The caller at `oid` ended as `reply_remove` ends it: `.Inactive`, holding
no reply, and on no server's queue. -/
private def waiterEnded (st : SystemState) (oid : Nat) : Bool :=
  (st.getTcb? ⟨oid⟩).map (fun t => t.threadState == .Inactive && t.replyObjectCode == 0 &&
    t.ipcStateCode == 0 && t.replyWaiterNextCode == 0 && t.replyWaiterPrevCode == 0) == some true

/-- The caller at `oid` orphaned as seL4 MCS leaves a caller whose server is
finalised: still blocked on its reply `rid` (`replyTCB` intact), recording no
server, and on no server's queue. -/
private def waiterOrphaned (st : SystemState) (oid rid : Nat) : Bool :=
  (st.getTcb? ⟨oid⟩).map (fun t => (match t.ipcState with
      | .blockedOnReply _ none => true
      | _ => false) && t.replyObjectCode == rid + 1 &&
    t.replyWaiterNextCode == 0 && t.replyWaiterPrevCode == 0) == some true &&
  (replyAt st rid).map (·.callerCode) == some (oid + 1)

/-- The caller at `960` staged on the reply at `961`, after a call on no
endpoint the scenario carves. -/
private def stageReplyCaller (st : SystemState) (server? : Option SeLe4n.ThreadId) :
    Option SystemState :=
  stageReplyCallerOn st 0 961 server?

private def runReplyFinaliseChecks : IO Unit := do
  IO.println "-- §5o the final capability's delete finalises a busy reply or a scheduling context's reply stack (WS-ZA ZA5.4 part 25)"
  -- A reply whose caller still waits on it: its delete cancels the caller's
  -- blocked call (seL4's `reply_remove` / `reply_unlink`), makes the caller
  -- inactive and retires the reply.
  for server? in [none, some (⟨962⟩ : SeLe4n.ThreadId)] do
    match runAll carveScenario
        [decodeCarve slotUtRetype tcbTag 960 12,
         decodeCarve slotUtRetype replyTag 961 13,
         decodeCarve slotUtRetype tcbTag 962 14] with
    | .error e => assertBool s!"carving a caller, a reply and a server succeeds (got {repr e})" false
    | .ok st0 =>
      match stageReplyCaller st0 server? with
      | none => assertBool "staging the carved caller's call on the carved reply succeeds" false
      | some st => do
        assertBool s!"setup: the carved reply's caller is the carved thread (server {repr server?})"
          ((replyAt st 961).map (·.callerCode) == some 961 &&
            (st.getTcb? ⟨960⟩).map (·.replyObjectCode) == some 962)
        match runAll st [decodeDelete 13] with
        | .error e => assertBool s!"deleting the busy reply's last capability succeeds (got {repr e})" false
        | .ok st1 =>
          assertBool s!"deleting a busy reply's last capability cancels its caller's call, makes the caller inactive and retires the reply (server {repr server?})"
            (!storedAt st1 961 && !recordsChildAt st1 carveUt 961 && storedAt st1 960 &&
              (st1.getTcb? ⟨960⟩).map (fun t =>
                t.replyObjectCode == 0 && t.ipcStateCode == 0 && t.threadState == .Inactive) ==
                some true)
  -- A busy reply whose caller a core still holds as its FP/SIMD owner: the
  -- delete finalises it all the same (seL4 keeps a lazily saved context across
  -- `setThreadState Inactive`), and the hold stays.
  match runAll carveScenario
      [decodeCarve slotUtRetype tcbTag 960 12,
       decodeCarve slotUtRetype replyTag 961 13] with
  | .error e => assertBool s!"carving a caller and a reply succeeds (got {repr e})" false
  | .ok st0 =>
    let c1 : Concurrency.CoreId := ⟨1, by decide⟩
    match stageReplyCaller st0 none with
    | none => assertBool "staging the carved caller's call on the carved reply succeeds" false
    | some st =>
      let held : SystemState :=
        { st with machine := st.machine.setFpOwnerOnCore c1 (some ⟨960⟩) }
      match runAll held [decodeDelete 13] with
      | .error e => assertBool s!"deleting a held caller's reply's last capability succeeds (got {repr e})" false
      | .ok st1 =>
        assertBool "deleting the reply of a caller a core holds finalises the reply and leaves the hold"
          (!storedAt st1 961 && !recordsChildAt st1 carveUt 961 &&
            (st1.getTcb? ⟨960⟩).map (·.threadState) == some .Inactive &&
            st1.machine.fpOwnerOnCore c1 == some ⟨960⟩)
  -- A reply a receiver has stashed for the call it waits for: the delete
  -- clears the stash (seL4's `reply_unlink` on a `BlockedOnReceive` thread),
  -- the receiver keeps waiting on its endpoint, and the reply is retired.
  match runAll carveScenario
      [decodeCarve slotUtRetype tcbTag 960 12,
       decodeCarve slotUtRetype replyTag 961 13,
       decodeCarve slotUtRetype endpointTag 962 14] with
  | .error e => assertBool s!"carving a receiver, a reply and an endpoint succeeds (got {repr e})" false
  | .ok st0 => do
    -- The stash as a receive makes it: the Reply records its stasher, then the
    -- receiver stashes it.
    let st := (st0.recordReplyStasher 962 ⟨960⟩).updateTcb ⟨960⟩ fun t =>
      { (t.setIpcState (.blockedOnReceive (SeLe4n.ObjId.ofNat 962))) with
          threadState := .BlockedRecv, pendingReceiveReplyCode := 962 }
    assertBool "setup: the carved receiver stashes the carved reply, recorded on the reply"
      (SystemState.replyIsStashed st ⟨961⟩ &&
        (st.getReply? ⟨961⟩).any (fun r => st.replyStashedAt ⟨961⟩ r))
    match runAll st [decodeDelete 13] with
    | .error e => assertBool s!"deleting a stashed reply's last capability succeeds (got {repr e})" false
    | .ok st1 =>
      assertBool "deleting a stashed reply's last capability clears the stash, keeps the receiver waiting and retires the reply"
        (!storedAt st1 961 && !recordsChildAt st1 carveUt 961 &&
          (st1.getTcb? ⟨960⟩).map (fun t => t.pendingReceiveReplyCode == 0 && t.ipcStateCode == 1) ==
            some true)
  -- A reply heading the stack of the context its caller lent a server: its
  -- delete pops it (seL4's `reply_remove` head branch, `reply_pop`) — the
  -- context goes back to the caller, the server holds none — then cancels the
  -- caller's call, makes the caller inactive and retires the reply.
  match runAll carveScenario
      [decodeCarve slotUtRetype tcbTag 960 12,
       decodeCarve slotUtRetype replyTag 961 13,
       decodeCarve slotUtRetype tcbTag 962 14,
       decodeCarve slotUtRetype schedContextTag 963 15] with
  | .error e => assertBool s!"carving a caller, a reply, a server and a context succeeds (got {repr e})" false
  | .ok st0 =>
    match stageReplyCaller st0 (some ⟨962⟩) with
    | none => assertBool "staging the carved caller's call on the carved reply succeeds" false
    | some st =>
      match replyAt st 961 with
      | none => assertBool "setup: the carved reply is stored" false
      | some r =>
        match SeLe4n.Model.storeObject (SeLe4n.ObjId.ofNat 961)
            (.reply { r with next := some (.head ⟨963⟩) }) st with
        | .error _ => assertBool "staging the reply as the lent context's stack head succeeds" false
        | .ok ((), stH) => do
          -- The loan as a call's first donation makes it (`donateSchedContext`):
          -- the context names the reply as its head and the server as its
          -- holder; the server holds it on loan from the caller.
          let stL := (stH.updateSchedContext ⟨963⟩ fun sc =>
              { sc with scReply := some ⟨961⟩, boundThreadCode := 963 }).updateTcb ⟨962⟩ fun t =>
            { t with scBindingScCode := 964, scBindingOwnerCode := 961 }
          assertBool "setup: the server holds the context on loan from the caller, and the reply heads its stack"
            ((stL.getSchedContext? ⟨963⟩).map (fun sc => sc.scReply == some ⟨961⟩ && sc.boundThreadCode == 963) == some true &&
              (stL.getTcb? ⟨962⟩).map (·.schedContextBinding) == some (.donated ⟨963⟩ ⟨960⟩))
          match runAll stL [decodeDelete 13] with
          | .error e => assertBool s!"deleting the lent context's head reply's last capability succeeds (got {repr e})" false
          | .ok st1 =>
            assertBool "deleting a head reply's last capability hands the context back to the caller, makes the caller inactive and retires the reply"
              (!storedAt st1 961 && !recordsChildAt st1 carveUt 961 &&
                (st1.getSchedContext? ⟨963⟩).map (fun sc => sc.scReply.isNone && sc.boundThreadCode == 961) == some true &&
                (st1.getTcb? ⟨960⟩).map (fun t =>
                  t.schedContextBinding == .bound ⟨963⟩ && t.replyObjectCode == 0 &&
                    t.threadState == .Inactive) == some true &&
                (st1.getTcb? ⟨962⟩).map (·.schedContextBinding) == some .unbound)
  -- A thread blocked on a reply, holding the reply link: its own delete
  -- removes the reply as seL4's `reply_remove_tcb` does — the call cancelled,
  -- the reply unlinked from it — then suspends and retires it; the reply stays,
  -- linked to no caller.
  for server? in [none, some (⟨962⟩ : SeLe4n.ThreadId)] do
    match runAll carveScenario
        [decodeCarve slotUtRetype tcbTag 960 12,
         decodeCarve slotUtRetype replyTag 961 13,
         decodeCarve slotUtRetype tcbTag 962 14] with
    | .error e => assertBool s!"carving a caller, a reply and a server succeeds (got {repr e})" false
    | .ok st0 =>
      -- With a server, the caller joins its reply-waiter queue as the call
      -- makes it (`linkReplyWaiter`).
      match (stageReplyCaller st0 server?).map fun s =>
          match server? with
          | some sv => SystemState.linkReplyWaiter s ⟨960⟩ sv
          | none => s with
      | none => assertBool "staging the carved caller's call on the carved reply succeeds" false
      | some st => do
        assertBool s!"setup: the carved caller is blocked on the carved reply and holds its link (server {repr server?})"
          ((st.getTcb? ⟨960⟩).map (fun t => t.replyObjectCode == 962 && decide (4 ≤ t.ipcStateCode)) ==
            some true &&
            (server?.isNone || (st.getTcb? ⟨962⟩).map (·.replyWaitersHeadCode) == some 961))
        match runAll st [decodeDelete 12] with
        | .error e => assertBool s!"deleting the reply-blocked caller's last capability succeeds (got {repr e})" false
        | .ok st1 =>
          assertBool s!"deleting a reply-blocked caller's last capability removes its reply and retires it, the reply linked to no caller (server {repr server?})"
            (!storedAt st1 960 && !recordsChildAt st1 carveUt 960 && storedAt st1 961 &&
              (replyAt st1 961).map (·.callerCode) == some 0 && storedAt st1 962 &&
              (st1.getTcb? ⟨962⟩).map (fun t => t.replyWaitersHeadCode == 0 && t.replyWaitersCount == 0) ==
                some true)
  -- A reply-blocked caller lending its context to its server, its reply heading
  -- the context's stack: its delete cuts the reply off the context as seL4's
  -- `reply_remove_tcb` does (`sc->scReply = NULL`) — the server keeps the
  -- context, now as its own — then retires the caller; the reply heads no stack
  -- and is linked to no caller.
  match runAll carveScenario
      [decodeCarve slotUtRetype tcbTag 960 12,
       decodeCarve slotUtRetype replyTag 961 13,
       decodeCarve slotUtRetype tcbTag 962 14,
       decodeCarve slotUtRetype schedContextTag 963 15] with
  | .error e => assertBool s!"carving a caller, a reply, a server and a context succeeds (got {repr e})" false
  | .ok st0 =>
    match stageReplyCaller st0 (some ⟨962⟩) with
    | none => assertBool "staging the carved caller's call on the carved reply succeeds" false
    | some st =>
      match replyAt st 961 with
      | none => assertBool "setup: the carved reply is stored" false
      | some r =>
        match SeLe4n.Model.storeObject (SeLe4n.ObjId.ofNat 961)
            (.reply { r with next := some (.head ⟨963⟩) }) st with
        | .error _ => assertBool "staging the reply as the lent context's stack head succeeds" false
        | .ok ((), stH) => do
          let stL := (stH.updateSchedContext ⟨963⟩ fun sc =>
              { sc with scReply := some ⟨961⟩, boundThreadCode := 963 }).updateTcb ⟨962⟩ fun t =>
            { t with scBindingScCode := 964, scBindingOwnerCode := 961 }
          assertBool "setup: the server holds the caller's context on loan, and the caller's reply heads its stack"
            ((stL.getTcb? ⟨962⟩).map (·.schedContextBinding) == some (.donated ⟨963⟩ ⟨960⟩) &&
              (stL.getTcb? ⟨960⟩).map (·.replyObjectCode) == some 962)
          match runAll stL [decodeDelete 12] with
          | .error e => assertBool s!"deleting the lending caller's last capability succeeds (got {repr e})" false
          | .ok st1 =>
            assertBool "deleting a lending caller's last capability cuts its reply off the context, the server keeping it, and retires the caller"
              (!storedAt st1 960 && !recordsChildAt st1 carveUt 960 &&
                (st1.getSchedContext? ⟨963⟩).map (fun sc =>
                  sc.scReply.isNone && sc.boundThreadCode == 963) == some true &&
                (st1.getTcb? ⟨962⟩).map (·.schedContextBinding) == some (.bound ⟨963⟩) &&
                (replyAt st1 961).map (fun r => r.next.isNone && r.callerCode == 0) == some true)
  -- A receiver waiting on an endpoint with a reply stashed for the call it
  -- waits for: its own delete cancels the receive (seL4's `suspend` →
  -- `cancelIPC`, `reply_unlink` on the stash) and retires it; the reply stays,
  -- stashed by no thread.
  match runAll carveScenario
      [decodeCarve slotUtRetype tcbTag 960 12,
       decodeCarve slotUtRetype replyTag 961 13,
       decodeCarve slotUtRetype endpointTag 962 14] with
  | .error e => assertBool s!"carving a receiver, a reply and an endpoint succeeds (got {repr e})" false
  | .ok st0 =>
    match kernelState (SeLe4n.Kernel.endpointReceiveDual (SeLe4n.ObjId.ofNat 962) ⟨960⟩
        (some ⟨961⟩) (stageThreadState st0 960 .BlockedRecv)) with
    | .error e => assertBool s!"the carved receiver's receive with a reply blocks (got {repr e})" false
    | .ok st => do
      assertBool "setup: the carved receiver waits on the carved endpoint with the carved reply stashed"
        ((st.getTcb? ⟨960⟩).map (fun t => t.pendingReceiveReplyCode == 962 && t.ipcStateCode == 1) ==
          some true && SystemState.replyIsStashed st ⟨961⟩)
      match runAll st [decodeDelete 12] with
      | .error e => assertBool s!"deleting the stashing receiver's last capability succeeds (got {repr e})" false
      | .ok st1 =>
        assertBool "deleting a stashing receiver's last capability cancels its receive and retires it, the reply stashed by no thread"
          (!storedAt st1 960 && !recordsChildAt st1 carveUt 960 && storedAt st1 961 &&
            !SystemState.replyIsStashed st1 ⟨961⟩ &&
            (st1.getEndpoint? (SeLe4n.ObjId.ofNat 962)).map (·.receiveQ) == some {})
  -- A reply heading a stack whose pop would not commit — here the context does
  -- not name it back as its head, nor any thread as its holder — is not
  -- finalised: checks before writes, its delete keeps the reply and its caller.
  match runAll carveScenario
      [decodeCarve slotUtRetype tcbTag 960 12,
       decodeCarve slotUtRetype replyTag 961 13,
       decodeCarve slotUtRetype schedContextTag 963 14] with
  | .error e => assertBool s!"carving a caller, a reply and a context succeeds (got {repr e})" false
  | .ok st0 =>
    match stageReplyCaller st0 none with
    | none => assertBool "staging the carved caller's call on the carved reply succeeds" false
    | some st =>
      match replyAt st 961 with
      | none => assertBool "setup: the carved reply is stored" false
      | some r =>
        match SeLe4n.Model.storeObject (SeLe4n.ObjId.ofNat 961)
            (.reply { r with next := some (.head ⟨963⟩) }) st with
        | .error _ => assertBool "staging the reply as a stack head succeeds" false
        | .ok ((), stH) =>
          match runAll stH [decodeDelete 13] with
          | .error e => assertBool s!"deleting the head reply's last capability succeeds (got {repr e})" false
          | .ok st1 =>
            assertBool "deleting a head reply whose pop would not commit keeps it and its caller"
              (storedAt st1 961 && (replyAt st1 961).map (·.callerCode) == some 961)
  -- A scheduling context heading a reply stack: its delete lets go of the
  -- stack (seL4's `schedContext_unbindReply`: the head's upward link cleared)
  -- and retires the context; the reply and its caller stay.
  match runAll carveScenario
      [decodeCarve slotUtRetype tcbTag 960 12,
       decodeCarve slotUtRetype replyTag 961 13,
       decodeCarve slotUtRetype schedContextTag 963 14] with
  | .error e => assertBool s!"carving a caller, a reply and a context succeeds (got {repr e})" false
  | .ok st0 =>
    match stageReplyCaller st0 none with
    | some st =>
      match replyAt st 961 with
      | none => assertBool "setup: the carved reply is stored" false
      | some r =>
        match SeLe4n.Model.storeObject (SeLe4n.ObjId.ofNat 961)
            (.reply { r with next := some (.head ⟨963⟩) }) st with
        | .error _ => assertBool "staging the reply as the context's stack head succeeds" false
        | .ok ((), stH) => do
          let stS := stH.updateSchedContext ⟨963⟩ fun sc => { sc with scReply := some ⟨961⟩ }
          assertBool "setup: the carved context heads the carved reply's stack"
            ((stS.getSchedContext? ⟨963⟩).map (·.scReply) == some (some ⟨961⟩))
          match runAll stS [decodeDelete 14] with
          | .error e => assertBool s!"deleting the stack-heading context's last capability succeeds (got {repr e})" false
          | .ok st1 =>
            assertBool "deleting a stack-heading context's last capability lets go of the stack and retires the context"
              (!storedAt st1 963 && !recordsChildAt st1 carveUt 963 && storedAt st1 961 &&
                (replyAt st1 961).map (fun r => r.next.isNone && r.callerCode == 961) == some true)
    | none => assertBool "staging the carved caller's call on the carved reply succeeds" false
  -- An endpoint a reply-blocked caller called through: the caller waits on its
  -- reply object, not on the endpoint (seL4's MCS `BlockedOnReply`), so the
  -- endpoint's last capability's delete retires it; the caller still waits.
  match runAll carveScenario
      [decodeCarve slotUtRetype tcbTag 960 12,
       decodeCarve slotUtRetype replyTag 961 13,
       decodeCarve slotUtRetype endpointTag 962 14] with
  | .error e => assertBool s!"carving a caller, a reply and an endpoint succeeds (got {repr e})" false
  | .ok st0 =>
    match stageReplyCallerOn st0 962 961 none with
    | none => assertBool "staging the carved caller's call through the carved endpoint succeeds" false
    | some st =>
      match runAll st [decodeDelete 14] with
      | .error e => assertBool s!"deleting the called endpoint's last capability succeeds (got {repr e})" false
      | .ok st1 =>
        assertBool "deleting the last capability of an endpoint only a reply-blocked caller names retires it"
          (!storedAt st1 962 && !recordsChildAt st1 carveUt 962 && storedAt st1 961 &&
            (replyAt st1 961).map (·.callerCode) == some 961)

/-- A server's delete leaves every caller waiting on it blocked on its reply
with no server recorded, as seL4 MCS's `finaliseCap` leaves it: the server's
context, bound or borrowed, is unbound and not returned to its lender
(`schedContext_unbindTCB`); the callers wait until their reply objects go. -/
private def runReplyWaiterFinaliseChecks : IO Unit := do
  IO.println "-- §5o a server's delete orphans every caller waiting on it (WS-ZA ZA6.34)"
  -- A borrowing server: the lender at `960` (reply `961`, heading the lent
  -- context `963`'s stack) and one more waiter at `964` (reply `965`).  The
  -- server's delete unbinds the borrowed context, which keeps heading the
  -- lender's reply, and leaves both callers blocked on their replies.
  match runAll carveScenario
      [decodeCarve slotUtRetype tcbTag 960 10,
       decodeCarve slotUtRetype replyTag 961 11,
       decodeCarve slotUtRetype tcbTag 962 12,
       decodeCarve slotUtRetype schedContextTag 963 13,
       decodeCarve slotUtRetype tcbTag 964 14,
       decodeCarve slotUtRetype replyTag 965 15] with
  | .error e => assertBool s!"carving a lender, a server, a context and a second waiter succeeds (got {repr e})" false
  | .ok st0 =>
    match stageWaitersOn st0 ⟨962⟩ [(960, 961), (964, 965)] with
    | none => assertBool "staging both callers on the carved server succeeds" false
    | some st =>
      match replyAt st 961 with
      | none => assertBool "setup: the lender's reply is stored" false
      | some r =>
        match SeLe4n.Model.storeObject (SeLe4n.ObjId.ofNat 961)
            (.reply { r with next := some (.head ⟨963⟩) }) st with
        | .error _ => assertBool "staging the lender's reply as the lent context's stack head succeeds" false
        | .ok ((), stH) => do
          let stL := (stH.updateSchedContext ⟨963⟩ fun sc =>
              { sc with scReply := some ⟨961⟩, boundThreadCode := 963 }).updateTcb ⟨962⟩ fun t =>
            { t with scBindingScCode := 964, scBindingOwnerCode := 961 }
          assertBool "setup: the server borrows the lender's context and has two waiters"
            ((stL.getTcb? ⟨962⟩).map (fun t => t.schedContextBinding == .donated ⟨963⟩ ⟨960⟩ &&
              t.replyWaitersCount == 2) == some true)
          match runAll stL [decodeDelete 12] with
          | .error e => assertBool s!"deleting the borrowing server's last capability succeeds (got {repr e})" false
          | .ok st1 => do
            assertBool "deleting a borrowing server orphans its lender and its other waiter, unbinds the borrowed context without returning it, and retires the server"
              (!storedAt st1 962 && !recordsChildAt st1 carveUt 962 &&
                waiterOrphaned st1 960 961 && waiterOrphaned st1 964 965 &&
                (st1.getTcb? ⟨960⟩).map (·.schedContextBinding) == some .unbound &&
                (st1.getSchedContext? ⟨963⟩).map (fun sc => sc.scReply == some ⟨961⟩ &&
                  sc.boundThreadCode == 0) == some true &&
                (replyAt st1 961).map (·.next == some (.head ⟨963⟩)) == some true)
            -- The lender's reply, heading the context no thread holds, then
            -- goes: seL4-MCS's `reply_remove` pops it (`reply_pop`: the context
            -- to the lender, which holds none) and `reply_unlink` ends the
            -- lender's call, and the retire takes the reply.
            match runAll st1 [decodeDelete 11] with
            | .error e => assertBool s!"deleting the orphaned lender's reply succeeds (got {repr e})" false
            | .ok st2 =>
              assertBool "deleting an orphaned caller's head reply pops the unheld context back to it, ends its call and retires the reply"
                (!storedAt st2 961 &&
                  (st2.getTcb? ⟨960⟩).map (fun t => t.schedContextBinding == .bound ⟨963⟩ &&
                    t.threadState == .Inactive && t.replyObjectCode == 0) == some true &&
                  (st2.getSchedContext? ⟨963⟩).map (fun sc => sc.scReply.isNone &&
                    sc.boundThreadCode == 961) == some true &&
                  waiterOrphaned st2 964 965)
  -- A server holding no loan, with two waiters: its delete orphans both.
  match runAll carveScenario
      [decodeCarve slotUtRetype tcbTag 960 11,
       decodeCarve slotUtRetype replyTag 961 12,
       decodeCarve slotUtRetype tcbTag 962 13,
       decodeCarve slotUtRetype tcbTag 963 14,
       decodeCarve slotUtRetype replyTag 964 15] with
  | .error e => assertBool s!"carving two callers, their replies and a server succeeds (got {repr e})" false
  | .ok st0 =>
    match stageWaitersOn st0 ⟨962⟩ [(960, 961), (963, 964)] with
    | none => assertBool "staging both callers on the carved server succeeds" false
    | some st => do
      assertBool "setup: the server holds no loan and has two waiters"
        ((st.getTcb? ⟨962⟩).map (fun t => t.schedContextBinding == .unbound &&
          t.replyWaitersCount == 2) == some true)
      match runAll st [decodeDelete 13] with
      | .error e => assertBool s!"deleting the server's last capability succeeds (got {repr e})" false
      | .ok st1 =>
        assertBool "deleting a server with two waiters orphans both and retires the server, each reply still naming its caller"
          (!storedAt st1 962 && !recordsChildAt st1 carveUt 962 &&
            waiterOrphaned st1 960 961 && waiterOrphaned st1 963 964)

/-- The reply at `oid` rewritten by `f`, through the store. -/
private def restageReply (st : SystemState) (oid : Nat) (f : SeLe4n.Kernel.Reply → SeLe4n.Kernel.Reply) :
    Option SystemState :=
  match replyAt st oid with
  | none => none
  | some r =>
    match SeLe4n.Model.storeObject (SeLe4n.ObjId.ofNat oid) (.reply (f r)) st with
    | .ok ((), st1) => some st1
    | .error _ => none

/-- A two-reply stack whose context is deleted, then its old head's last
capability: the head's removal clears the frame below's upward link (seL4's
`reply_remove`: `prev->replyNext = 0`), so nothing names the consumed reply
and it is retired. -/
private def runContextlessStackChecks : IO Unit := do
  IO.println "-- §5o a contextless stack's top reply is retired on its final delete (WS-ZA ZA5.4 part 25)"
  match runAll carveScenario
      [decodeCarve slotUtRetype tcbTag 960 11,
       decodeCarve slotUtRetype replyTag 961 12,
       decodeCarve slotUtRetype schedContextTag 963 13,
       decodeCarve slotUtRetype tcbTag 964 14,
       decodeCarve slotUtRetype replyTag 965 15] with
  | .error e => assertBool s!"carving two callers, two replies and a context succeeds (got {repr e})" false
  | .ok st0 =>
    let staged : Option SystemState := do
      let s1 ← stageCallerOn st0 960 0 961 none
      let s2 ← stageCallerOn s1 964 0 965 none
      let s3 ← restageReply s2 961 fun r => { r with next := some (.frame ⟨965⟩) }
      let s4 ← restageReply s3 965 fun r => { r with prev := some ⟨961⟩, next := some (.head ⟨963⟩) }
      pure (s4.updateSchedContext ⟨963⟩ fun sc => { sc with scReply := some ⟨965⟩ })
    match staged with
    | none => assertBool "staging the two-reply stack succeeds" false
    | some st =>
      match runAll st [decodeDelete 13] with
      | .error e => assertBool s!"deleting the stack's context succeeds (got {repr e})" false
      | .ok stU =>
        assertBool "setup: the context is retired and the old head links up to nothing"
          (!storedAt stU 963 && (replyAt stU 965).map (·.next.isNone) == some true &&
            (replyAt stU 961).map (·.next == some (.frame ⟨965⟩)) == some true)
        match runAll stU [decodeDelete 15] with
        | .error e => assertBool s!"deleting the old head's last capability succeeds (got {repr e})" false
        | .ok st1 =>
          assertBool "deleting a contextless stack top's last capability ends its caller"
            (waiterEnded st1 964)
          assertBool "the frame below the removed top links up to nothing and keeps its caller"
            ((replyAt st1 961).map (fun r => r.next.isNone && r.callerCode == 961) == some true)
          assertBool "deleting a contextless stack top's last capability retires it"
            (!storedAt st1 965 && !recordsChildAt st1 carveUt 965)

/-- A three-reply stack whose middle reply loses its last capability: the
removal severs it out (the frame above and the frame below each lose their link
to it, as seL4-MCS's `reply_remove` writes), and the removed reply is retired.
With `runContextlessStackChecks` this runs both writing arms of the compiled
removal (`cutReplyFrameStoresInPlace`, `severReplyFrameBelowStoresInPlace`)
through the final delete's `@[csimp]` form. -/
private def runMiddleReplyFinaliseChecks : IO Unit := do
  IO.println "-- §5o a reply stack's middle reply is severed out and retired on its final delete (WS-ZA ZA5.4 part 25)"
  match runAll carveScenario
      [decodeCarve slotUtRetype tcbTag 960 11,
       decodeCarve slotUtRetype replyTag 961 12,
       decodeCarve slotUtRetype schedContextTag 963 13,
       decodeCarve slotUtRetype tcbTag 964 14,
       decodeCarve slotUtRetype replyTag 965 15,
       decodeCarve slotUtRetype tcbTag 966 9,
       decodeCarve slotUtRetype replyTag 967 10] with
  | .error e => assertBool s!"carving three callers, three replies and a context succeeds (got {repr e})" false
  | .ok st0 =>
    let staged : Option SystemState := do
      let s1 ← stageCallerOn st0 960 0 961 none
      let s2 ← stageCallerOn s1 964 0 965 none
      let s3 ← stageCallerOn s2 966 0 967 none
      let s4 ← restageReply s3 961 fun r => { r with next := some (.frame ⟨965⟩) }
      let s5 ← restageReply s4 965 fun r =>
        { r with prev := some ⟨961⟩, next := some (.frame ⟨967⟩) }
      let s6 ← restageReply s5 967 fun r => { r with prev := some ⟨965⟩, next := some (.head ⟨963⟩) }
      pure (s6.updateSchedContext ⟨963⟩ fun sc => { sc with scReply := some ⟨967⟩ })
    match staged with
    | none => assertBool "staging the three-reply stack succeeds" false
    | some st =>
      match runAll st [decodeDelete 15] with
      | .error e => assertBool s!"deleting the middle reply's last capability succeeds (got {repr e})" false
      | .ok st1 =>
        assertBool "deleting a middle reply's last capability ends its caller"
          (waiterEnded st1 964)
        -- WS-ZA ZA6.33: seL4-MCS's `reply_remove` breaks the stack at a middle
        -- reply: the frame below loses its `next`, the frame above its `prev`.
        assertBool "the frames either side of the removed reply are severed from it"
          ((replyAt st1 961).map (·.next == none) == some true &&
            (replyAt st1 967).map (fun r => r.prev == none &&
              r.next == some (.head ⟨963⟩)) == some true)
        assertBool "deleting a middle reply's last capability retires it"
          (!storedAt st1 965 && !recordsChildAt st1 carveUt 965)

-- =====================================================================

-- ============================================================================
-- §5p  WS-ZA ZA5.4 part 26 — the zombie loop empties what a final delete
-- destroys
-- ============================================================================

/-- Does the owner's root hold a capability at `slot`? -/
private def ownSlotHolds (st : SystemState) (slot : Nat) : Bool :=
  (SystemState.lookupSlotCap st { cnode := carveCn, slot := SeLe4n.Slot.ofNat slot }).isSome

private def runZombieDeleteChecks : IO Unit := do
  IO.println "-- §5p a final delete empties a populated CNode and a thread's spaces (WS-ZA ZA5.4 part 26)"
  -- A carved CNode holding a notification's only capability: the CNode's last
  -- capability's delete deletes the notification's slot first (the
  -- notification is retired), then retires the emptied CNode.
  match runAll carveScenario
      [decodeCarve slotUtRetype (cnodeTagOfRadix 2) 970 12,
       decodeCarveAt slotUtRetype notificationTag 971 12 4 0] with
  | .error e => assertBool s!"carving a CNode and a notification into it succeeds (got {repr e})" false
  | .ok st => do
    assertBool "setup: the carved CNode holds the notification's capability"
      (storedAt st 970 && storedAt st 971 &&
        (SystemState.lookupSlotCap st { cnode := SeLe4n.ObjId.ofNat 970, slot := SeLe4n.Slot.ofNat 0 }).isSome)
    -- The notification carries declassification provenance in its taint
    -- words, which its retire removes with it, so a later carve at its id
    -- inherits none.
    let ep := SeLe4n.ObjId.ofNat 971
    let tainted : SystemState :=
      st.mapObjectAt ep (·.withTaintWords (SeLe4n.Kernel.DeclassificationTaint.singleton 3).toWords)
    assertBool "setup: the notification carries a declassification tag"
      ((tainted.declassificationTaint ep).contains 3)
    match runAll tainted [decodeDelete 12] with
    | .error e => assertBool s!"deleting the populated CNode's last capability succeeds (got {repr e})" false
    | .ok st1 => do
      assertBool "deleting a populated CNode's last capability retires the notification it held and the CNode"
        (!storedAt st1 970 && !storedAt st1 971 && !recordsChildAt st1 carveUt 970 &&
          !recordsChildAt st1 carveUt 971 && !ownSlotHolds st1 12)
      assertBool "the retire removes the notification's declassification provenance"
        (!(st1.declassificationTaint ep).contains 3)
      -- The carve's reset removes no id, so it owes no clear; the id the
      -- retire freed is carved again with no tag.
      let stR := st1
      do
        assertBool "the next carve resets the emptied untyped"
          (carveResets stR slotUtRetype)
        match runAll stR [decodeCarve slotUtRetype notificationTag 971 12] with
        | .error e => assertBool s!"carving the notification's id again after the reset succeeds (got {repr e})" false
        | .ok st2 =>
          assertBool "a notification carved at the retired id inherits no tag"
            (storedAt st2 971 && !(st2.declassificationTaint ep).contains 3)
  -- A carved thread holding the last capability to a carved CNode, its CSpace
  -- root: the thread's last capability's delete finalises it, then deletes its
  -- space slots, which retires the CNode; the boot VSpace root, named by
  -- another slot, stays.
  match runAll carveScenario
      [decodeCarve slotUtRetype tcbTag 960 12,
       decodeCarve slotUtRetype (cnodeTagOfRadix 2) 970 13,
       decodeSetSpace 12 13 slotOwnVsp,
       decodeDelete 13] with
  | .error e => assertBool s!"carving a thread and a CNode, setting its spaces and deleting the CNode's other capability succeeds (got {repr e})" false
  | .ok st => do
    assertBool "setup: the thread's CSpace slot holds the carved CNode's last capability"
      (storedAt st 970 && !ownSlotHolds st 13 &&
        ((st.getTcb? ⟨960⟩).map (·.spaceCells[0]!.isSome) == some true))
    match runAll st [decodeDelete 12] with
    | .error e => assertBool s!"deleting the spaced thread's last capability succeeds (got {repr e})" false
    | .ok st1 =>
      assertBool "deleting a thread holding its spaces retires the thread and the CNode only it held, and keeps the boot root"
        (!storedAt st1 960 && !storedAt st1 970 && !recordsChildAt st1 carveUt 960 &&
          !recordsChildAt st1 carveUt 970 && storedAt st1 carveVsp.toNat)
  -- The self-delete end to end: a carved thread given the owner's spaces,
  -- current on the executing core, deletes its own last capability through
  -- the syscall.  The finalisation vacates the core and flags it; the loop
  -- deletes the thread's space slots (copies, so nothing they name is
  -- retired), and the thread is retired.
  match runAll carveScenario
      [decodeCarve slotUtRetype tcbTag 960 12,
       decodeSetSpace 12 slotOwnCnGrant slotOwnVsp] with
  | .error e => assertBool s!"carving a thread and giving it the owner's spaces succeeds (got {repr e})" false
  | .ok st0 =>
    let tid : SeLe4n.ThreadId := ⟨960⟩
    let c0 := Concurrency.bootCoreId
    -- The copied root capability carries no guard (the fixture's CNode holds
    -- unguarded capabilities), so the thread is given seL4's root convention
    -- here: a 60-bit zero guard over the 4-bit radix (WS-SX SX2).
    let running := st0.updateTcb tid fun t =>
      { TCB.withGuardedCSpaceRoot t carveCn 60 with threadState := .Ready }
    let own : SystemState :=
      { running with scheduler := running.scheduler.setCurrentOnCore c0 (some tid) }
    match dispatchSyscallAsCurrent (decodeDelete 12) tid c0 own with
    | .error e => assertBool s!"the executing thread's delete of its own last capability succeeds (got {repr e})" false
    | .ok ((), st1) =>
      assertBool "a thread deleting its own last capability is retired, its core vacated and flagged, the spaces it named kept"
        (!storedAt st1 960 && !recordsChildAt st1 carveUt 960 &&
          st1.scheduler.currentOnCore c0 == none && st1.scheduler.reschedulePendingOnCore c0 &&
          storedAt st1 carveCn.toNat && storedAt st1 carveVsp.toNat)

def runVSpaceCapabilityBindingChecks : IO Unit := do
  IO.println "===================================================="
  IO.println "VSpace capability-binding suite (PR #845 review, P1)"
  IO.println "===================================================="
  runPredicateChecks
  runUnmapBindingChecks
  runUnifyBindingChecks
  runMapBindingChecks
  runAlignmentChecks
  runFrameCapabilityChecks
  runCarveChecks
  runUntypedCopyChecks
  runRevokeThenCarveChecks
  runRetypeResetChecks
  runChildUntypedChecks
  runCarvedRootChecks
  runSetSpaceChecks
  runPageTableChecks
  runAsidPoolAssignChecks
  runUnassignedRootChecks
  runAsidControlMakePoolChecks
  runAsidPoolDeleteChecks
  runPhysicalWriteChecks
  runFrameFinaliseChecks
  runFinalDeleteRetireChecks
  runPassiveRetireChecks
  runThreadFinaliseChecks
  runReplyFinaliseChecks
  runReplyWaiterFinaliseChecks
  runContextlessStackChecks
  runMiddleReplyFinaliseChecks
  runZombieDeleteChecks
  runAuthorizedChecks
  IO.println "===================================================="
  IO.println "All VSpace capability-binding checks PASS."

end SeLe4n.Testing.VSpaceCapabilityBinding

def main : IO Unit :=
  SeLe4n.Testing.VSpaceCapabilityBinding.runVSpaceCapabilityBindingChecks
