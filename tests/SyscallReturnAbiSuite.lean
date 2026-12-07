-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Testing.DispatchEntryCalls
import SeLe4n.Platform.FFI
import SeLe4n.Kernel.SchedLockBracket
import SeLe4n.Kernel.SyscallDispatchEntry
import SeLe4n.Kernel.Scheduler.Operations.ResumeDelivery
import SeLe4n.Testing.StateBuilder
import SeLe4n.Testing.Helpers

/-!
# Syscall return ABI suite (WS-RA)

## RA.E.1 — the observable-failure witness, INVERTED at the flip

This suite landed before any of WS-RA's implementation, asserting the
defect (plan §1.2) as pre-migration witnesses: `syscallDispatchFromAbi`
ended with `encodeOk (readReturnValue st' tid)`, nothing wrote `gpr ⟨0⟩`,
and userspace's `decode_response` read `regs[0] != 0` as the error
discriminant — so a successful syscall's capability pointer decoded as a
`KernelError`, and the signal-before-wait badge round trip provably lost
the badge (SM9.C.0).

**The flip inverted every one of those assertions in the same commit that
changed the behaviour** — this file's history is the workstream's witness
that it fixed something observable.  What the same scenarios now assert:

* §4 — a successful `Unit` syscall returns the **zero frame** (`x0 = 0`,
  success label), which userspace decodes as a value, whatever the
  capability pointer was.
* §5 — the signal-before-wait badge round trip **delivers**: the wait's
  outcome carries the badge in `x0`, and `badge()` (which now reads `x0`)
  hands back exactly the signalled value.
* §6 — the bit-63 aliasing is structurally gone: two badges differing
  only at bit 63 produce two distinct frames, and the full-width badge
  survives the round trip.  The retired hazard stays on the record as
  `Architecture.bit63Encoding_not_injective_on_badges`.
* §7 — the blocked outcome: `.notificationWait` with no pending badge
  blocks the caller, and the boundary hands back `.blocks` — no frame
  exists for the caller (plan §3.5; delivery is the SM10.1 context
  restore's).

§2's decoder is a byte-faithful Lean mirror of the **new**
`rust/sele4n-abi/src/decode.rs` (the `AbiRoundtripSuite`
simulate-the-Rust-side idiom, in the return direction), so these round
trips exercise the same layout rules the real userspace decoder applies.

Plan: WS-RA §1.2, RA.E.1, RA.E.2.
-/

namespace SeLe4n.Testing.SyscallReturnAbi

open SeLe4n
open SeLe4n.Model
open SeLe4n.Kernel
open SeLe4n.Platform.FFI

-- ============================================================================
-- §1  Surface anchors — the convention's seam
-- ============================================================================

#check @SeLe4n.Platform.FFI.syscallDispatchFromAbi
#check @SeLe4n.Platform.FFI.syscallReturnOutcome
#check @SeLe4n.Platform.FFI.readReturnValue
#check @SeLe4n.Platform.FFI.readReturnValue_eq_readReturnFrame_x0
#check @SeLe4n.Kernel.Architecture.SyscallOutcome
#check @SeLe4n.Kernel.Architecture.errorFrame
#check @SeLe4n.Kernel.Architecture.errorLabel_never_zero
#check @SeLe4n.Kernel.Architecture.writeReturnFrameToTcb
#check @SeLe4n.Kernel.Architecture.readReturnFrame_writeReturnFrame
#check @SeLe4n.Kernel.Architecture.bit63Encoding_not_injective_on_badges
-- RA.B.5b — the blocked-waiter staging seam
#check @SeLe4n.Kernel.Architecture.stageWokenDelivery
#check @SeLe4n.Kernel.Architecture.blockedReturn_staged_in_waiter_frame
-- PR #866 round-2 — the transfer-honesty surface (installed, never requested)
#check @SeLe4n.Model.CapTransferSummary.capInfo
#check @SeLe4n.Kernel.Architecture.returnMessageInfo_extraCaps_le_capInfo
#check @SeLe4n.Kernel.Architecture.returnMessageInfo_extraCaps_zero
-- RA.B.8 — the per-arm shape-coherence family (over the live dispatch arms)
#check @SeLe4n.Kernel.dispatchArm_notificationWait_matches_returnShape
#check @SeLe4n.Kernel.dispatchArm_serviceQuery_matches_returnShape
#check @SeLe4n.Kernel.dispatchArm_receive_matches_returnShape
#check @SeLe4n.Kernel.dispatchArm_replyRecv_matches_returnShape
#check @SeLe4n.Kernel.dispatchArm_replyRecv_signal_matches_returnShape
#check @SeLe4n.Kernel.dispatchArm_call_frame_delivered_by_reply

private def assertBool (label : String) (b : Bool) : IO Unit :=
  if b then IO.println s!"  PASS: {label}"
  else throw (IO.userError s!"  FAIL: {label}")

-- ============================================================================
-- §2  Byte-faithful mirror of the NEW `decode.rs::decode_response`
-- ============================================================================

/-- What the post-flip Rust userspace decoder concludes from the post-trap
register file.  Mirrors the WS-RA `decode_response` exactly:

* `x1` must decode as a well-formed `MessageInfo` (fail-closed
  `InvalidMessageInfo` otherwise — the RA.C.7 width guard);
* a label below `errorLabelBase` → a delivery: `x0` is the full-width
  value, `regs[2..5]` the message registers, and the label is the delivered
  message's own (`0` on every kernel path but a fault delivery — ABI v3,
  WS-RR RR4);
* a label at or above `errorLabelBase` → `KernelError` discriminant
  `label - errorLabelBase`, unknown discriminants collapsing to an error
  either way. -/
inductive RustDecoded where
  | err (disc : Nat)
  | errUndecodableX1
  | ok (x0 : UInt64) (msgRegs : Array UInt64)
  deriving Repr, DecidableEq

private def rustDecodeResponse (regs : Array UInt64) : RustDecoded :=
  match MessageInfo.decode regs[1]!.toNat with
  | none => .errUndecodableX1
  | some mi =>
      if Kernel.Architecture.errorLabelBase ≤ mi.label then
        .err (mi.label - Kernel.Architecture.errorLabelBase)
      else .ok regs[0]! #[regs[2]!, regs[3]!, regs[4]!, regs[5]!]

/-- The post-trap register file after the WS-RA writeback: the trap layer
restores the full six-register frame for a `returns` outcome (`trap.rs`'s
`set_return_frame`). -/
private def postTrapRegs (f : Kernel.Architecture.SyscallReturnFrame) :
    Array UInt64 :=
  #[f.x0, f.x1, f.x2, f.x3, f.x4, f.x5]

-- ============================================================================
-- §3  Fixture — a state on which the live checked dispatch path SUCCEEDS
-- ============================================================================

private def callerTid : SeLe4n.ThreadId := ⟨900⟩
private def callerCn  : SeLe4n.ObjId    := ⟨901⟩
private def callerVsp : SeLe4n.ObjId    := ⟨902⟩
private def ntfnId    : SeLe4n.ObjId    := ⟨903⟩

/-- The capability pointer — **deliberately nonzero**: under the retired
convention a successful syscall handed this value back as its "return"
and userspace decoded it as a `KernelError`.  Slot 5 of a depth-4 /
radix-4 / guard-0 CNode resolves from CPtr 5. -/
private def capPtrValue : Nat := 5

private def signalledBadge : Nat := 42

/-- A word the signaller writes to its first message register, which must
never reach the notification: a signal's badge is the capability's
(`Capability.signalBadge`, seL4's `capNtfnBadge`). -/
private def forgedBadge : Nat := 0x99

/-- The notification capability, minted with `signalledBadge`: a signal through
it ORs exactly that word in, whatever the caller's registers hold. -/
private def ntfnCap : Capability :=
  { target := .object ntfnId,
    rights := AccessRightSet.ofList [.read, .write],
    badgeWord := Badge.ofNatMasked signalledBadge, badged := true }

/-- Every entity the fixture uses is labelled `kernelTrusted`, so every flow
gate on the dispatch path is reflexively satisfied and the ABI shape is what the
scenario isolates.

**WS-RR RR5.4**: this was a *constant* function — one label for the whole id
space — chosen because it differed from `publicLabel` at the three sentinel ids
the old guard probed.  A one-label labelling separates nothing, and the guard now
refuses it.  `uniformFixtureLabelingContext` gives the fixture the uniformity it
wants over every id it allocates, with the declared (and verified) second domain
living above `harnessSeparationBoundary`, so the labelling meets the same
obligation a deployment does. -/
private def trustedLabeling : LabelingContext :=
  SeLe4n.Kernel.uniformFixtureLabelingContext
    SecurityLabel.kernelTrusted SecurityLabel.publicLabel (by decide)

private def witnessState : SystemState :=
  BootstrapBuilder.empty
    |>.withObject callerVsp (.vspaceRoot { asid := SeLe4n.ASID.ofNat 7, mappings := {} })
    |>.withObject callerCn (.cnode
        (SeLe4n.Model.CNode.ofSlots 4 (SeLe4n.UniqueSlotMap.ofListWF
            [(SeLe4n.Slot.ofNat capPtrValue, ntfnCap)])))
    |>.withObject ntfnId (.notification
        { state := .idle, 
          hasPendingBadge := false, pendingWord := SeLe4n.Badge.zero, boundTCBCode := 0 })
    |>.withObject callerTid.toObjId (.tcb
        { tid := callerTid, priority := ⟨40⟩, domain := ⟨0⟩,
          spaceCells := SeLe4n.Model.TCB.spaceCellsOf callerCn callerVsp,
          ipcBuffer := SeLe4n.VAddr.ofNat 4096,
          threadState := .Running })
    |>.withRunnable [callerTid]
    |>.withCurrent (some callerTid)
    |>.build

/-- Drive the full FFI dispatch seam exactly as the export does: caller
resolved via `currentOnCore`, args staged by `writeFfiRegistersToTcb`, the
checked entry, and the WS-RA outcome exit (`syscallReturnOutcome`). -/
private def dispatchFromAbi (sid : SyscallId) (msgInfoRaw : UInt64)
    (x2 : UInt64) (st : SystemState) :
    Except KernelError (Kernel.Architecture.SyscallOutcome × SystemState) :=
  SeLe4n.Testing.dispatchOperationFromAbi trustedLabeling
    SeLe4n.Kernel.Concurrency.bootCoreId
    sid
    capPtrValue.toUInt64 msgInfoRaw x2 0 0 0
    0 0 0 0 0 st

-- ============================================================================
-- §3b  Two-thread fixture — the RA.B.5b blocked orderings (wait-before-signal,
--       blocked receiver, blocked sender, reply delivery)
-- ============================================================================

private def peerTid  : SeLe4n.ThreadId := ⟨904⟩
private def epId     : SeLe4n.ObjId    := ⟨905⟩
private def replyRid : SeLe4n.ReplyId  := ⟨906⟩

private def epCapPtr    : Nat := 6
private def replyCapPtr : Nat := 7
private def epBadgeVal  : Nat := 9
private def replyBadgeVal : Nat := 3

private def epCap : Capability :=
  { target := .object epId,
    rights := AccessRightSet.ofList [.read, .write, .grant],
    badgeWord := (Badge.ofNatMasked epBadgeVal), badged := true }

private def replyCapability : Capability :=
  { target := .replyCap replyRid,
    rights := AccessRightSet.ofList [.read, .write, .grant],
    badgeWord := (Badge.ofNatMasked replyBadgeVal), badged := true }

private def selfTcbCapPtr : Nat := 8

/-- A capability to the caller's own TCB — the 9g self-suspend witness: a
self-`.tcbSuspend` deschedules the caller without IPC-blocking it, and, as
seL4's `handleInvocation` answers only a caller left `Restart`, the caller
is answered nothing (`.blocks`). -/
private def selfTcbCap : Capability :=
  { target := .object callerTid.toObjId,
    rights := AccessRightSet.ofList [.read, .write] }

private def epCapNoGrantPtr : Nat := 9
private def payloadCapPtr   : Nat := 10

/-- The same endpoint WITHOUT `.grant` — the 9h honesty witness's send cap:
a transfer through it is grant-denied while the message itself delivers. -/
private def epCapNoGrant : Capability :=
  { target := .object epId,
    rights := AccessRightSet.ofList [.read, .write],
    badgeWord := (Badge.ofNatMasked epBadgeVal), badged := true }

/-- The capability the 9h send carries as its ONE extra cap — a read cap on
the notification object (distinctive and harmless), resolved from the
sender's CSpace at `payloadCapPtr`. -/
private def payloadCapability : Capability :=
  { target := .object ntfnId,
    rights := AccessRightSet.ofList [.read] }

/-- The notification minted three more ways, for the badge-from-capability
witnesses (§9s): with the declassified badge, with badge `0x1`, and unbadged
(with a stale word in `badgeWord` that the clear `badged` flag must hide). -/
private def declassCapPtr : Nat := 11
private def badgeOneCapPtr : Nat := 12
private def unbadgedCapPtr : Nat := 13

/-- The audit-trail capability the declassifying signal invokes (WS-SX SX6.7:
the notification it signals is its extra capability 0, `declassCapPtr`). -/
private def declassAuditCapPtr : Nat := 14

/-- The service-registry capability the service query invokes (WS-SX SX6.7:
the endpoint it reads is its extra capability 0, `epCapPtr`).  Not slot 15:
`withReceiveSlot` installs the receive path's CNode capability there. -/
private def registryCapPtr : Nat := 4

private def ntfnCapWith (badgeWord : Nat) (badged : Bool) : Capability :=
  { target := .object ntfnId,
    rights := AccessRightSet.ofList [.read, .write],
    badgeWord := Badge.ofNatMasked badgeWord, badged }

private def core1 : SeLe4n.Kernel.Concurrency.CoreId := ⟨1, by decide⟩

/-- The shared CNode with all the capabilities (the §3 notification cap,
the endpoint and reply caps the blocked orderings need, and the 9h
transfer pair: the no-grant endpoint cap + the payload cap).  Slot 0 is
deliberately free — the receiver's receive path names it
(`capsSendScenario`), so the granted transfer installs there. -/
private def sharedCnOf (replyCap : Capability) : SeLe4n.Model.CNode :=
  (SeLe4n.Model.CNode.ofSlots 4 (SeLe4n.UniqueSlotMap.ofListWF
      [(SeLe4n.Slot.ofNat capPtrValue, ntfnCap),
       (SeLe4n.Slot.ofNat epCapPtr, epCap),
       (SeLe4n.Slot.ofNat replyCapPtr, replyCap),
       (SeLe4n.Slot.ofNat selfTcbCapPtr, selfTcbCap),
       (SeLe4n.Slot.ofNat epCapNoGrantPtr, epCapNoGrant),
       (SeLe4n.Slot.ofNat payloadCapPtr, payloadCapability),
       (SeLe4n.Slot.ofNat declassCapPtr, ntfnCapWith 0x5C true),
       (SeLe4n.Slot.ofNat badgeOneCapPtr, ntfnCapWith 0x1 true),
       (SeLe4n.Slot.ofNat unbadgedCapPtr, ntfnCapWith 0x7 false),
       (SeLe4n.Slot.ofNat declassAuditCapPtr,
        { target := .auditTrail CapTarget.authorityCode,
          rights := AccessRightSet.ofList [.read, .write] }),
       (SeLe4n.Slot.ofNat registryCapPtr, Capability.serviceRegistry)]))

private def sharedCn : SeLe4n.Model.CNode := sharedCnOf replyCapability

/-- Two threads on two cores: `callerTid` current on the boot core (the
thread that blocks), `peerTid` current on core 1 (the thread whose
syscall unblocks it) — so both legs run through the live per-core
dispatch with no scheduler surgery between them. -/
private def twoThreadState : SystemState :=
  let base := BootstrapBuilder.empty
    |>.withObject callerVsp (.vspaceRoot { asid := SeLe4n.ASID.ofNat 7, mappings := {} })
    |>.withObject callerCn (.cnode sharedCn)
    |>.withObject ntfnId (.notification
        { state := .idle, 
          hasPendingBadge := false, pendingWord := SeLe4n.Badge.zero, boundTCBCode := 0 })
    |>.withObject epId (.endpoint {})
    |>.withObject callerTid.toObjId (.tcb
        { tid := callerTid, priority := ⟨40⟩, domain := ⟨0⟩,
          spaceCells := SeLe4n.Model.TCB.spaceCellsOf callerCn callerVsp,
          ipcBuffer := SeLe4n.VAddr.ofNat 4096,
          threadState := .Running })
    |>.withObject peerTid.toObjId (.tcb
        { tid := peerTid, priority := ⟨40⟩, domain := ⟨0⟩,
          spaceCells := SeLe4n.Model.TCB.spaceCellsOf callerCn callerVsp,
          ipcBuffer := SeLe4n.VAddr.ofNat 8192,
          threadState := .Running })
    |>.withRunnable [callerTid]
    |>.withCurrent (some callerTid)
    |>.build
  { base with scheduler := base.scheduler.setCurrentOnCore core1 (some peerTid) }

/-- The reply-delivery fixture: `callerTid` already `.blockedOnReply` (a
completed `.call` rendezvous) linked to the reply object `peerTid` holds
the capability for — the state from which `.reply` / `.replyRecv` deliver
`.call`'s `.message` frame (§3.5: a call never returns at its own
boundary). -/
private def replyPendingStateOf (cn : SeLe4n.Model.CNode) : SystemState :=
  let base := BootstrapBuilder.empty
    |>.withObject callerVsp (.vspaceRoot { asid := SeLe4n.ASID.ofNat 7, mappings := {} })
    |>.withObject callerCn (.cnode cn)
    |>.withObject ntfnId (.notification
        { state := .idle, 
          hasPendingBadge := false, pendingWord := SeLe4n.Badge.zero, boundTCBCode := 0 })
    |>.withObject epId (.endpoint {})
    |>.withObject callerTid.toObjId (.tcb
        (TCB.setIpcState
        { tid := callerTid, priority := ⟨40⟩, domain := ⟨0⟩,
          spaceCells := SeLe4n.Model.TCB.spaceCellsOf callerCn callerVsp,
          ipcBuffer := SeLe4n.VAddr.ofNat 4096,
          threadState := .BlockedReply,
          replyObjectCode := SeLe4n.ReplyId.optCode (some replyRid) } (.blockedOnReply epId (some peerTid))))
    |>.withObject peerTid.toObjId (.tcb
        { tid := peerTid, priority := ⟨40⟩, domain := ⟨0⟩,
          spaceCells := SeLe4n.Model.TCB.spaceCellsOf callerCn callerVsp,
          ipcBuffer := SeLe4n.VAddr.ofNat 8192,
          threadState := .Running })
    |>.withObject replyRid.toObjId (.reply
        { replyId := replyRid, callerCode := SeLe4n.ThreadId.optCode (some callerTid) })
    |>.build
  { base with scheduler := base.scheduler.setCurrentOnCore core1 (some peerTid) }

private def replyPendingState : SystemState := replyPendingStateOf sharedCn

/-- The reply capability without the grant right: seL4's `doReplyTransfer`
transfers no capability through it. -/
private def replyCapabilityNoGrant : Capability :=
  { replyCapability with rights := AccessRightSet.ofList [.read, .write] }

/-- seL4's `Wait` on an endpoint: a receive naming no reply capability
(`handleRecv` with `canReply` false, so no reply register is looked up).  The
operation whose syscall is `Wait` is `.notificationWait`; on an endpoint
capability the kernel selects the receive (`receiveOperation`).  A `Recv`
names its reply capability in x6 and faults on an empty one. -/
private abbrev endpointWait : SyscallId := .notificationWait

/-- The `dispatchFromAbi` driver generalised to an executing core and the
full inline register window — the RA.B.5b scenarios interleave syscalls
from two cores. -/
private def dispatchFromAbiOn (core : SeLe4n.Kernel.Concurrency.CoreId)
    (sid : SyscallId) (msgInfoRaw : UInt64) (capPtr : UInt64)
    (x2 x3 x4 : UInt64) (st : SystemState) :
    Except KernelError (Kernel.Architecture.SyscallOutcome × SystemState) :=
  SeLe4n.Testing.dispatchOperationFromAbi trustedLabeling core
    sid capPtr msgInfoRaw x2 x3 x4 0
    0 0 0 0 0 st

/-- `dispatchFromAbiOn` for a reply-receive, its reply capability in the reply
register (x6, seL4-MCS `replyRegister`) and its message in x2-x3. -/
private def dispatchReplyRecvOn (core : SeLe4n.Kernel.Concurrency.CoreId)
    (msgInfoRaw : UInt64) (capPtr replyPtr : UInt64)
    (x2 x3 : UInt64) (st : SystemState) :
    Except KernelError (Kernel.Architecture.SyscallOutcome × SystemState) :=
  SeLe4n.Testing.dispatchOperationFromAbi trustedLabeling core
    .replyRecv capPtr msgInfoRaw x2 x3 0 0
    replyPtr 0 0 0 0 st

-- ============================================================================
-- §4  INVERTED witness A — a successful Unit syscall decodes as a VALUE
-- ============================================================================

/-- `.notificationSignal` issued with seL4's word `w` (its label in `x1`):
the seam alone, as `dispatchFromAbi` but naming the syscall. -/
private def dispatchSignalWith (w : Syscall) (msgInfoRaw x2 : UInt64) (st : SystemState) :
    Except KernelError (Kernel.Architecture.SyscallOutcome × SystemState) :=
  SeLe4n.Testing.dispatchFromAbi trustedLabeling SeLe4n.Kernel.Concurrency.bootCoreId
    w.number.toUInt32 capPtrValue.toUInt64
    (SyscallId.notificationSignal.msgInfoWithLabel msgInfoRaw) x2 0 0 0
    0 0 0 0 0 st

/-- `.notificationSignal` (a `Unit`-returning invocation) through the live
checked dispatch.  Pre-flip this returned the caller's capability pointer
(5), which the old decoder read as `KernelError` discriminant 5.  Now, issued
as a `Call` (seL4 signals and answers `replyFromKernel_success_empty`), the
boundary **constructs** `x0 = 0` and the success `x1` whatever the staged
registers hold (`frameForShape`'s constructed read) and passes `x2`-`x5`
through as the caller left them, and the decoder reads a value.  Issued as a
`Send` (seL4's `seL4_Signal`), the signal writes no register at all: the frame
is the caller's own registers. -/
private def runUnitReturnWitness : IO Unit := do
  IO.println "-- §4 inverted witness A: successful Unit syscall decodes as a value"
  -- MessageInfo {length := 1, extraCaps := 0, label := 0} encodes to 1;
  -- x2 carries the badge argument for the signal.
  let msgInfoRaw : UInt64 := 1
  match dispatchSignalWith .call msgInfoRaw forgedBadge.toUInt64 witnessState with
  | .error e =>
      assertBool s!"the signal dispatch reaches the FFI seam (got .error {reprStr e})" false
  | .ok (outcome, st') => do
      -- Control: the syscall genuinely succeeded — the badge landed.
      assertBool "control: the signal committed (pendingBadge = 42)"
        (match st'.getNotification? ntfnId with
          | some n => n.pendingBadge == some (Badge.ofNatMasked signalledBadge)
          | none => false)
      match outcome with
      | .blocks =>
          assertBool "a signal never blocks the signaller" false
      | .faulted =>
          assertBool "a signal on a resolved capability never faults the signaller" false
      | .resumes =>
          assertBool "a committed signal never takes the refused-resume path" false
      | .restarts =>
          assertBool "a committed signal never restarts" false
      | .returns frame => do
          assertBool "FLIPPED: a Call's Unit reply is x0 = 0 and x1 = 0, not the cap pointer"
            (frame.x0 == 0 && frame.x1 == 0 && frame.x0 != capPtrValue.toUInt64)
          assertBool "a Call's Unit reply leaves x2-x5 as the caller trapped them"
            (frame.x2 == forgedBadge.toUInt64 && frame.x3 == 0 && frame.x4 == 0 &&
              frame.x5 == 0)
          assertBool "FLIPPED: userspace decodes the success as a VALUE (0)"
            (rustDecodeResponse (postTrapRegs frame) == .ok 0 #[forgedBadge.toUInt64, 0, 0, 0])
  -- seL4's `Send` on a notification (`seL4_Signal`): no register written.
  match dispatchSignalWith .send msgInfoRaw forgedBadge.toUInt64 witnessState with
  | .error e =>
      assertBool s!"the sent signal reaches the FFI seam (got .error {reprStr e})" false
  | .ok (.returns frame, st') =>
      assertBool "a Send's signal hands back the caller's own registers, written by none"
        (frame.x0 == capPtrValue.toUInt64 &&
          frame.x1 == SyscallId.notificationSignal.msgInfoWithLabel msgInfoRaw &&
          frame.x2 == forgedBadge.toUInt64 && frame.x3 == 0 && frame.x4 == 0 && frame.x5 == 0 &&
          (match st'.getNotification? ntfnId with
            | some n => n.pendingBadge == some (Badge.ofNatMasked signalledBadge)
            | none => false))
  | .ok (_, _) => assertBool "a committed Send returns the caller's own registers" false
  -- seL4's `receiveSignal` on the now-active notification writes the badge
  -- register alone: a Wait issued with words in x2-x3 keeps them.
  match dispatchSignalWith .send msgInfoRaw forgedBadge.toUInt64 witnessState with
  | .ok (_, stS) =>
      match SeLe4n.Testing.dispatchOperationFromAbi trustedLabeling
          SeLe4n.Kernel.Concurrency.bootCoreId SyscallId.notificationWait
          capPtrValue.toUInt64 0 0x77 0x78 0 0 0 0 0 0 0 stS with
      | .ok (.returns frame, _) =>
          assertBool "a consuming Wait writes x0 (the badge) and leaves x1-x5 as trapped"
            (frame.x0 == signalledBadge.toUInt64 &&
              frame.x1 == SyscallId.notificationWait.msgInfoWithLabel 0 &&
              frame.x2 == 0x77 && frame.x3 == 0x78 && frame.x4 == 0 && frame.x5 == 0)
      | _ => assertBool "a Wait on an active notification returns a frame" false
  | _ => assertBool "the sent signal reaches the FFI seam" false

-- ============================================================================
-- §5  INVERTED witness B — signal-before-wait DELIVERS the badge (SM9.C.0)
-- ============================================================================

/-- The ordinary badge round trip: signal 42, then `.notificationWait`.
Pre-flip the badge was consumed and delivered nowhere (the register file
provably nowhere contained 42, and `badge()` read the caller's own `x1`).
Now the wait's arm stages `badgeReturnFrame`, the boundary reads it
back, and `badge()` — reading `x0` — hands back exactly 42. -/
private def runBadgeDeliveryWitness : IO Unit := do
  IO.println "-- §5 inverted witness B: the signal-before-wait badge round trip DELIVERS"
  let msgInfoRaw : UInt64 := 1
  match dispatchFromAbi SyscallId.notificationSignal msgInfoRaw
      forgedBadge.toUInt64 witnessState with
  | .error e =>
      assertBool s!"the signal leg dispatches (got .error {reprStr e})" false
  | .ok (_, stSignalled) => do
      -- The wait leg: msgInfo {length := 0} encodes to 0.
      match dispatchFromAbi SyscallId.notificationWait 0 0 stSignalled with
      | .error e =>
          assertBool s!"the wait leg dispatches (got .error {reprStr e})" false
      | .ok (outcome, st') => do
          assertBool "control: the wait consumed the pending badge"
            (match st'.getNotification? ntfnId with
              | some n => n.pendingBadge == none
              | none => false)
          match outcome with
          | .blocks =>
              assertBool "a pending badge means the wait returns, not blocks" false
          | .faulted =>
              assertBool "a wait on a resolved capability never faults" false
          | .resumes =>
              assertBool "a committed wait never takes the refused-resume path" false
          | .restarts =>
              assertBool "a committed wait never restarts" false
          | .returns frame => do
              assertBool "FLIPPED: the wait's frame carries the badge in x0"
                (frame.x0 == signalledBadge.toUInt64)
              assertBool "FLIPPED: x1 is the success label (badge shape has no message)"
                (frame.x1 == 0)
              match rustDecodeResponse (postTrapRegs frame) with
              | .ok x0 _ =>
                  assertBool "FLIPPED: badge() reads x0 = 42 — delivered end to end"
                    (x0 == signalledBadge.toUInt64)
              | _ =>
                  assertBool "the delivered badge must decode as a success" false

-- ============================================================================
-- §6  INVERTED witness C — full-width badges survive; the aliasing is gone
-- ============================================================================

/-- A frame carrying a badge in `x0` and nothing else: the badge register a
consumed wait or a signal's wake writes, laid on an all-zero frame so the
decode reads the badge alone. -/
private def badgeOnlyFrame (b : Badge) : Kernel.Architecture.SyscallReturnFrame :=
  { x0 := b.word }

/-- Pre-flip `encodeOk` masked bit 63, collapsing distinct badges.  The
frame convention carries `x0` at full width: two badges differing only at
bit 63 produce two distinct frames, and the high badge survives the
decode round trip bit for bit.  The retired hazard stays on the record as
`Architecture.bit63Encoding_not_injective_on_badges`. -/
private def runFullWidthBadgeWitness : IO Unit := do
  IO.println "-- §6 inverted witness C: full-width badges survive, the bit-63 aliasing is gone"
  let lowBadge  : UInt64 := 0x42
  let highBadge : UInt64 := 0x8000000000000042
  assertBool "control: the two badge values are distinct"
    (lowBadge != highBadge)
  let lowFrame := badgeOnlyFrame (Badge.ofNatMasked lowBadge.toNat)
  let highFrame := badgeOnlyFrame (Badge.ofNatMasked highBadge.toNat)
  assertBool "FLIPPED: the two frames are distinct (no masking anywhere)"
    (lowFrame != highFrame)
  assertBool "FLIPPED: the high badge survives the decode round trip bit for bit"
    (rustDecodeResponse (postTrapRegs highFrame) == .ok highBadge #[0, 0, 0, 0])

-- ============================================================================
-- §7  The blocked outcome — no frame exists for a blocked caller
-- ============================================================================

/-- `.notificationWait` on an idle notification (no pending badge): the
caller blocks, and the boundary's outcome is `.blocks` — the badge does
not exist yet, no frame may be written for the caller, and the staged
frame is the unblocking transition's to write with delivery at the
SM10.1 context restore (plan §3.5). -/
private def runBlockedOutcomeWitness : IO Unit := do
  IO.println "-- §7 the blocked outcome: a wait with no pending badge blocks, no frame"
  match dispatchFromAbi SyscallId.notificationWait 0 0 witnessState with
  | .error e =>
      assertBool s!"the blocking wait dispatches (got .error {reprStr e})" false
  | .ok (outcome, st') => do
      assertBool "control: the caller is blocked on the notification"
        (match st'.objects[callerTid.toObjId]? with
          | some (.tcb tcb) => tcb.ipcState == .blockedOnNotification ntfnId
          | _ => false)
      assertBool "the outcome is .blocks — no frame exists for the caller"
        (outcome == .blocks)

-- ============================================================================
-- §7b  RA.B.5b pure scenarios (shared by the §9 assertions and the §8 fixture)
-- ============================================================================

/-- Read a thread's staged frame out of a scenario state. -/
private def stagedFrame (st : SystemState) (tid : SeLe4n.ThreadId) :
    Kernel.Architecture.SyscallReturnFrame :=
  Kernel.Architecture.readReturnFrame st tid

/-- 9a: wait-before-signal.  The caller blocks on the idle notification
(core 0); the peer signals badge 42 (core 1); the caller's staged frame is
the badge frame.  Returns (pre-signal staged x0, post-signal frame). -/
private def waitThenSignalScenario :
    Except KernelError (UInt64 × Kernel.Architecture.SyscallReturnFrame) := do
  let (out1, st1) ← dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
    SyscallId.notificationWait 0 capPtrValue.toUInt64 0 0 0 twoThreadState
  if out1 != .blocks then throw .illegalState
  let preStagedX0 := (stagedFrame st1 callerTid).x0
  let (_, st2) ← dispatchFromAbiOn core1
    SyscallId.notificationSignal 1 capPtrValue.toUInt64
    forgedBadge.toUInt64 0 0 st1
  pure (preStagedX0, stagedFrame st2 callerTid)

/-- §9s: the waiter blocks on the boot core, then the peer signals from core 1
through the capability at `sigCap`, writing `x2` to its first message register
and `len` as its message length.  Returns the waiter's staged frame and the
notification's pending word after a second, unwaited signal. -/
private def badgeFromCapScenario (sigCap : Nat) (len x2 : UInt64) :
    Except KernelError (Kernel.Architecture.SyscallReturnFrame × Option Badge) := do
  let (out1, st1) ← dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
    SyscallId.notificationWait 0 capPtrValue.toUInt64 0 0 0 twoThreadState
  if out1 != .blocks then throw .illegalState
  let (_, st2) ← dispatchFromAbiOn core1
    SyscallId.notificationSignal len sigCap.toUInt64 x2 0 0 st1
  let (_, st3) ← dispatchFromAbiOn core1
    SyscallId.notificationSignal len sigCap.toUInt64 x2 0 0 st2
  pure (stagedFrame st2 callerTid,
    (st3.getNotification? ntfnId).bind (·.pendingBadge))

/-- 9b: blocked receiver.  The caller blocks in `.receive` on the empty
endpoint (core 0); the peer sends `[7, 8]` under the badge-9 endpoint cap
(core 1); the caller's staged frame is the message frame. -/
private def receiveThenSendScenario :
    Except KernelError (Kernel.Architecture.SyscallReturnFrame) := do
  let (out1, st1) ← dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
    endpointWait 0 epCapPtr.toUInt64 0 0 0 twoThreadState
  if out1 != .blocks then throw .illegalState
  let (_, st2) ← dispatchFromAbiOn core1
    SyscallId.send 2 epCapPtr.toUInt64 7 8 0 st1
  pure (stagedFrame st2 callerTid)

/-- 9c: blocked plain sender.  The peer's send parks (no receiver, core 1);
the caller's `.receive` consumes it (core 0) — the caller's own outcome is
the message frame (the immediate half), and the completed **sender**'s
registers are the ones it trapped with: seL4's `receiveIPC` only sets the
woken sender `Running` and writes none of its registers.  Returns (the
pre-receive sender frame, the receive outcome, the post-receive sender
frame). -/
private def sendThenReceiveScenario :
    Except KernelError (Kernel.Architecture.SyscallReturnFrame ×
      Kernel.Architecture.SyscallOutcome × Kernel.Architecture.SyscallReturnFrame) := do
  let (out1, st1) ← dispatchFromAbiOn core1
    SyscallId.send 2 epCapPtr.toUInt64 7 8 0 twoThreadState
  if out1 != .blocks then throw .illegalState
  let preFrame := stagedFrame st1 peerTid
  let (out2, st2) ← dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
    endpointWait 0 epCapPtr.toUInt64 0 0 0 st1
  pure (preFrame, out2, stagedFrame st2 peerTid)

/-- 9c': a blocked caller the receive links to no reply.  The peer's `Call`
parks through a cap granting neither `Grant` nor `GrantReply` (core 1); the
caller's `Wait` (no reply object) takes it (core 0).  seL4's `receiveIPC`
delivers the message and leaves the caller `Inactive`: no reply link, no wake,
none of its registers written.  The take is the in-place no-link route
(`receiveCallNoLinkTakesInPlace`), so the scenario also returns that route's
guard read on the parked state.  Returns (the guard, the pre-receive caller
frame, the receive outcome, the post-receive caller frame, the post state). -/
private def callNoLinkThenReceiveScenario :
    Except KernelError (Bool × Kernel.Architecture.SyscallReturnFrame ×
      Kernel.Architecture.SyscallOutcome × Kernel.Architecture.SyscallReturnFrame ×
      SystemState) := do
  let (out1, st1) ← dispatchFromAbiOn core1
    SyscallId.call 2 epCapNoGrantPtr.toUInt64 7 8 0 twoThreadState
  if out1 != .blocks then throw .illegalState
  let guard := match st1.getTcb? peerTid with
    | some t => Kernel.receiveCallNoLinkTakesInPlace st1 epId callerTid peerTid t false
    | none => false
  let preFrame := stagedFrame st1 peerTid
  let (out2, st2) ← dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
    endpointWait 0 epCapPtr.toUInt64 0 0 0 st1
  pure (guard, preFrame, out2, stagedFrame st2 peerTid, st2)

/-- 9d: the reply delivery — `.call`'s `.message` frame.  The caller is
already `.blockedOnReply` linked to the reply object; the peer replies
`[21, 22]` through the badge-3 reply cap (core 1); the caller's staged
frame is the reply message frame.  Returns (the caller's post ipcState is
`.ready`, its staged frame). -/
private def replyDeliveryScenario :
    Except KernelError (Bool × Kernel.Architecture.SyscallReturnFrame) := do
  let (_, st1) ← dispatchFromAbiOn core1
    SyscallId.reply 2 replyCapPtr.toUInt64 21 22 0 replyPendingState
  let ready := match st1.getTcb? callerTid with
    | some tcb => tcb.ipcState == .ready
    | none => false
  pure (ready, stagedFrame st1 callerTid)

/-- 9d': the reply delivery writes only the message registers the reply's
length covers (seL4's `copyMRs`).  The caller trapped holding `0x44` in `x4` and
`0x55` in `x5`; the peer replies `[21, 22]` (length 2); the caller's staged
frame is the reply's badge, message info and two words, and `x4`/`x5` are still
the caller's own.  Returns the caller's staged frame. -/
private def replyKeepsUnwrittenScenario :
    Except KernelError Kernel.Architecture.SyscallReturnFrame := do
  let st0 := replyPendingState.updateTcb callerTid fun t =>
    { t with registerContext := { t.registerContext with x4 := 0x44, x5 := 0x55 } }
  let (_, st1) ← dispatchFromAbiOn core1
    SyscallId.reply 2 replyCapPtr.toUInt64 21 22 0 st0
  pure (stagedFrame st1 callerTid)

/-- 9i: a reply transfers capabilities as seL4's `doReplyTransfer`.  The peer
replies `[21, 22]` with ONE extra capability (`payloadCapPtr`, named in its IPC
buffer's `caps_or_badges[0]`) through the reply cap in `cn`; the caller's
buffer names slot 0 of its CNode as its receive slot when `withSlot`.  Returns
(the caller's staged frame, receive slot 0 occupied?). -/
private def replyCapsScenario (cn : SeLe4n.Model.CNode) (withSlot : Bool) :
    Except KernelError (Kernel.Architecture.SyscallReturnFrame × Bool) := do
  let st0 := replyPendingStateOf cn
  let st0 := if withSlot then SeLe4n.Testing.withReceiveSlot st0 callerTid ⟨0x7701⟩ 0 else st0
  let st0 := SeLe4n.Testing.withSenderCapAddrs st0 peerTid #[SeLe4n.CPtr.ofNat payloadCapPtr]
  let msgInfoRaw : UInt64 := (2 + (1 <<< 7) : Nat).toUInt64
  let (_, st1) ← dispatchFromAbiOn core1
    SyscallId.reply msgInfoRaw replyCapPtr.toUInt64 21 22 0 st0
  let slot0Occupied := match st1.objects[callerCn]? with
    | some (.cnode c) => ((c.lookup (SeLe4n.Slot.ofNat 0))).isSome
    | _ => false
  pure (stagedFrame st1 callerTid, slot0Occupied)

/-- 9e: `.replyRecv` — the compound arm's reply leg stages the previous
caller's frame through `endpointReplyRecvOnCore`'s own composition (a distinct call
site from 9d's `.reply` arm); the receive leg blocks the server (empty
endpoint), so the server's own outcome is `.blocks`. -/
private def replyRecvDeliveryScenario :
    Except KernelError (Kernel.Architecture.SyscallOutcome ×
      Kernel.Architecture.SyscallReturnFrame) := do
  let (out1, st1) ← dispatchReplyRecvOn core1 2 epCapPtr.toUInt64
    replyCapPtr.toUInt64 31 32 replyPendingState
  pure (out1, stagedFrame st1 callerTid)

/-- 9j: a reply-receive's reply leg transfers capabilities as seL4's
`doReplyTransfer` (gated on the reply capability's grant right, into the
answered caller's receive slot), after the donation pop and before the receive
leg.  The server replies `[31, 32]` (the reply capability in x6) with ONE extra
capability (`payloadCapPtr`, named in its IPC buffer's `caps_or_badges[0]`)
through the reply cap in `cn`; the caller's buffer names slot 0 of its CNode as
its receive slot when `withSlot`; the receive leg then blocks (empty endpoint).
Returns (the server's outcome, the caller's staged frame, receive slot 0
occupied?). -/
private def replyRecvCapsScenario (cn : SeLe4n.Model.CNode) (withSlot : Bool) :
    Except KernelError (Kernel.Architecture.SyscallOutcome ×
      Kernel.Architecture.SyscallReturnFrame × Bool) := do
  let st0 := replyPendingStateOf cn
  let st0 := if withSlot then SeLe4n.Testing.withReceiveSlot st0 callerTid ⟨0x7701⟩ 0 else st0
  let st0 := SeLe4n.Testing.withSenderCapAddrs st0 peerTid #[SeLe4n.CPtr.ofNat payloadCapPtr]
  let msgInfoRaw : UInt64 := (2 + (1 <<< 7) : Nat).toUInt64
  let (out1, st1) ← dispatchReplyRecvOn core1 msgInfoRaw epCapPtr.toUInt64
    replyCapPtr.toUInt64 31 32 st0
  let slot0Occupied := match st1.objects[callerCn]? with
    | some (.cnode c) => ((c.lookup (SeLe4n.Slot.ofNat 0))).isSome
    | _ => false
  pure (out1, stagedFrame st1 callerTid, slot0Occupied)

/-- 9f: `.serviceQuery` — the `.word` shape end to end (the one value
shape the blocked orderings do not exercise): a service registered on the
endpoint, invoked on the service-registry capability with the endpoint
capability as extra capability 0 (WS-SX SX6.7), its `ServiceId` staged
as the caller's return word and carried in the outcome frame — the answer
the pre-WS-RA arm computed and discarded. -/
-- A service's identity is its endpoint's (`ServiceRegistration.sid`).
private def queriedSid : Nat := epId.toNat

private def serviceQueryScenario :
    Except KernelError (Kernel.Architecture.SyscallOutcome × SystemState) := do
  let iface : InterfaceSpec :=
    { ifaceId := ⟨910⟩, methodCount := 1, maxMessageSize := 64,
      maxResponseSize := 64, requiresGrant := false }
  let ((), st1) ← Kernel.registerInterface iface twoThreadState
  let ((), st2) ← Kernel.registerService
    { iface := iface, endpointCap := epCap } st1
  let st2 := SeLe4n.Testing.withSenderCapAddrs st2 callerTid #[SeLe4n.CPtr.ofNat epCapPtr]
  dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
    SyscallId.serviceQuery
    (({ length := 0, extraCaps := 1, label := 0 } : MessageInfo).encode.toUInt64)
    registryCapPtr.toUInt64 0 0 0 st2

/-- 9f-send: the same query issued with `Send` rather than `Call`.  seL4 writes
an invocation's reply only on `Call` (`handleInvocation`'s `isCall`), so the
query runs and the caller's registers are left as it trapped them.  Returns the
caller's registers before and after. -/
private def serviceQuerySendScenario :
    Except KernelError (Kernel.Architecture.SyscallReturnFrame ×
      Kernel.Architecture.SyscallReturnFrame) := do
  let iface : InterfaceSpec :=
    { ifaceId := ⟨910⟩, methodCount := 1, maxMessageSize := 64,
      maxResponseSize := 64, requiresGrant := false }
  let ((), st1) ← Kernel.registerInterface iface twoThreadState
  let ((), st2) ← Kernel.registerService
    { iface := iface, endpointCap := epCap } st1
  let st2 := SeLe4n.Testing.withSenderCapAddrs st2 callerTid #[SeLe4n.CPtr.ofNat epCapPtr]
  let (_, st3) ← SeLe4n.Testing.dispatchFromAbi trustedLabeling
    SeLe4n.Kernel.Concurrency.bootCoreId Syscall.send.number.toUInt32
    registryCapPtr.toUInt64
    (SyscallId.serviceQuery.msgInfoWithLabel
      (({ length := 0, extraCaps := 1, label := 0 } : MessageInfo).encode.toUInt64))
    0x22 0x33 0x44 0x55 0 0 0 0 0 st2
  pure (stagedFrame st2 callerTid, stagedFrame st3 callerTid)

/-- 9f': `.serviceRegister` end to end (WS-SX SX6.7): invoked on the
service-registry capability, the endpoint it registers on extra capability 0,
the interface's four words in x2-x5 and the fifth (no grant) the IPC buffer's
overflow word, which reads zero.  Returns the dispatch's outcome and state. -/
private def serviceRegisterScenario :
    Except KernelError (Kernel.Architecture.SyscallOutcome × SystemState) := do
  let iface : InterfaceSpec :=
    { ifaceId := ⟨910⟩, methodCount := 1, maxMessageSize := 64,
      maxResponseSize := 64, requiresGrant := false }
  let ((), st1) ← Kernel.registerInterface iface twoThreadState
  let st1 := SeLe4n.Testing.withSenderCapAddrs st1 callerTid #[SeLe4n.CPtr.ofNat epCapPtr]
  SeLe4n.Testing.dispatchOperationFromAbi trustedLabeling SeLe4n.Kernel.Concurrency.bootCoreId
    SyscallId.serviceRegister registryCapPtr.toUInt64
    (({ length := 5, extraCaps := 1, label := 0 } : MessageInfo).encode.toUInt64)
    910 1 64 64 0 0 0 0 0 st1

/-- 9g: a **self**-`.tcbSuspend`: the caller deschedules itself but does not
IPC-block (`ipcState` stays `.ready`).  It is `Inactive`, so it is answered
nothing — seL4's `handleInvocation` writes the reply only to a caller left
`Restart` — and the core resumes the thread it runs next, never the caller. -/
private def selfSuspendScenario :
    Except KernelError (Kernel.Architecture.SyscallOutcome × SystemState) :=
  dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
    SyscallId.tcbSuspend 0 selfTcbCapPtr.toUInt64 0 0 0 twoThreadState

/-- 9g': a `Call` that **delivers and links no reply**: the boot-core thread
waits on the endpoint, then the peer calls it on core 1 through the capability
without Grant (seL4-MCS `sendIPC`: no `canGrant`/`canGrantReply`, so no reply
is pushed and the caller is set `Inactive`).  Returns (the peer's outcome, the
peer's frame before and after the call, the committed state). -/
private def callNoReplyDeliversScenario :
    Except KernelError (Kernel.Architecture.SyscallOutcome ×
      Kernel.Architecture.SyscallReturnFrame × Kernel.Architecture.SyscallReturnFrame ×
      SystemState) := do
  let (out1, st1) ← dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
    endpointWait 0 epCapPtr.toUInt64 0 0 0 twoThreadState
  if out1 != .blocks then throw .illegalState
  let preFrame := stagedFrame st1 peerTid
  let (out2, st2) ← dispatchFromAbiOn core1
    SyscallId.call 2 epCapNoGrantPtr.toUInt64 7 8 0 st1
  pure (out2, preFrame, stagedFrame st2 peerTid, st2)

/-- 9h: capability-transfer honesty (PR #866 round-2).  The caller blocks
in `.receive`; the peer sends body `[7]` plus ONE extra capability
(`payloadCapPtr`, resolved through the sender's own CSpace) under the
endpoint cap at `epPtr`.  The woken receiver's staged `x1` must report
the **installed** count — `0` when the transfer was grant-denied (however
many addresses the sender's frame names), `1` when it landed in the
receive slot.  Returns (staged frame, receive-slot-0 occupied?). -/
private def capsSendScenario (epPtr : Nat) :
    Except KernelError
      (Kernel.Architecture.SyscallReturnFrame × Bool) := do
  -- The receiver's IPC buffer names slot 0 of its CNode as its receive slot
  -- (seL4's `seL4_SetCapReceivePath`).
  let st0 := SeLe4n.Testing.withReceiveSlot twoThreadState callerTid ⟨0x7701⟩ 0
  let (out1, st1) ← dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
    endpointWait 0 epCapPtr.toUInt64 0 0 0 st0
  if out1 != .blocks then throw .illegalState
  -- msgInfo {length := 1, extraCaps := 1}: MR0 (x2) is the body word 7, and
  -- the extra-cap address is the sender's IPC buffer's `caps_or_badges[0]`
  -- (seL4's `lookupExtraCaps`, `senderExtraCapAddrs`).
  let msgInfoRaw : UInt64 := (1 + (1 <<< 7) : Nat).toUInt64
  let st1 := SeLe4n.Testing.withSenderCapAddrs st1 peerTid #[SeLe4n.CPtr.ofNat payloadCapPtr]
  let (_, st2) ← dispatchFromAbiOn core1
    SyscallId.send msgInfoRaw epPtr.toUInt64 7 0 0 st1
  let slot0Occupied := match st2.objects[callerCn]? with
    | some (.cnode c) => ((c.lookup (SeLe4n.Slot.ofNat 0))).isSome
    | _ => false
  pure (stagedFrame st2 callerTid, slot0Occupied)

-- ============================================================================
-- §10  WS-SM SM9.A.10 — the audit reads return their computed word, end to end
-- ============================================================================
--
-- The reason the audit accessors needed WS-RA to land first.  Before the return
-- frame existed, `dispatchWithCapChecked` was `Kernel Unit` and the boundary took
-- its success value from registers no transition wrote — so a reader would have
-- gated correctly, computed correctly, and handed the caller back its **own**
-- preloaded `x0` (the capability pointer).  These assertions drive the full FFI
-- seam and check the value that comes out is the value the kernel selected.

/-- The audit capability's CNode slot — distinct from the notification cap's, so
the caller holds both and the two are told apart by *target*. -/
private def auditCapPtr : Nat := 7

private def auditCap : Capability :=
  { target := .auditTrail CapTarget.authorityCode, rights := AccessRightSet.ofList [.read, .write] }

/-- A capability with every right, targeting an ordinary object — the shape every
thread holds to its own TCB.  The confused-deputy negative: it must be rejected
on the audit syscalls even though it carries `read` and `write`. -/
private def ordinaryCapPtr : Nat := 8

/-- PR #870 round 5: an ordinary-object capability with **no rights at all** —
wrong on both axes.  The ordering witness: before round 5 the full lookup's
rights gate answered this `.illegalAuthority` before the arm could inspect the
target; the target-first contract answers `.invalidCapability`, whatever the
rights. -/
private def rightlessCapPtr : Nat := 9

/-- PR #870 round 5: an audit-trail capability carrying only `.read` — right
kind, insufficient right for a drain.  The second gate's witness: the target
check passes, the ARM's rights check refuses `.illegalAuthority`. -/
private def readOnlyAuditCapPtr : Nat := 10

/-- The deployment that names an audit monitor.  `trustedLabeling` puts every
subject at `kernelTrusted`, which embeds to domain 3, so the caller dominates the
configured clearance and qualifies. -/
private def auditLabeling : LabelingContext :=
  { trustedLabeling with
    auditMonitorClearance := some (embedLegacyLabel SecurityLabel.kernelTrusted) }

/-- The same deployment with no monitor named — the fail-closed default. -/
private def auditUnconfiguredLabeling : LabelingContext := trustedLabeling

/-- Two recorded downgrades, well-formed at epoch 0. -/
private def auditTrailFixture : SeLe4n.Kernel.DeclassificationAuditLog :=
  [ { srcDomain := embedLegacyLabel SecurityLabel.kernelTrusted
      dstDomain := embedLegacyLabel SecurityLabel.publicLabel
      targetObject := ntfnId, authorizationBasis := .policyRule
      timestamp := 0, originatingCore := SeLe4n.Kernel.Concurrency.bootCoreId
      actor := { subject := callerTid, domain := embedLegacyLabel SecurityLabel.kernelTrusted }
      predecessorWords := {} }
  , { srcDomain := embedLegacyLabel SecurityLabel.kernelTrusted
      dstDomain := embedLegacyLabel SecurityLabel.publicLabel
      targetObject := callerVsp, authorizationBasis := .policyRule
      timestamp := 1, originatingCore := SeLe4n.Kernel.Concurrency.bootCoreId
      actor := { subject := callerTid,
                 domain := embedLegacyLabel SecurityLabel.kernelTrusted }
      predecessorWords := (SeLe4n.Kernel.DeclassificationTaint.singleton 0).toWords } ]

/-- `witnessState` with the audit capability minted, an ordinary all-rights
capability alongside it, and a two-entry trail already recorded. -/
private def auditWitnessState : SystemState :=
  { (BootstrapBuilder.empty
      |>.withObject callerVsp (.vspaceRoot { asid := SeLe4n.ASID.ofNat 7, mappings := {} })
      |>.withObject callerCn (.cnode
          (SeLe4n.Model.CNode.ofSlots 4 (SeLe4n.UniqueSlotMap.ofListWF
              [(SeLe4n.Slot.ofNat capPtrValue, ntfnCap),
               (SeLe4n.Slot.ofNat auditCapPtr, auditCap),
               (SeLe4n.Slot.ofNat ordinaryCapPtr,
                 { target := .object ntfnId,
                   rights := AccessRightSet.ofList AccessRight.all }),
               (SeLe4n.Slot.ofNat rightlessCapPtr,
                 { target := .object ntfnId,
                   rights := AccessRightSet.ofList [] }),
               (SeLe4n.Slot.ofNat readOnlyAuditCapPtr,
                 { target := .auditTrail CapTarget.authorityCode,
                   rights := AccessRightSet.ofList [.read] })])))
      |>.withObject ntfnId (.notification
          { state := .idle, 
            hasPendingBadge := false, pendingWord := SeLe4n.Badge.zero, boundTCBCode := 0 })
      |>.withObject callerTid.toObjId (.tcb
          { tid := callerTid, priority := ⟨40⟩, domain := ⟨0⟩,
            spaceCells := SeLe4n.Model.TCB.spaceCellsOf callerCn callerVsp,
            ipcBuffer := SeLe4n.VAddr.ofNat 4096,
            threadState := .Running })
      |>.withRunnable [callerTid]
      |>.withCurrent (some callerTid)
      |>.build) with declassificationAudit := SeLe4n.Kernel.AuditRing.ofList auditTrailFixture }

/-- Drive the FFI seam with three inline message registers and a chosen
capability pointer — the audit reads' operand shape. -/
private def dispatchAudit (ctx : LabelingContext) (sid : SyscallId) (capPtr : Nat)
    (regCount : Nat) (r0 r1 r2 : Nat) (st : SystemState) :
    Except KernelError (Kernel.Architecture.SyscallOutcome × SystemState) :=
  -- `MessageInfo {length, extraCaps := 0, label := 0}` encodes to `length`
  -- (the §4 note pins the same identity for length 1).
  let msgInfoRaw : UInt64 := regCount.toUInt64
  SeLe4n.Testing.dispatchOperationFromAbi ctx
    SeLe4n.Kernel.Concurrency.bootCoreId
    sid
    capPtr.toUInt64 msgInfoRaw r0.toUInt64 r1.toUInt64 r2.toUInt64 0
    0 0 0 0 0 st

/-- The `x0` a completed dispatch hands back, or `none` if it blocked/errored. -/
private def auditReturnedWord
    (r : Except KernelError (Kernel.Architecture.SyscallOutcome × SystemState)) :
    Option UInt64 :=
  match r with
  | .ok (.returns f, _) => some f.x0
  | _ => none

-- ============================================================================
-- §8  Golden fixture — the deterministic return-ABI trace (RA.E.4)
-- ============================================================================

private def hex (v : UInt64) : String :=
  s!"0x{String.ofList (Nat.toDigits 16 v.toNat)}"

private def frameCells (f : Kernel.Architecture.SyscallReturnFrame) : String :=
  s!"x0={hex f.x0} x1={hex f.x1} x2={hex f.x2} x3={hex f.x3} x4={hex f.x4} x5={hex f.x5}"

private def decodeCell (f : Kernel.Architecture.SyscallReturnFrame) : String :=
  match rustDecodeResponse (postTrapRegs f) with
  | .ok x0 _ => s!"decode=ok value={hex x0}"
  | .err d => s!"decode=err disc={d}"
  | .errUndecodableX1 => "decode=invalidMessageInfo"

private def outcomeLine (tag : String)
    (r : Except KernelError (Kernel.Architecture.SyscallOutcome × SystemState)) : String :=
  match r with
  | .error e => s!"[ret-abi] {tag}: dispatch-error {reprStr e}"
  | .ok (.blocks, _) => s!"[ret-abi] {tag}: outcome=blocks tag=1 (no frame for the caller)"
  | .ok (.faulted, _) => s!"[ret-abi] {tag}: outcome=faulted tag=2 (no frame; the trap layer halts)"
  | .ok (.resumes, _) =>
      s!"[ret-abi] {tag}: outcome=resumes tag=3 (no frame; the registers stay as trapped)"
  | .ok (.restarts, _) =>
      s!"[ret-abi] {tag}: outcome=restarts tag=4 (no frame; the caller re-issues its syscall)"
  | .ok (.returns f, _) =>
      s!"[ret-abi] {tag}: outcome=returns tag=0 {frameCells f} {decodeCell f}"

/-- An address space with a table page and the level-1 and level-2 tables on
the walk to address 0, but no leaf table there. -/
private def noLeafTableRoot : VSpaceRoot :=
  { asid := SeLe4n.ASID.ofNat 1, mappings := {}, tableBase := some (SeLe4n.PAddr.ofNat 0x1000),
    tables := [{ level := 1, index := 0, table := SeLe4n.ObjId.ofNat 1 },
               { level := 2, index := 0, table := SeLe4n.ObjId.ofNat 2 }] }

/-- The trace, computed from the live dispatch decisions — every line an
observable of the §4-§7 scenarios plus the error carriage and the version
pin, so any change in the return convention diverges the fixture. -/
private def returnAbiTraceLines : List String :=
  let signalMsgInfo : UInt64 := 1
  let signalled :=
    dispatchFromAbi SyscallId.notificationSignal signalMsgInfo
      forgedBadge.toUInt64 witnessState
  let waitAfterSignal :=
    match signalled with
    | .ok (_, st) => dispatchFromAbi SyscallId.notificationWait 0 0 st
    | e => e
  -- `KernelError.kernelErrorAbiBound` = one past the largest discriminant the
  -- ABI carries (the newest being `.failedLookup` at 60); every
  -- value below it is a variant's or a retired one (`35`, WS-SX SX1.3; `37`, WS-ZA ZA5.4 part 14).  The boundary conjunct pins the count from above:
  -- when the next variant lands, the ABI bound moves past it, the
  -- fixture line diverges, and this range has to move with it rather than
  -- silently under-covering.  **WS-RR RR7.17**: the figure is interpolated into
  -- the trace line rather than written there as a literal — the literal said
  -- `57` for a whole cut after RR7.14 widened the range, so the line described
  -- a check it was not performing while the fixture agreed with the prose.
  let labelRoundtrips :=
    (List.range (SeLe4n.Testing.kernelErrorAbiBoundRead ())).all fun d =>
      match SeLe4n.Model.KernelError.ofDiscriminant? d with
      | some e => Kernel.Architecture.ofErrorLabel? (Kernel.Architecture.errorLabel e) == some e
      | none => SeLe4n.Model.KernelError.retiredDiscriminants.contains d
  let retired := SeLe4n.Model.KernelError.retiredDiscriminants
  let retiredUnassigned :=
    retired.all fun d => (SeLe4n.Model.KernelError.ofDiscriminant? d).isNone
  -- From the ABI bound up, no label decodes: the internal codes (61, 62;
  -- WS-SX SX53.3 part 2) are never encoded, and 63 is past the table.
  let labelBoundary :=
    (List.range' (SeLe4n.Testing.kernelErrorAbiBoundRead ())
      (SeLe4n.Model.KernelError.kernelErrorEncodingBound + 1 -
        (SeLe4n.Testing.kernelErrorAbiBoundRead ()))).all fun d =>
      (Kernel.Architecture.ofErrorLabel? (Kernel.Architecture.errorLabelBase + d)).isNone
  let errorCount := (SeLe4n.Testing.kernelErrorAbiBoundRead ())
  [ s!"[ret-abi] abi-version: {Kernel.Architecture.syscallAbiVersion}"
  , outcomeLine "unit signal by Call (cap ptr 5)"
      (dispatchSignalWith .call signalMsgInfo forgedBadge.toUInt64 witnessState)
  , outcomeLine "signal by Send (cap ptr 5, no register written)" signalled
  , outcomeLine "badge wait after signal 42" waitAfterSignal
  , outcomeLine "blocking wait (idle notification)"
      (dispatchFromAbi SyscallId.notificationWait 0 0 witnessState)
  , s!"[ret-abi] error labels: every discriminant below {errorCount} round-trips or is retired = {labelRoundtrips}; retired {retired} unassigned = {retiredUnassigned}; {errorCount} unassigned = {labelBoundary}"
  , s!"[ret-abi] full-width badge frame: " ++
      frameCells (badgeOnlyFrame
        (Badge.ofNatMasked 0x8000000000000042))
  -- RA.B.5b: the blocked orderings' staged frames, computed from the live
  -- two-core scenarios (§7b) — the unblocking syscall's staging is now an
  -- observable of the fixture.
  , (match waitThenSignalScenario with
     | .ok (_, f) => s!"[ret-abi] staged wait-before-signal badge frame: {frameCells f}"
     | .error e => s!"[ret-abi] staged wait-before-signal badge frame: dispatch-error {reprStr e}")
  , (match receiveThenSendScenario with
     | .ok f => s!"[ret-abi] staged blocked-receiver message frame: {frameCells f}"
     | .error e => s!"[ret-abi] staged blocked-receiver message frame: dispatch-error {reprStr e}")
  , (match sendThenReceiveScenario with
     | .ok (_, _, f) => s!"[ret-abi] completed-sender registers, unwritten: {frameCells f}"
     | .error e => s!"[ret-abi] completed-sender registers, unwritten: dispatch-error {reprStr e}")
  -- RA.B.8: the `.word` shape's live outcome (the fourth value shape,
  -- completing the fixture's coverage of the value surface).
  , outcomeLine "word query (registered service 905)" serviceQueryScenario
  -- WS-SM SM9.A.10: the two audit accessors, the sixth and seventh members of
  -- the value-returning surface.  Recorded here rather than only asserted,
  -- because "the reader hands back a word it computed rather than the caller's
  -- own `x0`" is exactly the kind of claim a fixture makes checkable in a diff.
  , outcomeLine "audit status (visible length 2, monitor)"
      (dispatchAudit auditLabeling SyscallId.auditRead auditCapPtr 3
        (Kernel.encodeAuditReadOp .status).1 0 0 auditWitnessState)
  , outcomeLine "audit drain of one entry (new visible length 1)"
      (dispatchAudit auditLabeling SyscallId.auditDrain auditCapPtr 1
        1 0 0 auditWitnessState)
  -- PR #866 round-2: the transfer-honesty observable — a grant-denied
  -- transfer's staged frame reports extraCaps 0 (x1 = 1, length only),
  -- however many capability addresses the sender's frame names.
  , (match capsSendScenario epCapNoGrantPtr with
     | .ok (f, _) => s!"[ret-abi] staged grant-denied transfer frame (installed extraCaps 0): {frameCells f}"
     | .error e => s!"[ret-abi] staged grant-denied transfer frame (installed extraCaps 0): dispatch-error {reprStr e}")
  -- WS-SX SX1.2: the error frame's payload in seL4's MR order (x2-x5), its
  -- length in x1 as `setMR` returns it: four words at most in registers, a
  -- fifth counted only when the caller's IPC buffer takes it (`msg[4]`).
  , s!"[ret-abi] range-error frame (1, 64): " ++
      frameCells (Kernel.Architecture.errorFrame (.rangeError 1 64) false)
  , s!"[ret-abi] missing-source failed-lookup frame: " ++
      frameCells (Kernel.Architecture.errorFrame
        (.failedLookup true (.missingCapability 64)) false)
  , s!"[ret-abi] guard-mismatch failed-lookup frame, buffer: " ++
      frameCells (Kernel.Architecture.errorFrame
        (.failedLookup false (.guardMismatch 64 0x1f 58)) true)
  , s!"[ret-abi] guard-mismatch failed-lookup frame, no buffer: " ++
      frameCells (Kernel.Architecture.errorFrame
        (.failedLookup false (.guardMismatch 64 0x1f 58)) false)
  -- WS-SX SX53.3 part 3.6: a frame map whose walk stops at the missing leaf
  -- table, refused by the kernel's own refusal (`mapWalkRefused`) as seL4's
  -- `decodeARMFrameInvocation` refuses it: `seL4_FailedLookup`, not the
  -- source's, a missing capability with `lookupPTSlot`'s 21 bits left.
  , s!"[ret-abi] page-map no-leaf-table failed-lookup frame: " ++
      (match (Kernel.Architecture.mapWalkRefused noLeafTableRoot (SeLe4n.VAddr.ofNat 0) :
          Except KernelError Unit) with
       | .error e => frameCells (Kernel.Architecture.errorFrame e false)
       | .ok () => "admitted")
  ]

private def fixturePath : String := "tests/fixtures/syscall_return_abi.expected"

/-- §8: print the deterministic return-ABI trace and verify it byte-for-byte
against the golden fixture.  The lines print before the (strict)
verification, so the fixture is regenerable via
`lake exe syscall_return_abi_suite | grep '^\[ret-abi\]'` (brackets escaped —
see the SmpIpcSuite note). -/
private def runTraceFixtureCheck : IO Unit := do
  IO.println "-- §8 deterministic return-ABI trace (RA.E.4 fixture)"
  for l in returnAbiTraceLines do
    IO.println l
  let expectedContent := String.intercalate "\n" returnAbiTraceLines ++ "\n"
  let fixtureExists ← System.FilePath.pathExists fixturePath
  if !fixtureExists then
    IO.println s!"  FAIL: golden fixture {fixturePath} not found"
    IO.println s!"        regenerate: lake exe syscall_return_abi_suite | grep '^\\[ret-abi\\]' > {fixturePath}"
    throw (IO.userError s!"missing fixture {fixturePath}")
  let actual ← IO.FS.readFile fixturePath
  if actual == expectedContent then
    IO.println s!"  PASS: return-ABI trace matches golden fixture {fixturePath}"
  else
    IO.println s!"  FAIL: return-ABI trace differs from golden fixture {fixturePath}"
    IO.println s!"        regenerate: lake exe syscall_return_abi_suite | grep '^\\[ret-abi\\]' > {fixturePath}"
    IO.println s!"        (then refresh {fixturePath}.sha256 — see tests/fixtures/README.md)"
    throw (IO.userError "return-ABI trace fixture mismatch")

-- ============================================================================
-- §9  RA.B.5b — the blocked orderings: the unblocking syscall stages the
--      woken thread's frame (delivery is the SM10.1 context restore)
-- ============================================================================

private def runBlockedWaiterStagingWitnesses : IO Unit := do
  IO.println "-- §9 RA.B.5b: the unblocking syscall stages the blocked waiter's frame"
  -- 9a — wait-before-signal (the acceptance-gate split's staged half)
  match waitThenSignalScenario with
  | .error e => assertBool s!"9a dispatches (got .error {reprStr e})" false
  | .ok (preX0, frame) => do
      assertBool "9a control: pre-signal the blocked waiter's staged x0 is its own cap ptr (stale args — the §3.5 hazard)"
        (preX0 == capPtrValue.toUInt64)
      assertBool "9a: the signal staged the badge frame into the waiter (x0 = 42)"
        (frame.x0 == signalledBadge.toUInt64)
      assertBool "9a: the staged x1 is the success label"
        (frame.x1 == 0)
      assertBool "9a: the staged frame decodes as the badge, end to end"
        (rustDecodeResponse (postTrapRegs frame) == .ok signalledBadge.toUInt64 #[0, 0, 0, 0])
  -- 9s — a signal's badge is its capability's, never a register's (seL4's
  -- `sendSignal(ntfn, capNtfnBadge)`): an unbadged capability delivers 0, a
  -- capability minted with 0x1 delivers exactly 0x1 though MR0 asks for 0x2,
  -- and a signal of length 0 (no message register at all) is accepted.
  match badgeFromCapScenario unbadgedCapPtr 1 0x2 with
  | .error e => assertBool s!"9s unbadged dispatches (got .error {reprStr e})" false
  | .ok (frame, pending) => do
      assertBool "9s: an unbadged capability's signal wakes the waiter with badge 0"
        (frame.x0 == 0 && frame.x1 == 0)
      assertBool "9s: an unbadged capability's pending word stays 0 (MR0 0x2 ignored)"
        (pending == some (Badge.ofNatMasked 0))
  match badgeFromCapScenario badgeOneCapPtr 1 0x2 with
  | .error e => assertBool s!"9s badge-0x1 dispatches (got .error {reprStr e})" false
  | .ok (frame, pending) => do
      assertBool "9s: a 0x1-badged capability wakes the waiter with exactly 0x1, not MR0's 0x2"
        (frame.x0 == 0x1)
      assertBool "9s: its pending word is exactly 0x1 (no 0x2 bit forged in)"
        (pending == some (Badge.ofNatMasked 0x1))
  match badgeFromCapScenario badgeOneCapPtr 0 0 with
  | .error e => assertBool s!"9s length-0 signal dispatches (got .error {reprStr e})" false
  | .ok (frame, pending) => do
      assertBool "9s: a signal of length 0 is accepted and delivers the capability's 0x1"
        (frame.x0 == 0x1 && pending == some (Badge.ofNatMasked 0x1))
  -- 9b — blocked receiver woken by a send
  match receiveThenSendScenario with
  | .error e => assertBool s!"9b dispatches (got .error {reprStr e})" false
  | .ok frame => do
      assertBool "9b: the send staged the message frame into the blocked receiver (x0 = badge 9)"
        (frame.x0 == epBadgeVal.toUInt64)
      assertBool "9b: the staged message registers are the sent payload (x2 = 7, x3 = 8)"
        (frame.x2 == 7 && frame.x3 == 8)
  -- 9c — blocked plain sender completed by a receive
  match sendThenReceiveScenario with
  | .error e => assertBool s!"9c dispatches (got .error {reprStr e})" false
  | .ok (preFrame, out2, senderFrame) => do
      assertBool "9c control: pre-receive the parked sender's staged x0 is its own cap ptr"
        (preFrame.x0 == epCapPtr.toUInt64)
      assertBool "9c: the receive's own outcome is the consumed message (immediate half)"
        (match out2 with
          | .returns f => f.x0 == epBadgeVal.toUInt64 && f.x2 == 7 && f.x3 == 8
          | .blocks | .faulted | .resumes | .restarts => false)
      assertBool "9c: the completed sender's registers are the ones it trapped with (no write)"
        (senderFrame == preFrame && senderFrame.x0 == epCapPtr.toUInt64)
  -- 9c' — a blocked caller the receive links to no reply (seL4 `receiveIPC`)
  match callNoLinkThenReceiveScenario with
  | .error e => assertBool s!"9c' dispatches (got .error {reprStr e})" false
  | .ok (guard, preFrame, out2, callerFrame, st2) => do
      assertBool "9c' control: the parked no-grant caller satisfies the in-place no-link take's guard"
        guard
      assertBool "9c': the receive's own outcome is the caller's message (x0 = badge 9, x2 = 7, x3 = 8)"
        (match out2 with
          | .returns f => f.x0 == epBadgeVal.toUInt64 && f.x2 == 7 && f.x3 == 8
          | .blocks | .faulted | .resumes | .restarts => false)
      assertBool "9c': the caller is left Inactive and `.ready`, linked to no reply"
        ((st2.getTcb? peerTid).any fun t =>
          decide (t.threadState = .Inactive ∧ t.ipcState = .ready ∧ t.replyObject = none))
      assertBool "9c': the caller is on no run queue (not woken)"
        (!SeLe4n.Kernel.runnableOnSomeCore st2 peerTid)
      assertBool "9c': the caller's registers are the ones it trapped with (no write)"
        (callerFrame == preFrame)
  -- 9d — the reply delivers `.call`'s frame
  match replyDeliveryScenario with
  | .error e => assertBool s!"9d dispatches (got .error {reprStr e})" false
  | .ok (ready, frame) => do
      assertBool "9d control: the reply woke the blocked caller (.ready)" ready
      assertBool "9d: the caller's staged frame is the reply message (x0 = reply-cap badge 3)"
        (frame.x0 == replyBadgeVal.toUInt64)
      assertBool "9d: the staged payload is the reply body (x2 = 21, x3 = 22)"
        (frame.x2 == 21 && frame.x3 == 22)
  -- 9d' — a short reply leaves the message registers past its length alone
  match replyKeepsUnwrittenScenario with
  | .error e => assertBool s!"9d' dispatches (got .error {reprStr e})" false
  | .ok frame => do
      assertBool "9d': the reply's two words land in x2 and x3"
        (frame.x0 == replyBadgeVal.toUInt64 && frame.x2 == 21 && frame.x3 == 22)
      assertBool s!"9d': x4 and x5 past the reply's length keep the caller's words (got {reprStr frame})"
        (frame.x4 == 0x44 && frame.x5 == 0x55)
  -- 9e — replyRecv's own staging composition
  match replyRecvDeliveryScenario with
  | .error e => assertBool s!"9e dispatches (got .error {reprStr e})" false
  | .ok (out1, frame) => do
      assertBool "9e: the server's receive leg blocks (empty endpoint)"
        (out1 == .blocks)
      assertBool "9e: replyRecv staged the previous caller's frame (x2 = 31, x3 = 32, badge 3)"
        (frame.x0 == replyBadgeVal.toUInt64 && frame.x2 == 31 && frame.x3 == 32)
  -- 9f — the `.word` shape end to end (the value shape §9a-§9e do not cover)
  match serviceQueryScenario with
  | .error e => assertBool s!"9f dispatches (got .error {reprStr e})" false
  | .ok (out, st') => do
      assertBool "9f: the query's outcome carries the resolved ServiceId in x0"
        (match out with
          | .returns f => f.x0 == queriedSid.toUInt64 && f.x1 == 0
          | .blocks | .faulted | .resumes | .restarts => false)
      assertBool "9f: the arm staged the word (the boundary read is of fresh data)"
        ((stagedFrame st' callerTid).x0 == queriedSid.toUInt64)
      assertBool "9f: the word decodes as a success value, end to end"
        (match out with
          | .returns f =>
              rustDecodeResponse (postTrapRegs f) == .ok queriedSid.toUInt64 #[0, 0, 0, 0]
          | .blocks | .faulted | .resumes | .restarts => false)
  -- 9f-send — a query issued with Send writes no reply
  match serviceQuerySendScenario with
  | .error e => assertBool s!"9f-send dispatches (got .error {reprStr e})" false
  | .ok (_, after) => do
      assertBool s!"9f-send: no ServiceId is written under Send (got {reprStr after})"
        (after.x0 != queriedSid.toUInt64)
      assertBool "9f-send: x2-x5 are the words the caller trapped with"
        (after.x2 == 0x22 && after.x3 == 0x33 && after.x4 == 0x44 && after.x5 == 0x55)
  -- 9f' — the register on the registry capability, endpoint extra cap 0
  match serviceRegisterScenario with
  | .error e => assertBool s!"9f' dispatches (got .error {reprStr e})" false
  | .ok (out, st') => do
      -- A Call to a Unit invocation: seL4's `replyFromKernel_success_empty`
      -- writes x0 and x1; x2-x5 keep the message words the caller trapped with.
      assertBool s!"9f': the register returns the empty reply (got {reprStr out})"
        (out == .returns { x0 := 0, x1 := 0, x2 := 910, x3 := 1, x4 := 64, x5 := 64 })
      assertBool "9f': the endpoint now holds the registration"
        (st'.serviceRegistry[ServiceId.ofNat epId.toNat]?).isSome
  -- 9f'' — the same register through the cross-core step the hardware runs
  match (do
      let ((), st1) ← Kernel.registerInterface
        { ifaceId := ⟨910⟩, methodCount := 1, maxMessageSize := 64,
          maxResponseSize := 64, requiresGrant := false } twoThreadState
      pure st1 : Except KernelError SystemState) with
  | .error e => assertBool s!"9f'' interface registers (got .error {reprStr e})" false
  | .ok st1 => do
      let st1 := SeLe4n.Testing.withSenderCapAddrs st1 callerTid #[SeLe4n.CPtr.ofNat epCapPtr]
      let (r, stC) := SeLe4n.Testing.dispatchOperationCrossCoreStep trustedLabeling
        SeLe4n.Kernel.Concurrency.bootCoreId SyscallId.serviceRegister
        registryCapPtr.toUInt64
        (({ length := 5, extraCaps := 1, label := 0 } : MessageInfo).encode.toUInt64)
        910 1 64 64 0 0 0 0 0 st1
      assertBool s!"9f'': the cross-core register returns the empty reply (got {reprStr r.1})"
        (r.1 == .returns { x0 := 0, x1 := 0, x2 := 910, x3 := 1, x4 := 64, x5 := 64 })
      assertBool "9f'': the endpoint now holds the registration"
        (stC.serviceRegistry[ServiceId.ofNat epId.toNat]?).isSome
  -- 9g — the self-suspend returns-unit split (§3.5's parenthetical)
  match selfSuspendScenario with
  | .error e => assertBool s!"9g dispatches (got .error {reprStr e})" false
  | .ok (out, st') => do
      assertBool "9g control: the self-suspend descheduled the caller (current cleared)"
        ((st'.scheduler.currentOnCore SeLe4n.Kernel.Concurrency.bootCoreId) == none)
      assertBool "9g control: the caller did NOT IPC-block (ipcState stays .ready)"
        (match st'.getTcb? callerTid with
          | some tcb => tcb.ipcState == .ready
          | none => false)
      assertBool "9g control: the caller is Inactive"
        ((st'.getTcb? callerTid).any fun t => decide (t.threadState = .Inactive))
      assertBool "9g: a self-suspend is answered nothing (.blocks, no frame)"
        (out == .blocks)
      assertBool "9g: nothing is staged into the suspended caller's context (x0 keeps its capability pointer)"
        ((stagedFrame st' callerTid).x0 == selfTcbCapPtr.toUInt64)
      -- WS-SX SX45: seL4's `suspend` runs `updateRestartPC` on a `Running`
      -- target, so a thread that suspends itself resumes past its `SVC`: its
      -- saved program counter is the one it trapped with
      assertBool "9g: a self-suspended caller keeps its program counter (resumes past its SVC)"
        ((st'.getTcb? callerTid).map (·.registerContext.pc) ==
          (twoThreadState.getTcb? callerTid).map (·.registerContext.pc))
  -- 9g'' — a caller whose TCB its own syscall destroyed (its last capability
  -- deleted) has no context to answer: no frame, whatever it issued
  assertBool "9g'': a caller with no TCB left is answered nothing (.blocks, no frame)"
    (SeLe4n.Platform.FFI.syscallSuccessOutcome Syscall.call.number.toUInt32
        SyscallId.cspaceDelete.toNat.toUInt32 twoThreadState ⟨999⟩ == .blocks)
  -- 9g' — a Call that delivers and links no reply is answered nothing
  match callNoReplyDeliversScenario with
  | .error e => assertBool s!"9g' dispatches (got .error {reprStr e})" false
  | .ok (out, preFrame, postFrame, st') => do
      assertBool "9g' control: the receiver took the message (x2 = 7, x3 = 8)"
        ((stagedFrame st' callerTid).x2 == 7 && (stagedFrame st' callerTid).x3 == 8)
      assertBool "9g' control: the caller is Inactive and `.ready`, linked to no reply"
        ((st'.getTcb? peerTid).any fun t =>
          decide (t.threadState = .Inactive ∧ t.ipcState = .ready ∧ t.replyObject = none))
      assertBool "9g': the caller is answered nothing (.blocks, no frame)"
        (out == .blocks)
      assertBool "9g': the caller's core runs another thread or none, never the caller"
        ((st'.scheduler.currentOnCore core1) != some peerTid)
      assertBool "9g': the caller's registers are the ones it trapped with (no write)"
        (postFrame.x0 == epCapNoGrantPtr.toUInt64 && postFrame.x2 == 7 && postFrame.x3 == 8 &&
          postFrame != preFrame)
      -- WS-SX SX45: seL4-MCS's `sendIPC` leaves the caller `Inactive` without
      -- `updateRestartPC`, so its restart PC stays the `SVC`: a resume
      -- re-issues the call
      assertBool "9g': the unanswered caller's program counter is its restart PC (its SVC)"
        ((st'.getTcb? peerTid).map (·.registerContext.pc) ==
          (twoThreadState.getTcb? peerTid).map (fun t => t.registerContext.pc - 4))
  -- 9h — capability-transfer honesty (PR #866 round-2): the staged
  -- extraCaps is the INSTALLED count, never the requested one
  match capsSendScenario epCapNoGrantPtr with
  | .error e => assertBool s!"9h dispatches (got .error {reprStr e})" false
  | .ok (frame, slot0) => do
      -- The honesty property this section is named for — extraCaps is the
      -- INSTALLED count, never the requested one — is pinned by the 9h+ positive
      -- control below, where a granting endpoint installs one and the frame
      -- reports one, against this arm where the request was 1 and the frame
      -- reports 0.  The two together are what make the staged count load-bearing.
      assertBool "9h: a grant-denied transfer stages extraCaps = 0 (x1 = length 1 only — the pre-fix frame read 1 + (1<<7))"
        (frame.x1 == 1)
      assertBool "9h: nothing landed in the receive slot"
        (!slot0)
      assertBool "9h: the message itself still delivers (x0 = badge 9, x2 = 7)"
        (frame.x0 == epBadgeVal.toUInt64 && frame.x2 == 7)
  match capsSendScenario epCapPtr with
  | .error e => assertBool s!"9h+ dispatches (got .error {reprStr e})" false
  | .ok (frame, slot0) => do
      assertBool "9h positive control: a granted transfer stages extraCaps = 1 (x1 = 1 + (1<<7))"
        (frame.x1 == (1 + (1 <<< 7) : Nat).toUInt64)
      assertBool "9h positive control: the transferred cap landed in receive slot 0"
        slot0
  -- 9i — a reply transfers capabilities (seL4's `doReplyTransfer`, gated on
  -- the reply capability's grant right, into the caller's receive slot)
  match replyCapsScenario sharedCn true with
  | .error e => assertBool s!"9i dispatches (got .error {reprStr e})" false
  | .ok (frame, slot0) => do
      assertBool "9i: a granting reply installs its extra cap into the caller's receive slot"
        slot0
      assertBool "9i: the caller's staged x1 reports it (length 2, extraCaps 1)"
        (frame.x1 == (2 + (1 <<< 7) : Nat).toUInt64)
      assertBool "9i: the reply's words still deliver (x2 = 21, x3 = 22)"
        (frame.x2 == 21 && frame.x3 == 22)
  match replyCapsScenario (sharedCnOf replyCapabilityNoGrant) true with
  | .error e => assertBool s!"9i no-grant dispatches (got .error {reprStr e})" false
  | .ok (frame, slot0) => do
      assertBool "9i control: a reply cap without grant transfers nothing" (!slot0)
      assertBool "9i control: ...and the staged x1 reports no extra cap" (frame.x1 == 2)
  match replyCapsScenario sharedCn false with
  | .error e => assertBool s!"9i no-slot dispatches (got .error {reprStr e})" false
  | .ok (frame, slot0) => do
      assertBool "9i control: a caller whose buffer names no receive slot takes nothing" (!slot0)
      assertBool "9i control: ...and the staged x1 reports no extra cap" (frame.x1 == 2)
  -- 9j — a reply-receive's reply leg transfers capabilities too (seL4's
  -- `doReplyTransfer` from `handleReplyRecv`), before its receive leg blocks
  match replyRecvCapsScenario sharedCn true with
  | .error e => assertBool s!"9j dispatches (got .error {reprStr e})" false
  | .ok (out1, frame, slot0) => do
      assertBool "9j: a granting reply-receive installs its extra cap into the caller's receive slot"
        slot0
      assertBool "9j: the caller's staged x1 reports it (length 2, extraCaps 1)"
        (frame.x1 == (2 + (1 <<< 7) : Nat).toUInt64)
      assertBool "9j: the reply's words still deliver (x2 = 31, x3 = 32)"
        (frame.x2 == 31 && frame.x3 == 32)
      assertBool "9j: the server's receive leg still blocks (empty endpoint)"
        (out1 == .blocks)
  match replyRecvCapsScenario (sharedCnOf replyCapabilityNoGrant) true with
  | .error e => assertBool s!"9j no-grant dispatches (got .error {reprStr e})" false
  | .ok (_, frame, slot0) => do
      assertBool "9j control: a reply cap without grant transfers nothing" (!slot0)
      assertBool "9j control: ...and the staged x1 reports no extra cap" (frame.x1 == 2)
  match replyRecvCapsScenario sharedCn false with
  | .error e => assertBool s!"9j no-slot dispatches (got .error {reprStr e})" false
  | .ok (_, frame, slot0) => do
      assertBool "9j control: a caller whose buffer names no receive slot takes nothing" (!slot0)
      assertBool "9j control: ...and the staged x1 reports no extra cap" (frame.x1 == 2)

-- ============================================================================
-- §10  WS-SM SM9.A.10 — the audit reads return their computed word, end to end
--       (fixtures above §8, so the golden trace can record their outcomes)
-- ============================================================================

private def runAuditReadEndToEnd : IO Unit := do
  IO.println "-- §10 WS-SM SM9.A.10: the audit reads return their computed word"
  -- 10a — `status`: the visible length, through the real boundary.  The caller is
  -- the configured monitor, so its view is the whole two-entry trail.
  let statusResult := dispatchAudit auditLabeling
    SyscallId.auditRead auditCapPtr 3
    (Kernel.encodeAuditReadOp .status).1 0 0 auditWitnessState
  assertBool "10a: `status` returns the visible length (2), not the caller's own x0"
    (match auditReturnedWord statusResult with
     | none => false
     | some w =>
         Kernel.auditStatusVisibleLength w.toNat == 2 &&
         w != capPtrValue.toUInt64)
  assertBool "10a: …and the monitor's status carries the global epoch (0 here)"
    (match auditReturnedWord statusResult with
     | none => false
     | some w => Kernel.auditStatusGeneration w.toNat == 0)
  -- 10b — a record field: entry 1's `targetObject`, chunked.  The value the
  -- kernel selected, not the operand the caller supplied.
  let (fieldOp, fieldIdx, fieldChunk) := Kernel.encodeAuditReadOp (.field 1 .targetObject 0)
  let fieldResult := dispatchAudit auditLabeling
    SyscallId.auditRead auditCapPtr 3 fieldOp fieldIdx fieldChunk auditWitnessState
  assertBool "10b: a field read returns the SELECTED entry's value"
    (match auditReturnedWord fieldResult with
     | none => false
     | some w => w.toNat == callerVsp.val && w != capPtrValue.toUInt64)
  -- 10c — the confused-deputy gate at the boundary: an ordinary capability
  -- carrying EVERY right does not reach the trail, because it does not target
  -- it.  seL4 selects the operation by the capability's type
  -- (`decodeInvocation`): a `Call` on a notification capability signals it
  -- whatever the label, and the caller gets seL4's empty reply
  -- (`replyFromKernel_success_empty`: x0 = 0, x1 = 0), never a trail word.
  let ordinaryResult := dispatchAudit auditLabeling SyscallId.auditRead ordinaryCapPtr 3
      (Kernel.encodeAuditReadOp .status).1 0 0 auditWitnessState
  assertBool "10c: NEGATIVE — an all-rights notification capability signals; the trail is not read"
    (match ordinaryResult with
     | .ok (.returns f, st) =>
         f.x0 == 0 && f.x1 == 0 &&
         (match st.getNotification? ntfnId with
          | some n => n.state != .idle
          | none => false)
     | _ => false)
  -- 10d — the drain returns the new visible length, and the trail really shrank.
  let drainResult := dispatchAudit auditLabeling
    SyscallId.auditDrain auditCapPtr 1 1 0 0 auditWitnessState
  assertBool "10d: the drain returns the new visible length (1)"
    (match auditReturnedWord drainResult with
     | none => false
     | some w => w == 1)
  assertBool "10d: …and the committed state really lost the drained prefix"
    (match drainResult with
     | .ok (_, st) =>
         st.declassificationAuditLog.length == 1 &&
         st.declassificationAuditEpoch == 1
     | _ => false)
  -- 10e — the load-bearing negative on the drain gate: with NO configured
  -- monitor the same call fails closed, and the trail is untouched.
  assertBool "10e: NEGATIVE — an unconfigured deployment cannot drain"
    (match dispatchAudit auditUnconfiguredLabeling
        SyscallId.auditDrain auditCapPtr 1 1 0 0 auditWitnessState with
     | .ok (.returns f, st) =>
         f.x1 != 0 && st.declassificationAuditLog.length == 2
     | _ => false)
  -- 10f — PR #870 round 2: the load-bearing negative on the READ gate, at the
  -- full ABI seam.  The audit capability is provisioned (same CSpace, same
  -- slot) and the caller is the same trusted subject 10a serves — only the
  -- configuration differs — and with no monitor named the read fails closed
  -- instead of serving a partial-reader view.  Before round 2 this exact call
  -- SUCCEEDED, which is what falsified "an unconfigured deployment has no
  -- audit reader" in the deployment shape that provisions a capability.
  assertBool "10f: NEGATIVE — an unconfigured deployment cannot read, even holding the audit capability"
    (match dispatchAudit auditUnconfiguredLabeling
        SyscallId.auditRead auditCapPtr 3
        (Kernel.encodeAuditReadOp .status).1 0 0 auditWitnessState with
     | .ok (.returns f, st) =>
         f.x1 != 0 && st.declassificationAuditLog.length == 2 &&
         st.declassificationAuditEpoch == 0
     | _ => false)
  -- 10g — PR #870 round 5: **the ordering contract at the full ABI seam.**  A
  -- capability wrong on BOTH axes — ordinary target, no rights at all — is
  -- refused for its TARGET (`.invalidCapability`), not for its rights.  Before
  -- round 5 the full lookup's rights gate front-ran the arm and this exact
  -- call answered `.illegalAuthority`; the load-bearing negative pins that
  -- error out.
  assertBool "10g: a both-axes-wrong capability is refused for its TARGET — invalidCapability, not illegalAuthority"
    (match dispatchAudit auditLabeling SyscallId.auditRead rightlessCapPtr 3
        (Kernel.encodeAuditReadOp .status).1 0 0 auditWitnessState with
     | .ok (.returns f, _) =>
         f.x1 == (Kernel.Architecture.errorFrame (KernelError.invalidCapability 0) false).x1 &&
         f.x1 != (Kernel.Architecture.errorFrame KernelError.illegalAuthority false).x1
     | _ => false)
  -- 10h — the order's other half: an AUDIT capability carrying only `.read`
  -- passes the target gate and is refused by the ARM's rights check on a
  -- drain — `.illegalAuthority`, from the second gate, with the trail intact.
  assertBool "10h: a read-only audit capability passes the target gate and fails the drain's rights gate"
    (match dispatchAudit auditLabeling SyscallId.auditDrain readOnlyAuditCapPtr 1
        1 0 0 auditWitnessState with
     | .ok (.returns f, st) =>
         f.x1 == (Kernel.Architecture.errorFrame KernelError.illegalAuthority false).x1 &&
         st.declassificationAuditLog.length == 2
     | _ => false)

/-- **WS-RR RR7.17: the Lean⇄Rust return-shape cross-check.**

`Architecture.syscallReturnShape` is total by construction — an exhaustive
match with no wildcard, so a new `SyscallId` is a missing case at elaboration.
The Rust mirror in `rust/sele4n-abi/tests/conformance.rs` had no such property:
it was a hand-written match ending in `_ => ReturnShape::Unit`, so a new
value-returning syscall would have been silently `Unit` on the Rust side while
Lean refused to build until it was classified.  Two totalities that cannot
disagree is what §3.4 asks for; two totalities *derived independently* is what
was there.

RR7.17 removes the wildcard, which makes the Rust side total.  This fixture is
what makes the two **agree**: both sides render the same `id → shape` table and
compare against the same bytes, so a reclassification on either side fails on
that side and the mismatch names the id.  Keyed by the numeric id rather than
by the constructor name because the two languages spell the names differently
(`notificationWait` / `NotificationWait`) and the id is what actually crosses
the ABI; the name correspondence is already pinned by the `xval_*` conformance
tests and by `syscall_id_variant_count`. -/
private def shapeName : Kernel.Architecture.ReturnShape → String
  | .unit    => "unit"
  | .badge   => "badge"
  | .word    => "word"
  | .message => "message"

private def returnShapeTableLines : List String :=
  ("# syscall return shapes: <id> <shape> (Lean/Rust cross-check)")
    :: s!"count {SyscallId.count}"
    :: SyscallId.all.map (fun sid =>
        s!"{sid.toNat} {shapeName (Kernel.Architecture.syscallReturnShape sid)}")

private def returnShapeFixturePath : String :=
  "tests/fixtures/syscall_return_shape.expected"

private def runReturnShapeFixtureCheck : IO Unit :=
  checkSharedFixture "WS-RR RR7.17 return-shape table" returnShapeFixturePath
    "rust/sele4n-abi/tests/conformance.rs" returnShapeTableLines

/-! ### WS-BP BP0.3 — the ABI layout, stated once

The `MessageInfo` field layout, the register each syscall field travels in, and
the ABI's bounds used to be written twice,
by hand: `(length) ||| (extraCaps <<< 7) ||| (label <<< 9)` in
`SeLe4n/Model/Object/Types.lean` and again in `rust/sele4n-abi`, whose
conformance suite asserted hand-transcribed literals — so a layout change on
the Lean side left every one of them green.  This table is emitted from the
Lean definitions and checked in as `tests/fixtures/abi_layout.expected`; the
Rust conformance suite renders the same table from *its* encoder and constants
and compares against the same bytes.

The layout is **measured, not restated**: each bit `j` of the word is decoded
alone, and the field that comes back non-zero — holding `2^(j - shift)` and
re-encoding to the same word — owns it.  A shift or width changed in the
decoder therefore changes the table even if nobody edits a constant. -/

private def abiLayoutFields : List String := ["length", "extraCaps", "capsUnwrapped", "label"]

/-- Which field owns bit `j`, decided by decoding `2^j` alone and requiring the
round trip; `reserved` for a bit the decoder refuses. -/
private def abiLayoutBitOwner (j : Nat) : String :=
  match MessageInfo.decode (2 ^ j) with
  | none => "reserved"
  | some mi =>
    if MessageInfo.encode mi != 2 ^ j then "inconsistent"
    else match mi.length != 0, mi.extraCaps != 0, mi.capsUnwrapped != 0, mi.label != 0 with
      | true, false, false, false => "length"
      | false, true, false, false => "extraCaps"
      | false, false, true, false => "capsUnwrapped"
      | false, false, false, true => "label"
      | _, _, _, _ => "inconsistent"

/-- A field's shift and width, read off the bit ownership — or `noncontiguous`
if its bits do not form one run. -/
private def abiLayoutFieldLine (field : String) : String :=
  let bits := (List.range 64).filter (abiLayoutBitOwner · == field)
  match bits.head?, bits.getLast? with
  | some lo, some hi =>
    if bits.length == hi - lo + 1 then s!"field {field} shift {lo} width {bits.length}"
    else s!"field {field} noncontiguous"
  | _, _ => s!"field {field} absent"

/-- Which general-purpose register carries each syscall field, read off the
kernel's own decode layout (`arm64DefaultLayout`, which `decodeSyscallArgs`
reads through) — the other half of the ABI pair, which the Rust encoder used to
restate as array indices beside a comment naming this definition. -/
private def abiRegisterLines : List String :=
  let l := arm64DefaultLayout
  [s!"register capPtr x{l.capPtrReg.val}", s!"register msgInfo x{l.msgInfoReg.val}"]
    ++ (l.msgRegs.toList.zipIdx.map fun (r, i) => s!"register msgReg{i} x{r.val}")
    ++ [s!"register reply x{l.replyReg.val}", s!"register syscallNum x{l.syscallNumReg.val}"]

/-- **The CNode operations' words, measured**: a mint's six words (a copy's
are its first five, a move's its first four) decoded with word `i` holding
`i + 1`, and word `i` owned by the field that comes back holding it.  seL4's
order (`decodeCNodeInvocation`): the destination index and depth, the source
index and depth, the rights word and the badge; the source root is extra
capability 0, no word. -/
private def cnodeMintWordLines : List String :=
  let stub : SyscallDecodeResult :=
    { capAddr := SeLe4n.CPtr.ofNat 0, msgInfo := { length := 6, extraCaps := 1, label := 0 },
      syscallId := .cspaceMint, msgRegs := #[⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩] }
  match SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeCSpaceMintArgs stub with
  | .error _ => ["cnodeMintWord refused"]
  | .ok a =>
    (List.range 6).map fun i =>
      let v := i + 1
      let owner :=
        if a.destIndex.toNat == v then "destIndex"
        else if a.destDepth == v then "destDepth"
        else if a.srcIndex.toNat == v then "srcIndex"
        else if a.srcDepth == v then "srcDepth"
        else if a.rights.bits == v then "rights"
        else if a.badge.toNat == v then "badge"
        else "unread"
      s!"cnodeMintWord {i} {owner}"

/-- **WS-SX SX1.2: the error payload's message-register layout, measured.**
Each payload shape is built with distinct sentinels in its numeric fields
(`0xA1`, `0xA2`, `0xA3` in constructor order) and run through the error frame
(`errorFrame`, MR0-MR3 in x2-x5, the caller's buffer taking MR4 as
`recordErrorOverflow` writes it); MR `i` is owned by the field whose sentinel
it holds, by `wasSource` when it moves with that flag alone, and is otherwise a
constant (a lookup fault's type word).  The Rust side measures its own
`SyscallError::payload` by the same rule against the same lines. -/
private def errorPayloadLayoutLine (name : String) (fields : List String)
    (build : Bool → UInt64 → UInt64 → UInt64 → KernelError) : String :=
  let e := build true 0xA1 0xA2 0xA3
  let flipped := build false 0xA1 0xA2 0xA3
  let f := Kernel.Architecture.errorFrame e true
  let g := Kernel.Architecture.errorFrame flipped true
  let words := [f.x2, f.x3, f.x4, f.x5, e.payloadWord 4]
  let other := [g.x2, g.x3, g.x4, g.x5, flipped.payloadWord 4]
  let len := (f.x1 &&& 0x7f).toNat
  let owner (i : Nat) : String :=
    let w := words.getD i 0
    match ([0xA1, 0xA2, 0xA3].zip fields).find? (fun (s, _) => s == w) with
    | some (_, n) => n
    | none => if w != other.getD i 0 then "wasSource" else s!"const {w.toNat}"
  s!"errorPayload {name} length {len}" ++
    String.join ((List.range len).map fun i => s!" mr{i} {owner i}")

private def errorPayloadLayoutLines : List String :=
  [ errorPayloadLayoutLine "invalidCapability" ["capNumber"]
      (fun _ a _ _ => .invalidCapability a)
  , errorPayloadLayoutLine "invalidArgument" ["argNumber"]
      (fun _ a _ _ => .invalidArgument a)
  , errorPayloadLayoutLine "rangeError" ["rangeMin", "rangeMax"]
      (fun _ a b _ => .rangeError a b)
  , errorPayloadLayoutLine "untypedRegionExhausted" ["memoryLeft"]
      (fun _ a _ _ => .untypedRegionExhausted a)
  , errorPayloadLayoutLine "failedLookup.invalidRoot" []
      (fun ws _ _ _ => .failedLookup ws .invalidRoot)
  , errorPayloadLayoutLine "failedLookup.missingCapability" ["bitsLeft"]
      (fun ws a _ _ => .failedLookup ws (.missingCapability a.toUInt8))
  , errorPayloadLayoutLine "failedLookup.depthMismatch" ["bitsLeft", "bitsFound"]
      (fun ws a b _ => .failedLookup ws (.depthMismatch a.toUInt8 b.toUInt8))
  , errorPayloadLayoutLine "failedLookup.guardMismatch" ["bitsLeft", "guardFound", "bitsFound"]
      (fun ws a b c => .failedLookup ws (.guardMismatch a.toUInt8 b c.toUInt8))
  , errorPayloadLayoutLine "illegalState" [] (fun _ _ _ _ => .illegalState) ]

private def abiLayoutTableLines : List String :=
  "# ABI layout: MessageInfo fields and bounds (Lean/Rust cross-check)"
    :: (List.range 64).map (fun j => s!"bit {j} {abiLayoutBitOwner j}")
    ++ abiLayoutFields.map abiLayoutFieldLine
    ++ abiRegisterLines
    ++ [ s!"maxMessageRegisters {maxMessageRegisters}",
         s!"maxExtraCaps {maxExtraCaps}",
         s!"maxLabel {MessageInfo.maxLabel}",
         s!"errorLabelBase {Kernel.Architecture.errorLabelBase}",
         s!"syscallAbiVersion {Kernel.Architecture.syscallAbiVersion}" ]
    ++ [ s!"ipcBufferCapsOrBadgesBase {Kernel.Architecture.IpcBufferRead.ipcBufferOverflowBaseWord + Kernel.Architecture.IpcBufferRead.ipcBufferCapsOrBadgesWord 0}" ]
    ++ cnodeMintWordLines
    ++ errorPayloadLayoutLines

private def abiLayoutFixturePath : String := "tests/fixtures/abi_layout.expected"

private def runAbiLayoutFixtureCheck : IO Unit :=
  checkSharedFixture "WS-BP BP0.3 ABI layout table" abiLayoutFixturePath
    "rust/sele4n-abi/tests/conformance.rs" abiLayoutTableLines

-- ============================================================================
-- §11  WS-BP BP7.7 — the declassified badge, delivered
-- ============================================================================
--
-- SM9.C's data-carrying declassification is the one flow the kernel makes
-- visible on purpose, and in the wait-before-signal ordering its badge reaches
-- the waiter only through the return frame: the waiter blocked first, so its
-- own syscall returned nothing.  §9a shows the badge *staged*; this group runs
-- the whole path through the live entry — the waiter's `.notificationWait`, a
-- cleared sender's `.declassifySignal` on another core, the waiter's core
-- taking the `.reschedule` the signal posts — and reads what the context
-- restore hands the hardware.  A sentinel, or the waiter's own stale argument
-- spill, in that `x0` is a failure of this row, not of SM9.

/-- The declassified badge — deliberately not §9a's 42, so a scenario that
fell back to the plain signal path could not satisfy the assertions. -/
private def declassBadge : Nat := 0x5C

/-- The signaller's label: `kernelTrusted` (high confidentiality). -/
private def declassHigh : SecurityLabel := SecurityLabel.kernelTrusted

/-- The waiter's and the notification's label: `publicLabel` (low). -/
private def declassLow : SecurityLabel := SecurityLabel.publicLabel

/-- `trustedLabeling` with the signaller raised to `declassHigh`, the waiter and
the notification lowered to `declassLow`, and a declassification policy that
authorizes exactly that downgrade.  So the base lattice DENIES the signal's
first hop (high → low), the policy authorizes it, and the second hop (the
notification to its low waiter) is an ordinary flow — one record. -/
private def declassLabeling : LabelingContext :=
  { trustedLabeling with
      threadLabelOf := fun t =>
        if t = peerTid then declassHigh
        else if t = callerTid then declassLow
        else trustedLabeling.threadLabelOf t,
      objectLabelOf := fun o =>
        if o = ntfnId ∨ o = callerTid.toObjId then declassLow
        else trustedLabeling.objectLabelOf o,
      endpointLabelOf := fun o =>
        if o = ntfnId then declassLow else trustedLabeling.endpointLabelOf o,
      declassificationPolicy := { canDeclassify := (fun s d =>
        decide (s = embedLegacyLabel declassHigh) && decide (d = embedLegacyLabel declassLow)) } }

/-- The same labelling under the deny-all policy an unconfigured deployment
carries — the control that shows the badge is delivered BECAUSE the policy
authorized it. -/
private def declassDeniedLabeling : LabelingContext :=
  { declassLabeling with declassificationPolicy := { canDeclassify := fun _ _ => false } }

/-- One syscall through the live, bracketed entry step on `core`: the
dispatch, the caller's return staging, the local scheduling point and the
restore target, exactly as `syscallDispatchCrossCoreEntry` commits them. -/
private def entryStepOn (ctx : LabelingContext) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (sid : SyscallId) (msgInfoRaw capPtr x2 : UInt64) (st : SystemState) :=
  SeLe4n.Testing.dispatchCrossCoreBracketedStep ctx core
    (.ofRegisterFile { (default : SeLe4n.RegisterFile) with
      x0 := capPtr, x1 := sid.msgInfoWithLabel msgInfoRaw, x2 := x2, x7 := sid.syscall.word })
    st

/-- The end-to-end run: wait on the boot core, declassify-signal from core 1,
then the boot core takes the `.reschedule` the signal posted.  Returns the wait's
outcome, the signal's outcome and posted SGIs, the post-signal audit trail, and
what the boot core's restore hands the hardware. -/
private def declassifiedBadgeRun (ctx : LabelingContext) :
    Kernel.Architecture.SyscallOutcome × Kernel.Architecture.SyscallOutcome ×
      List (SeLe4n.Kernel.Concurrency.CoreId × SeLe4n.Kernel.Concurrency.SgiKind) ×
      List DeclassificationEvent × Option Kernel.Architecture.SyscallReturnFrame :=
  let (r1, st1) := entryStepOn ctx SeLe4n.Kernel.Concurrency.bootCoreId
    SyscallId.notificationWait 0 capPtrValue.toUInt64 0 twoThreadState
  -- The audit-trail capability invoked, the notification named as extra
  -- capability 0 (message info: one word, one extra capability).
  let st1 := SeLe4n.Testing.withSenderCapAddrs st1 peerTid #[SeLe4n.CPtr.ofNat declassCapPtr]
  let (r2, st2) := entryStepOn ctx core1 SyscallId.declassifySignal
    (({ length := 1, extraCaps := 1, label := 0 } : MessageInfo).encode.toUInt64)
    declassAuditCapPtr.toUInt64 forgedBadge.toUInt64 st1
  let st3 := ((SeLe4n.Kernel.rescheduleBracket 0).run st2).2
  -- The step reports the cores whose reschedule flag it raised as one word;
  -- these are the SGIs it fires (`fireRaisedReschedules_eq`).
  let sgis := (SeLe4n.Kernel.Concurrency.allCores.filter r2.2.1.get).map
    fun c => (c, SeLe4n.Kernel.Concurrency.SgiKind.reschedule)
  (r1.1, r2.1, sgis, st2.declassificationAuditLog,
    (SeLe4n.Kernel.Concurrency.restoreTargetAt st3 0).deliveredFrame?)

private def runDeclassifiedBadgeDeliveryWitnesses : IO Unit := do
  IO.println "-- §11 WS-BP BP7.7: the declassified badge reaches the waiter through the live restore"
  let (wait, signal, sgis, trail, delivered) := declassifiedBadgeRun declassLabeling
  assertBool "11: the waiter's own wait blocked — no frame of its own to read the badge from"
    (wait == .blocks)
  -- Issued as a Call: the empty reply writes x0 and x1, x2-x5 as trapped.
  assertBool "11: the declassifying signal succeeded as a unit syscall"
    (match signal with
     | .returns f => f.x0 == 0 && f.x1 == 0 && f.x2 == forgedBadge.toUInt64 && f.x3 == 0 &&
         f.x4 == 0 && f.x5 == 0
     | _ => false)
  assertBool "11: the fixture is a genuine downgrade — the base lattice denies high → low"
    (securityFlowsTo declassHigh declassLow == false)
  assertBool "11: the signal posted a .reschedule to the waiter's core, and only that"
    (sgis == [(SeLe4n.Kernel.Concurrency.bootCoreId, .reschedule)])
  assertBool "11: the trail carries exactly one record: high → low at the notification, by the signaller"
    (match trail with
     | [e] => decide (e.srcDomain = embedLegacyLabel declassHigh) &&
              decide (e.dstDomain = embedLegacyLabel declassLow) &&
              decide (e.targetObject = ntfnId) &&
              decide (e.actor.subject = peerTid)
     | _ => false)
  assertBool "11: the waiter resumes reading THAT badge in x0, with the success label in x1"
    (match delivered with
     | some f => f.x0 == declassBadge.toUInt64 && f.x1 == 0
     | none => false)
  assertBool "11: the delivered frame decodes as the badge, end to end"
    (match delivered with
     | some f => rustDecodeResponse (postTrapRegs f) == .ok declassBadge.toUInt64 #[0, 0, 0, 0]
     | none => false)
  assertBool "NEGATIVE: the delivered x0 is not the waiter's own stale cap ptr (the §3.5 hazard)"
    (match delivered with
     | some f => f.x0 != capPtrValue.toUInt64
     | none => false)
  -- CONTROL: the same run under the deny-all policy.  The signal is refused, the
  -- trail stays empty, nothing is posted, and the waiter's core has nothing to
  -- resume — which is what makes the positive run a statement about the policy.
  let (_, signalD, sgisD, trailD, deliveredD) := declassifiedBadgeRun declassDeniedLabeling
  assertBool "11 CONTROL: under the deny-all policy the signal is refused as a declassification denial"
    (signalD == .returns (Kernel.Architecture.errorFrame .declassificationDenied false))
  assertBool "11 CONTROL: ...no SGI is posted and no record is written"
    (sgisD.isEmpty && trailD.isEmpty)
  assertBool "11 CONTROL: ...and the waiter's core resumes no badge"
    (deliveredD.isNone)

-- ============================================================================
-- §12  WS-BP BP7.8 — message registers past the fourth, both directions
-- ============================================================================
--
-- The decode reads a sender's `MR4` onward out of its IPC buffer, and it read
-- them from the model's memory, which holds no thread's writes; and no delivery
-- wrote a receiver's.  So on hardware a message longer than four registers
-- arrived as its first four and whatever the model held.  This group runs a
-- seven-register send through the live dispatch between two threads whose IPC
-- buffers are mapped to RAM: the sender's three overflow words are read from
-- "RAM" (synced into the model as the entry does), and the receiver's are
-- recorded as user-word stores into its buffer, with the frame's length
-- counting them.

/-- The receiver's IPC-buffer frame (`callerTid`'s buffer at VA 4096). -/
private def rxBufferPA : Nat := 0x10_1000
/-- The sender's IPC-buffer frame (`peerTid`'s buffer at VA 8192). -/
private def txBufferPA : Nat := 0x10_2000
/-- Where each buffer's overflow slot 0 (message register 4) is: past the
`tag` word and the four `msg` words carried in registers. -/
private def rxOverflowPA : Nat :=
  rxBufferPA + 8 * Kernel.Architecture.IpcBufferRead.ipcBufferOverflowBaseWord
private def txOverflowPA : Nat :=
  txBufferPA + 8 * Kernel.Architecture.IpcBufferRead.ipcBufferOverflowBaseWord

/-- The three words the sender wrote past its four inline registers. -/
private def overflowWords : List UInt64 := [0x55, 0x66, 0x77]

/-- `twoThreadState` with both threads' IPC-buffer pages mapped to RAM, and that
RAM declared.  `rxWrite` is the receiver mapping's write permission — the
control that a read-only buffer receives nothing. -/
private def mappedBuffersState (rxWrite : Bool) : SystemState :=
  let root : SeLe4n.Model.VSpaceRoot :=
    { asid := SeLe4n.ASID.ofNat 7,
      mappings := SeLe4n.Kernel.RobinHood.RHTable.ofList
        [(SeLe4n.VAddr.ofNat 4096, (SeLe4n.PAddr.ofNat rxBufferPA, { read := true, write := rxWrite })),
         (SeLe4n.VAddr.ofNat 8192, (SeLe4n.PAddr.ofNat txBufferPA, { read := true, write := true }))] }
  let st := twoThreadState
  -- WS-SX SX6.6: each thread's buffer is in a frame of its own, found through
  -- the frame capability in its buffer slot (seL4's `lookupIPCBuffer`); the
  -- receiver's capability lets the kernel write only when `rxWrite`.
  let rxFrame : SeLe4n.ObjId := ⟨0x7FF1⟩
  let txFrame : SeLe4n.ObjId := ⟨0x7FF2⟩
  let bufCap (fr : SeLe4n.ObjId) (w : Bool) : Capability :=
    { target := .object fr,
      rights := SeLe4n.Model.AccessRightSet.ofList (if w then [.read, .write] else [.read]) }
  let withCap (objs : SeLe4n.Kernel.RobinHood.RHTable SeLe4n.ObjId KernelObject)
      (t : SeLe4n.ThreadId) (c : Capability) :=
    match objs.get? t.toObjId with
    | some (.tcb tcb) => objs.insert t.toObjId (.tcb { tcb with spaceCells := tcb.spaceCells.set 2 (some c) })
    | _ => objs
  let objs := withCap (withCap st.objects callerTid (bufCap rxFrame rxWrite)) peerTid (bufCap txFrame true)
  { st with
      objects := ((objs.insert callerVsp (.vspaceRoot root)).insert rxFrame
        (.frame { base := SeLe4n.PAddr.ofNat rxBufferPA })).insert txFrame
        (.frame { base := SeLe4n.PAddr.ofNat txBufferPA }),
      machine := { st.machine with
        memoryMap := [{ base := SeLe4n.PAddr.ofNat 0x10_0000, size := 0x10_0000, kind := .ram }] } }

/-- What the entry does before the decode: read the caller's overflow words
from RAM and write them into the model.  Here "RAM" is `overflowWords`. -/
private def syncSenderOverflow (st : SystemState) (msgInfo : UInt64) : SystemState :=
  let pairs := (Kernel.Architecture.IpcBufferRead.callerOverflowAddrs st peerTid msgInfo).zip
    overflowWords
  Kernel.Architecture.IpcBufferRead.syncUserWords st
    (Kernel.Architecture.IpcBufferRead.encodeWordPairs pairs) pairs.length

/-- A seven-register message: length 7 in the `MessageInfo` word. -/
private def sevenRegisters : UInt64 := 7

/-- The receiver blocks in `.receive`; the sender sends seven registers
(`1 2 3 4` inline, `overflowWords` in its buffer).  `sync` says whether the
sender's words were read from RAM first — the retired reading is `false`. -/
private def overflowSendRun (rxWrite sync : Bool) :
    Except KernelError (Kernel.Architecture.SyscallReturnFrame ×
      List Kernel.Architecture.PhysicalWrite × List SeLe4n.PAddr) := do
  let st0 := mappedBuffersState rxWrite
  let (out1, st1) ← dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
    endpointWait 0 epCapPtr.toUInt64 0 0 0 st0
  if out1 != .blocks then throw .illegalState
  let addrs := Kernel.Architecture.IpcBufferRead.callerOverflowAddrs st1 peerTid sevenRegisters
  let stS := if sync then syncSenderOverflow st1 sevenRegisters else st1
  let (_, st2) ← SeLe4n.Testing.dispatchOperationFromAbi trustedLabeling core1
    SyscallId.send epCapPtr.toUInt64 sevenRegisters 1 2 3 4 0
    0 0 0 0 stS
  pure (stagedFrame st2 callerTid, SeLe4n.Testing.pendingWrites st2, addrs)

/-- "RAM" at the sender's frame: its three overflow words at their slots. -/
private def senderRamWordAt (pa : SeLe4n.PAddr) : UInt64 :=
  if pa.toNat = txOverflowPA then 0x55
  else if pa.toNat = txOverflowPA + 8 then 0x66
  else if pa.toNat = txOverflowPA + 16 then 0x77
  else 0

/-- WS-ZA ZA5.2: the other arrival order.  The sender sends seven registers to
an endpoint with no receiver and blocks; then the receiver's entry reads from
"RAM" the words the entry resolves and receives.  `senderToo` says whether the
entry reads the blocked sender's slots as well as the caller's
(`rendezvousSenderOverflowAddrs`). -/
private def blockedSenderReceiveRun (senderToo : Bool) :
    Except KernelError (List Kernel.Architecture.PhysicalWrite × List SeLe4n.PAddr) := do
  let st0 := mappedBuffersState true
  let (out1, st1) ← SeLe4n.Testing.dispatchOperationFromAbi trustedLabeling core1
    SyscallId.send epCapPtr.toUInt64 sevenRegisters 1 2 3 4 0
    0 0 0 0 (syncSenderOverflow st0 sevenRegisters)
  if out1 != .blocks then throw .illegalState
  let addrs := Kernel.Architecture.IpcBufferRead.callerOverflowAddrs st1 callerTid 0 ++
    (if senderToo then
      Kernel.rendezvousSenderOverflowAddrs st1 callerTid SyscallId.receive.toNat.toUInt32
        epCapPtr.toUInt64
    else [])
  let pairs := addrs.map fun pa => (pa, senderRamWordAt pa)
  let stS := Kernel.Architecture.IpcBufferRead.syncUserWords st1
    (Kernel.Architecture.IpcBufferRead.encodeWordPairs pairs) pairs.length
  let (_, st2) ← dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
    endpointWait 0 epCapPtr.toUInt64 0 0 0 stS
  pure (SeLe4n.Testing.pendingWrites st2, addrs)

private def runOverflowDeliveryWitnesses : IO Unit := do
  IO.println "-- §12 WS-BP BP7.8: message registers past the fourth, read from and written to IPC buffers"
  match overflowSendRun true true with
  | .error e => assertBool s!"12: the overflow send runs (got .error {reprStr e})" false
  | .ok (frame, writes, addrs) => do
      assertBool "12: the sender's three overflow slots resolve to its RAM frame"
        (addrs == [SeLe4n.PAddr.ofNat txOverflowPA, SeLe4n.PAddr.ofNat (txOverflowPA + 8),
                   SeLe4n.PAddr.ofNat (txOverflowPA + 16)])
      assertBool "12: the receiver's inline window is the sender's first four registers"
        (frame.x2 == 1 && frame.x3 == 2 && frame.x4 == 3 && frame.x5 == 4)
      assertBool "12: the three words past the fourth are stored into the receiver's buffer, in order"
        (writes == [.storeUserWord (SeLe4n.PAddr.ofNat rxOverflowPA) 0x55,
                    .storeUserWord (SeLe4n.PAddr.ofNat (rxOverflowPA + 8)) 0x66,
                    .storeUserWord (SeLe4n.PAddr.ofNat (rxOverflowPA + 16)) 0x77])
      assertBool "12: ...and the frame's length counts them: seven registers delivered"
        ((SeLe4n.Model.MessageInfo.decode frame.x1.toNat).map (·.length) == some 7)
  -- CONTROL: the same send without the entry's RAM read — the retired reading.
  -- The decode reads the model's memory, which holds zeroes for the sender's
  -- frame, so what the receiver is handed is not what the sender wrote.
  match overflowSendRun true false with
  | .error e => assertBool s!"12 CONTROL: the unsynced send runs (got .error {reprStr e})" false
  | .ok (_, writes, _) =>
      assertBool "12 CONTROL: without the RAM read the receiver is handed the model's zeroes"
        (writes == [.storeUserWord (SeLe4n.PAddr.ofNat rxOverflowPA) 0, .storeUserWord (SeLe4n.PAddr.ofNat (rxOverflowPA + 8)) 0,
                    .storeUserWord (SeLe4n.PAddr.ofNat (rxOverflowPA + 16)) 0])
  -- THE SEAM: the same send through the atomic step the hardware entry commits
  -- surfaces the three stores to the runtime and commits a state that owes none.
  match dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
      endpointWait 0 epCapPtr.toUInt64 0 0 0 (mappedBuffersState true) with
  | .error e => assertBool s!"12 SEAM: the receive runs (got .error {reprStr e})" false
  | .ok (_, st1) => do
      let (r, stC) := SeLe4n.Testing.dispatchOperationCrossCoreStep trustedLabeling core1
        SyscallId.send epCapPtr.toUInt64 sevenRegisters 1 2 3 4 0
        0 0 0 0 (syncSenderOverflow st1 sevenRegisters)
      assertBool "12 SEAM: the step hands the runtime the three user-word stores"
        (SeLe4n.Testing.ledgerWrites r.2.2.2.2.2.2.1 == [.storeUserWord (SeLe4n.PAddr.ofNat rxOverflowPA) 0x55,
                             .storeUserWord (SeLe4n.PAddr.ofNat (rxOverflowPA + 8)) 0x66,
                             .storeUserWord (SeLe4n.PAddr.ofNat (rxOverflowPA + 16)) 0x77])
      assertBool "12 SEAM: ...and the state it commits owes no physical write"
        (SeLe4n.Testing.pendingWrites stC).isEmpty
  -- WS-ZA ZA5.2: the receive that takes a blocked sender reads the sender's
  -- overflow words from RAM at the rendezvous, as the send that meets a waiting
  -- receiver does.
  match blockedSenderReceiveRun true with
  | .error e => assertBool s!"12 BLOCKED SENDER: the send-then-receive runs (got .error {reprStr e})" false
  | .ok (writes, addrs) => do
      assertBool "12 BLOCKED SENDER: the receive's entry reads the blocked sender's three overflow slots"
        (addrs == [SeLe4n.PAddr.ofNat txOverflowPA, SeLe4n.PAddr.ofNat (txOverflowPA + 8),
                   SeLe4n.PAddr.ofNat (txOverflowPA + 16)])
      assertBool "12 BLOCKED SENDER: ...and the receiver is stored the words the sender wrote"
        (writes == [.storeUserWord (SeLe4n.PAddr.ofNat rxOverflowPA) 0x55,
                    .storeUserWord (SeLe4n.PAddr.ofNat (rxOverflowPA + 8)) 0x66,
                    .storeUserWord (SeLe4n.PAddr.ofNat (rxOverflowPA + 16)) 0x77])
  -- CONTROL: an entry that reads the caller's slots alone hands the receiver
  -- the model's zeroes, so the sender's read is what delivers its words.
  match blockedSenderReceiveRun false with
  | .error e => assertBool s!"12 BLOCKED SENDER CONTROL: the run (got .error {reprStr e})" false
  | .ok (writes, _) =>
      assertBool "12 BLOCKED SENDER CONTROL: without the sender's read the receiver is handed zeroes"
        (writes == [.storeUserWord (SeLe4n.PAddr.ofNat rxOverflowPA) 0,
                    .storeUserWord (SeLe4n.PAddr.ofNat (rxOverflowPA + 8)) 0,
                    .storeUserWord (SeLe4n.PAddr.ofNat (rxOverflowPA + 16)) 0])
  -- WS-ZA ZA5.2: the runs the entry reads are the slots the decode reads, one
  -- per contiguous stretch of a page.  The sender's three slots in one page are
  -- one run; a buffer two words short of a page end, the next page mapped at the
  -- physically following frame, is still two runs: a run never leaves its page.
  let st0 := mappedBuffersState true
  match st0.getTcb? peerTid with
  | some tcb =>
      let runs := Kernel.Architecture.IpcBufferRead.overflowRuns st0 tcb
        (Kernel.Architecture.IpcBufferRead.overflowStop sevenRegisters)
      assertBool "12 RUNS: three slots in one page are one run"
        (runs == [(SeLe4n.PAddr.ofNat txOverflowPA, 3)])
      assertBool "12 RUNS: ...naming exactly the slots the decode reads"
        (Kernel.Architecture.IpcBufferRead.expandRuns runs ==
          Kernel.Architecture.IpcBufferRead.callerOverflowAddrs st0 peerTid sevenRegisters)
      let tcbS := { tcb with ipcBuffer := SeLe4n.VAddr.ofNat (8192 + 4096 - 16 - 40) }
      let stS : SystemState :=
        match st0.objects[callerVsp]? with
        | some (.vspaceRoot root) =>
            let perms : SeLe4n.Model.PagePermissions := { read := true, write := true }
            let entry : SeLe4n.PAddr × SeLe4n.Model.PagePermissions :=
              (SeLe4n.PAddr.ofNat (txBufferPA + 4096), perms)
            let mappings' := root.mappings.insert (SeLe4n.VAddr.ofNat 12288) entry
            let root' := { root with mappings := mappings' }
            let objs := (st0.objects.insert callerVsp (.vspaceRoot root')).insert
              peerTid.toObjId (.tcb tcbS)
            { st0 with objects := objs }
        | _ => st0
      let runsS := Kernel.Architecture.IpcBufferRead.overflowRuns stS tcbS 3
      assertBool "12 RUNS: a buffer straddling a page boundary is two runs"
        (runsS == [(SeLe4n.PAddr.ofNat (txBufferPA + 4096 - 16), 2),
                   (SeLe4n.PAddr.ofNat (txBufferPA + 4096), 1)])
  | none => assertBool "12 RUNS: the sender's TCB exists" false
  -- WS-ZA ZA5.2: the entry's synced words replace the last entry's, and model
  -- memory is never written: a thousand entries carrying overflow words leave
  -- `memory` the closure it was and hold one message's words.
  let stR := (List.range 1000).foldl
    (fun st _ => syncSenderOverflow st sevenRegisters) (mappedBuffersState true)
  assertBool "12: repeated overflow entries hold one message's words"
    (stR.machine.entryWordCount == 3 && stR.machine.entryWordBytes.size == 48)
  assertBool "12: ...and the committed state drops them"
    (let stC := Kernel.Architecture.IpcBufferRead.clearUserWords stR
     stC.machine.entryWordCount == 0 && stC.machine.entryWordBytes.size == 0)
  assertBool "12: ...and leave model memory unwritten"
    ((List.range 3).all fun i =>
      Kernel.Architecture.readUInt64 stR.machine.memory (SeLe4n.PAddr.ofNat (txOverflowPA + 8 * i)) == 0)
  -- A fault message's width: thirteen words (`unknownSyscall`) staged for a woken
  -- handler write nine words past the fourth — the delivery is the one every
  -- wake shares, so a fault handler reads every word the model encodes.
  let st0 := mappedBuffersState true
  let thirteen : IpcMessage :=
    { registers := (Array.range 13).map (fun i => (SeLe4n.RegValue.ofNat (100 + i))) }
  let stW : SystemState :=
    match st0.objects[callerTid.toObjId]? with
    | some (.tcb tcb) =>
        let tcbW : TCB := (TCB.setIpcState { tcb with pendingMessage := some thirteen } .ready)
        { st0 with objects := st0.objects.insert callerTid.toObjId (.tcb tcbW) }
    | _ => st0
  let stD := Kernel.Architecture.stageWokenDelivery stW (some callerTid) 0
  assertBool "12: a thirteen-word delivery stores its nine words past the fourth"
    (SeLe4n.Testing.pendingWrites stD ==
      (List.range 9).map (fun i => Kernel.Architecture.PhysicalWrite.storeUserWord
        (SeLe4n.PAddr.ofNat (rxOverflowPA + 8 * i)) (104 + i).toUInt64))
  assertBool "12: ...and the handler's frame reports thirteen"
    ((SeLe4n.Model.MessageInfo.decode (stagedFrame stD callerTid).x1.toNat).map (·.length) == some 13)
  -- CONTROL: a receiver whose buffer is read-only receives only the inline four.
  match overflowSendRun false true with
  | .error e => assertBool s!"12 CONTROL: the read-only send runs (got .error {reprStr e})" false
  | .ok (frame, writes, _) => do
      assertBool "12 CONTROL: a read-only receiver buffer is written nothing"
        (writes.isEmpty)
      assertBool "12 CONTROL: ...and its frame's length is the inline four, not seven"
        ((SeLe4n.Model.MessageInfo.decode frame.x1.toNat).map (·.length) == some 4)

-- ============================================================================
-- §13  seL4-MCS notification scheduling-context donation and return, through
--      the dispatch
-- ============================================================================

/-- The context bound to the fixture's notification (seL4's `ntfnSchedContext`). -/
private def ntfnScId : SeLe4n.SchedContextId := ⟨910⟩

/-- A context the caller holds as its own, for the call-take's donation. -/
private def callerOwnScId : SeLe4n.SchedContextId := ⟨912⟩

/-- `st` with the notification bound to `holder` (seL4's `tcbBoundNotification`)
and to context `ntfnScId`; `holder` holds the context, the context naming it
back, when `holds`, and the context serves no thread otherwise.  The context is
`isActive`, so a return that cleared it (an unbind) is told from seL4's. -/
private def withNotificationContext (st : SystemState) (holder : SeLe4n.ThreadId)
    (holds : Bool) : SystemState :=
  let sc : SchedContext := { SeLe4n.Kernel.SchedContext.empty ntfnScId with
    boundThreadCode := if holds then holder.val + 1 else 0,
    notificationCode := ntfnId.val + 1, isActive := true }
  let st1 := { st with objects := st.objects.insert ntfnScId.toObjId (.schedContext sc) }
  let bindNtfn (n : Notification) : Notification :=
    { n with boundTCBCode := holder.val + 1, schedContextCode := ntfnScId.val + 1 }
  let st2 := match st1.getNotification? ntfnId with
    | some n => { st1 with objects := st1.objects.insert ntfnId (.notification (bindNtfn n)) }
    | none => st1
  st2.updateTcb holder fun t => { t with
    boundNotificationCode := ntfnId.val + 1,
    scBindingScCode := if holds then ntfnScId.val + 1 else 0, scBindingOwnerCode := 0 }

/-- `st` with `tid` holding context `s` of its own, the context naming it back. -/
private def withOwnContext (st : SystemState) (tid : SeLe4n.ThreadId)
    (s : SeLe4n.SchedContextId) : SystemState :=
  let sc : SchedContext := { SeLe4n.Kernel.SchedContext.empty s with
    boundThreadCode := tid.val + 1, isActive := true }
  let st1 := { st with objects := st.objects.insert s.toObjId (.schedContext sc) }
  st1.updateTcb tid fun t => { t with scBindingScCode := s.val + 1, scBindingOwnerCode := 0 }

/-- `twoThreadState` with the reply object the shared reply capability names,
answering no caller: a reply-receive through it replies to nobody and receives. -/
private def twoThreadReplyState : SystemState :=
  let r : Reply := { replyId := replyRid }
  { twoThreadState with objects := twoThreadState.objects.insert replyRid.toObjId (.reply r) }

/-- `tid` holds `s` as its own and `s` names it back. -/
private def holdsBoth (st : SystemState) (tid : SeLe4n.ThreadId) (s : SeLe4n.SchedContextId) :
    Bool :=
  (st.getTcb? tid).any (fun t => decide (t.schedContextBinding = .bound s)) &&
    (st.getSchedContext? s).any (fun sc => decide (sc.boundThread = some tid))

/-- seL4's return: `tid` holds no context, `s` serves no thread, and `s` keeps
its `isActive` — seL4's `maybeReturnSchedContext` writes the two links alone. -/
private def returnedBoth (st : SystemState) (tid : SeLe4n.ThreadId) (s : SeLe4n.SchedContextId) :
    Bool :=
  (st.getTcb? tid).any (fun t => t.scBindingScCode == 0 && t.scBindingOwnerCode == 0) &&
    (st.getSchedContext? s).any (fun sc => decide (sc.boundThread = none) && sc.isActive)

/-- Donation on `sendSignal`'s wake: the caller, holding no context, blocks on
its bound notification (the return's guard fails: nothing written), and the
peer's signal wakes it and donates the notification's context. -/
private def donateOnSignalScenario : Except KernelError (SystemState × SystemState) := do
  let st0 := withNotificationContext twoThreadState callerTid false
  let (out1, st1) ← dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
    SyscallId.notificationWait 0 capPtrValue.toUInt64 0 0 0 st0
  if out1 != .blocks then throw .illegalState
  let (_, st2) ← dispatchFromAbiOn core1
    SyscallId.notificationSignal 1 capPtrValue.toUInt64 0 0 0 st1
  pure (st1, st2)

/-- Donation on `completeSignal` (a `Wait` finding a word): the peer signals
first, then the caller's `Wait` consumes the word and takes the context. -/
private def donateOnWaitScenario :
    Except KernelError (Kernel.Architecture.SyscallOutcome × SystemState) := do
  let st0 := withNotificationContext twoThreadState callerTid false
  let (_, st1) ← dispatchFromAbiOn core1
    SyscallId.notificationSignal 1 capPtrValue.toUInt64 0 0 0 st0
  dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
    SyscallId.notificationWait 0 capPtrValue.toUInt64 0 0 0 st1

/-- Return on `receiveSignal`'s block: the caller holds the notification's
context and waits on the idle notification. -/
private def returnOnWaitScenario :
    Except KernelError (Kernel.Architecture.SyscallOutcome × SystemState) :=
  dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
    SyscallId.notificationWait 0 capPtrValue.toUInt64 0 0 0
    (withNotificationContext twoThreadState callerTid true)

/-- Donation on a receive completing its bound notification (`receiveIPC`'s
`completeSignal`): the peer signals, then the caller's receive on the endpoint
takes the word and the context. -/
private def donateOnReceiveScenario :
    Except KernelError (Kernel.Architecture.SyscallOutcome × SystemState) := do
  let st0 := withNotificationContext twoThreadState callerTid false
  let (_, st1) ← dispatchFromAbiOn core1
    SyscallId.notificationSignal 1 capPtrValue.toUInt64 0 0 0 st0
  dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
    endpointWait 0 epCapPtr.toUInt64 0 0 0 st1

/-- Return on a blocking receive that blocks (`receiveIPC`'s
`maybeReturnSchedContext`, then the block). -/
private def returnOnReceiveBlockScenario :
    Except KernelError (Kernel.Architecture.SyscallOutcome × SystemState) :=
  dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
    endpointWait 0 epCapPtr.toUInt64 0 0 0
    (withNotificationContext twoThreadState callerTid true)

/-- Return on a blocking receive that takes a parked send: seL4 returns the
context before it looks at the endpoint. -/
private def returnOnReceiveTakeScenario :
    Except KernelError (Kernel.Architecture.SyscallOutcome × SystemState) := do
  let st0 := withNotificationContext twoThreadState callerTid true
  let (out1, st1) ← dispatchFromAbiOn core1
    SyscallId.send 2 epCapPtr.toUInt64 7 8 0 st0
  if out1 != .blocks then throw .illegalState
  dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
    endpointWait 0 epCapPtr.toUInt64 0 0 0 st1

/-- A bound replier's reply-receive that blocks: the peer holds the
notification's context, replies to the blocked caller and blocks on the empty
endpoint. -/
private def replyRecvReturnBlockScenario :
    Except KernelError (Kernel.Architecture.SyscallOutcome × SystemState) :=
  dispatchReplyRecvOn core1 2 epCapPtr.toUInt64 replyCapPtr.toUInt64 21 22
    (withNotificationContext replyPendingState peerTid true)

/-- A bound replier's reply-receive that takes a parked send. -/
private def replyRecvReturnTakeScenario :
    Except KernelError (Kernel.Architecture.SyscallOutcome × SystemState) := do
  let st0 := withNotificationContext twoThreadReplyState peerTid true
  let (out1, st1) ← dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
    SyscallId.send 2 epCapPtr.toUInt64 7 8 0 st0
  if out1 != .blocks then throw .illegalState
  dispatchReplyRecvOn core1 0 epCapPtr.toUInt64 replyCapPtr.toUInt64 0 0 st1

/-- A bound replier's reply-receive that takes a parked call: the return runs
first, so the replier holds no context and the caller's is donated to it
(seL4-MCS `reply_push`'s `canDonate`). -/
private def replyRecvReturnCallTakeScenario :
    Except KernelError (Kernel.Architecture.SyscallOutcome × SystemState) := do
  let st0 := withOwnContext (withNotificationContext twoThreadReplyState peerTid true)
    callerTid callerOwnScId
  let (out1, st1) ← dispatchFromAbiOn SeLe4n.Kernel.Concurrency.bootCoreId
    SyscallId.call 2 epCapPtr.toUInt64 7 8 0 st0
  if out1 != .blocks then throw .illegalState
  dispatchReplyRecvOn core1 0 epCapPtr.toUInt64 replyCapPtr.toUInt64 0 0 st1

private def runNotificationDonationDispatchWitnesses : IO Unit := do
  IO.println "-- §13 notification scheduling-context donation and return, through the dispatch"
  match donateOnSignalScenario with
  | .error e => assertBool s!"13a: the wait and the signal dispatch (got .error {reprStr e})" false
  | .ok (st1, st2) => do
      assertBool "13a: a waiter holding no context returns nothing when it blocks"
        ((st1.getTcb? callerTid).any (fun t => t.scBindingScCode == 0) &&
          (st1.getSchedContext? ntfnScId).any (fun sc => decide (sc.boundThread = none)))
      assertBool "13a: the signal's wake donates the notification's context to the waiter"
        (holdsBoth st2 callerTid ntfnScId)
  match donateOnWaitScenario with
  | .ok (.returns frame, st) =>
      assertBool "13b: a Wait consuming a word takes the notification's context"
        (holdsBoth st callerTid ntfnScId && frame.x0 == signalledBadge.toUInt64)
  | _ => assertBool "13b: a Wait on an active notification returns a frame" false
  match returnOnWaitScenario with
  | .ok (.blocks, st) =>
      assertBool "13c: a blocking Wait returns its context, both links cleared, isActive kept"
        (returnedBoth st callerTid ntfnScId)
  | _ => assertBool "13c: a Wait on an idle notification blocks" false
  match donateOnReceiveScenario with
  | .ok (.returns frame, st) =>
      assertBool "13d: a receive completing its bound notification takes the context"
        (holdsBoth st callerTid ntfnScId && frame.x0 == signalledBadge.toUInt64)
  | _ => assertBool "13d: a receive on an active bound notification returns a frame" false
  match returnOnReceiveBlockScenario with
  | .ok (.blocks, st) =>
      assertBool "13e: a blocking receive that blocks returns its context"
        (returnedBoth st callerTid ntfnScId &&
          (st.getTcb? callerTid).any (fun t => t.ipcState == .blockedOnReceive epId))
  | _ => assertBool "13e: a receive on an empty endpoint blocks" false
  match returnOnReceiveTakeScenario with
  | .ok (.returns frame, st) =>
      assertBool "13f: a blocking receive that takes a send returns its context first"
        (returnedBoth st callerTid ntfnScId && frame.x2 == 7 && frame.x3 == 8)
  | _ => assertBool "13f: a receive on a parked send returns the message frame" false
  match replyRecvReturnBlockScenario with
  | .ok (.blocks, st) =>
      assertBool "13g: a bound replier's blocking reply-receive returns its context"
        (returnedBoth st peerTid ntfnScId &&
          (st.getTcb? callerTid).any (fun t => t.ipcState == .ready))
  | _ => assertBool "13g: a reply-receive on an empty endpoint blocks the replier" false
  match replyRecvReturnTakeScenario with
  | .ok (.returns frame, st) =>
      assertBool "13h: a bound replier's reply-receive taking a send returns its context"
        (returnedBoth st peerTid ntfnScId && frame.x2 == 7 && frame.x3 == 8)
  | .ok (_, _) => assertBool "13h: the reply-receive on a parked send returns a frame" false
  | .error e => assertBool s!"13h: the reply-receive dispatches (got .error {reprStr e})" false
  match replyRecvReturnCallTakeScenario with
  | .ok (.returns frame, st) =>
      assertBool "13i: a bound replier's reply-receive taking a call returns its context"
        ((st.getSchedContext? ntfnScId).any (fun sc => decide (sc.boundThread = none) && sc.isActive))
      assertBool "13i: ...and takes the caller's context by donation"
        ((st.getTcb? peerTid).any (fun t =>
            decide (t.schedContextBinding = .donated callerOwnScId callerTid)) &&
          frame.x2 == 7 && frame.x3 == 8)
  | .ok (_, _) => assertBool "13i: the reply-receive on a parked call returns a frame" false
  | .error e => assertBool s!"13i: the reply-receive dispatches (got .error {reprStr e})" false

-- ============================================================================
-- Runner
-- ============================================================================

def runSyscallReturnAbiChecks : IO Unit := do
  IO.println "===================================================="
  IO.println "Syscall return ABI suite (WS-RA)"
  IO.println "RA.E.1 witnesses, INVERTED at the flip: each scenario"
  IO.println "asserted the defect pre-migration and now asserts the"
  IO.println "seL4 convention; the inversion diff is the workstream's"
  IO.println "evidence that it fixed something observable."
  IO.println "===================================================="
  runUnitReturnWitness
  runBadgeDeliveryWitness
  runFullWidthBadgeWitness
  runBlockedOutcomeWitness
  runBlockedWaiterStagingWitnesses
  runAuditReadEndToEnd
  runDeclassifiedBadgeDeliveryWitnesses
  runOverflowDeliveryWitnesses
  runNotificationDonationDispatchWitnesses
  runTraceFixtureCheck
  runReturnShapeFixtureCheck
  runAbiLayoutFixtureCheck
  IO.println "===================================================="
  IO.println "All syscall-return-ABI checks PASS (post-flip convention holds)."

end SeLe4n.Testing.SyscallReturnAbi

def main : IO Unit :=
  SeLe4n.Testing.SyscallReturnAbi.runSyscallReturnAbiChecks
