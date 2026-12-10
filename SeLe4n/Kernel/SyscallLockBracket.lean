-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

-- WS-RR RR7.12: PRODUCTION.  The entry's own decode and the operands the live
-- syscall seam's footprint is resolved from.  `SeLe4n/Kernel/SyscallDispatchEntry.lean`
-- is the consumer; since WS-LS LS2.4 the bracket that runs the dispatch inside
-- the footprint is the seam's `BracketSpec` there (`syscallDispatchBracket`).

import SeLe4n.Kernel.Concurrency.Locks.LockSetForSyscall
import SeLe4n.Platform.FFI

/-!
# WS-RR RR7.12 — the declared footprint, at the live syscall seam

SM3 built the per-object lock discipline and RR7.10/RR7.11 built the resolver
that turns *the syscall the dispatcher is about to run* into *the lock set that
syscall's footprint needs*.  What was still missing is the consumer: nothing on
the live path acquired a declared footprint except the raw `.tcbSuspend` seam,
so "per-object reader-writer fine locks" described one arm of thirty-five.

This module supplies it.  Three pieces, in the order the seam runs them.

## 1.  The entry's own decode, named once

`abiEntryPlan` is the prefix `syscallDispatchFromAbi` performs before it
dispatches: the ABI consistency check, the labeling-context guard, the caller
read off the executing core, the register spill into that caller's TCB, the
register-context read and the state-aware argument decode.  It returns the caller, the decode and **the state the dispatch runs
on** — and `abiEntryPlan_dispatches` is the anti-drift tie: whenever the plan
yields a triple, `syscallDispatchFromAbi` *is* `dispatchSyscallChecked` at that
same caller, that same decode and that same state.

Named once rather than recomputed, because a footprint resolved from a decode
the dispatch does not use is a footprint for a different operation — the defect
`declaredLockSetForEntry_binds_decode` exists to exclude, one layer down.

## 2.  The operands, from the capability the decode addresses

`abiEntryLockOperands` resolves the capability exactly as `dispatchSyscallChecked`
builds its `SyscallGate` — same root, same depth, same required right — and turns
its target into `SyscallLockOperands`.  It is fail-closed four times over:

* the caller must resolve to a TCB with a CNode root, since the footprint's CNode
  member *is* that root;
* the resolution must be **single-level** (`rootCapGuardSize tcb +
  rootCn.radixWidth = 64`, and the resolved reference must land in the root).  A multi-level
  walk selects the target through interior CNodes the footprint holds no lock on,
  so a concurrent writer could redirect the resolution without conflicting with
  the declared set.  A `LockSet` is capped at `maxLockSetSize` and a CSpace path
  is not, so locking the path is not expressible and refusing is the honest
  answer;
* the capability must resolve, at the rights the syscall requires;
* a thread-directed target must pass `ThreadId.toValid?`, the sentinel guard the
  live arm applies before its handler runs.

`none` at any step means no operands, hence no footprint, hence the fallback.

## 3.  The bracket

The bracket that runs the dispatch inside this footprint is the seam's
`BracketSpec` (`syscallDispatchBracket`, `SyscallDispatchEntry.lean`, WS-LS
LS2.4): `declared` is `declaredUnifiedLockSetForAbiEntry` over the decode above,
`step` is the seam's atomic step, and `covers` is
`syscallDispatchCrossCoreStep_coversWrites` (WS-LS LS2.3).  The word-level
revalidating bracket this module carried until then (`runUnderDeclaredLockSet`:
resolve, acquire, re-resolve at the acquired state, refuse on change, unwind)
is deleted with the lock words it wrote.  The footprint is a proof obligation
over the ghost lock table, not a runtime acquire, so there is nothing to
re-resolve and no refusal arm; a syscall whose footprint is undeclared runs the
same step as one whose footprint is.  The guard the refusal answered holds by
construction under the entry lock (`BracketSpec.guard_of_unheld`).
`SeLe4n/Kernel/InformationFlow/FineLockFlow.lean` carries the staged model of
the revalidating shape and the theorems about its information-flow behaviour.

## What this does *not* change

The lock granularity that matters for concurrency is the granularity of the
**commit**, and `Platform.FFI.modifyGetKernelState` is still one global
read-modify-write over a single `SystemState`.  So the SM5.I kernel-entry ticket
lock stays, and what this buys is the model-level property the SM3 theorems were
always about: the transition the kernel runs runs inside its declared footprint.
See `rust/sele4n-hal/src/kernel_entry.rs`.
-/

namespace SeLe4n.Kernel

open SeLe4n
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId LockSet lockSetForSyscall SyscallLockOperands)

-- ============================================================================
-- §1  The entry's own decode, named once
-- ============================================================================

/-- **WS-RR RR7.12**: the prefix `Platform.FFI.syscallDispatchFromAbi` runs
before it dispatches, as a value.

Returns the caller, the decoded syscall, and **the state the dispatch runs on** —
the register-spilled state, not the entry's raw pre-state.  Every rejection the prefix can take is a `none` here, so a plan that
resolves is a syscall that will reach `dispatchSyscallChecked`.

The point of naming it is `abiEntryPlan_dispatches` below: a footprint resolved
from a decode the dispatch does not use is a footprint for a different
operation. -/
def abiEntryPlan (ctx : LabelingContext) (executingCore : CoreId)
    (syscallId : UInt32) (x0 x1 x2 x3 x4 x5 x6 : UInt64) (st : SystemState) :
    Option (SeLe4n.ThreadId × SyscallDecodeResult × SystemState) :=
  if isInsecureDefaultContext ctx then none
  else
    match st.scheduler.currentOnCore executingCore with
    | none => none
    | some tid =>
      if isIdleThreadId tid then none else
      let stRegs := Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6
      match lookupThreadRegisterContext tid stRegs with
      | .error _ => none
      | .ok (regs, _) =>
        match SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
                (threadOperationCode stRegs tid SeLe4n.arm64DefaultLayout regs)
                stRegs tid SeLe4n.arm64DefaultLayout regs 32 with
        | .error _ => none
        | .ok decoded =>
          some (tid, decoded, stRegs)

/-- **WS-RR RR7.12 (the anti-drift tie)**: whenever the plan resolves, the live
ABI dispatch **is** `dispatchSyscallChecked` at that caller, that decode and
that state.

This is what makes a footprint resolved from `abiEntryPlan` a footprint for the
operation the kernel executes.  A new validation step in the prefix, or a
normalisation applied to the decode, stops this elaborating rather than silently
leaving the bracket around a different syscall. -/
theorem abiEntryPlan_dispatches (ctx : LabelingContext) (executingCore : CoreId)
    (syscallId : UInt32) (x0 x1 x2 x3 x4 x5 : UInt64)
    (x6 elr spsr spEl0 x30 : UInt64) (st : SystemState)
    (tid : SeLe4n.ThreadId) (decoded : SyscallDecodeResult) (stSpilled : SystemState)
    (h : abiEntryPlan ctx executingCore syscallId x0 x1 x2 x3 x4 x5 x6 st
          = some (tid, decoded, stSpilled)) :
    Platform.FFI.syscallDispatchFromAbi ctx executingCore syscallId
        x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st
      = (match dispatchSyscallChecked ctx decoded tid executingCore stSpilled with
         | .error ke =>
             match Platform.FFI.syscallCapFaultAt ctx SeLe4n.arm64DefaultLayout
                 (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
                 (cancelReceiveBusyReply ctx executingCore
                   (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6))
                 tid ke with
             | some fault =>
                 if Platform.FFI.syscallDropsFault syscallId fault then
                   .ok (.resumes, Platform.FFI.recordDroppedFault ctx executingCore
                     (Platform.FFI.seamOperationCode
                       (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid)
                     tid x0 fault
                     (cancelReceiveBusyReply ctx executingCore
                       (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)))
                 else
                 .ok (.faulted,
                      Platform.FFI.deliverSyscallCapFault ctx executingCore
                        (cancelReceiveBusyReply ctx executingCore
                          (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6))
                        tid fault
                        (Platform.FFI.syscallWindow syscallId x0 x1 x2 x3 x4 x5
                          x6 spEl0 x30) elr spsr)
             | none =>
                 if syscallId = Syscall.call.number.toUInt32 ∨ ke.isInternal = true then
                 .ok (Architecture.SyscallOutcome.ofRefusal ke (.returns (Architecture.errorFrameFor
                        (cancelReceiveBusyReply ctx executingCore
                          (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6))
                        tid ke.abi)),
                      Platform.FFI.recordSyscallRefusal ctx executingCore
                        (Platform.FFI.seamOperationCode
                          (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid)
                        tid ke x0
                        (Architecture.recordErrorOverflow
                          (cancelReceiveBusyReply ctx executingCore
                            (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6))
                          tid ke.abi))
                 else
                 .ok (Architecture.SyscallOutcome.ofRefusal ke .resumes,
                      Platform.FFI.recordSyscallRefusal ctx executingCore
                        (Platform.FFI.seamOperationCode
                          (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid)
                        tid ke x0
                        (cancelReceiveBusyReply ctx executingCore
                          (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)))
         | .ok ((), st') =>
             .ok (Platform.FFI.syscallOkOutcome syscallId
               (Platform.FFI.seamOperationCode
                 (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid)
               st' tid (Platform.FFI.syscallEntryInternalCode ctx executingCore
                 (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)), st')) := by
  unfold abiEntryPlan at h
  unfold Platform.FFI.syscallDispatchFromAbi
  by_cases hCtx : isInsecureDefaultContext ctx
  · rw [if_pos hCtx] at h; exact absurd h (by simp)
  · rw [if_neg hCtx] at h
    cases hCur : st.scheduler.currentOnCore executingCore with
    | none => rw [hCur] at h; exact absurd h (by simp)
    | some tid' =>
      rw [hCur] at h
      simp only at h
      by_cases hI : isIdleThreadId tid' = true
      · rw [if_pos hI] at h; exact absurd h (by simp)
      rw [if_neg hI] at h
      cases hRegs : lookupThreadRegisterContext tid'
          (Platform.FFI.writeFfiRegistersToTcb st tid' syscallId x0 x1 x2 x3 x4 x5 x6) with
      | error e => rw [hRegs] at h; exact absurd h (by simp)
      | ok regsPair =>
        obtain ⟨regs, _⟩ := regsPair
        rw [hRegs] at h
        simp only at h
        cases hDec : SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
            (threadOperationCode
              (Platform.FFI.writeFfiRegistersToTcb st tid' syscallId x0 x1 x2 x3 x4 x5 x6)
              tid' SeLe4n.arm64DefaultLayout regs)
            (Platform.FFI.writeFfiRegistersToTcb st tid' syscallId x0 x1 x2 x3 x4 x5 x6)
            tid' SeLe4n.arm64DefaultLayout regs 32 with
        | error e => rw [hDec] at h; exact absurd h (by simp)
        | ok decoded' =>
          rw [hDec] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hTid, hDecoded, hFilled⟩ := h
          subst hTid; subst hDecoded; subst hFilled
          -- `syscallEntryChecked` reads the caller off the **spilled** state;
          -- the spill frames the scheduler, so it reads the same caller.
          have hSched := Platform.FFI.writeFfiRegistersToTcb_scheduler st tid'
            syscallId x0 x1 x2 x3 x4 x5 x6
          simp only [syscallEntryChecked, hCtx, hSched, hCur, hI, hRegs, hDec,
            Bool.false_eq_true, if_false]
          rfl

/-- **WS-LS LS2.3**: the plan, component by component — the caller is the
executing core's current thread, the decode is of the caller's spilled register
file at the spilled state, and the state the dispatch runs on is that spilled
state.  What the seam coverage proof
reads to carry a claim from the dispatch state back to the entry state. -/
theorem abiEntryPlan_components (ctx : LabelingContext) (executingCore : CoreId)
    (syscallId : UInt32) (x0 x1 x2 x3 x4 x5 x6 : UInt64) (st : SystemState)
    (tid : SeLe4n.ThreadId) (decoded : SyscallDecodeResult) (stSpilled : SystemState)
    (h : abiEntryPlan ctx executingCore syscallId x0 x1 x2 x3 x4 x5 x6 st
          = some (tid, decoded, stSpilled)) :
    st.scheduler.currentOnCore executingCore = some tid ∧
      ∃ tcb : TCB,
        (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6).getObject?
            tid.toObjId = some (.tcb tcb) ∧
        SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
          (threadOperationCode
            (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid
            SeLe4n.arm64DefaultLayout tcb.registerContext)
          (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid
          SeLe4n.arm64DefaultLayout tcb.registerContext 32 = .ok decoded ∧
        stSpilled = Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6 := by
  unfold abiEntryPlan at h
  by_cases hCtx : isInsecureDefaultContext ctx
  · rw [if_pos hCtx] at h; exact absurd h (by simp)
  · rw [if_neg hCtx] at h
    cases hCur : st.scheduler.currentOnCore executingCore with
    | none => rw [hCur] at h; exact absurd h (by simp)
    | some tid' =>
      rw [hCur] at h
      simp only at h
      by_cases hI : isIdleThreadId tid' = true
      · rw [if_pos hI] at h; exact absurd h (by simp)
      rw [if_neg hI] at h
      cases hRegs : lookupThreadRegisterContext tid'
          (Platform.FFI.writeFfiRegistersToTcb st tid' syscallId x0 x1 x2 x3 x4 x5 x6) with
      | error e => rw [hRegs] at h; exact absurd h (by simp)
      | ok regsPair =>
        obtain ⟨regs, _⟩ := regsPair
        rw [hRegs] at h
        simp only at h
        cases hDec : SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
            (threadOperationCode
              (Platform.FFI.writeFfiRegistersToTcb st tid' syscallId x0 x1 x2 x3 x4 x5 x6)
              tid' SeLe4n.arm64DefaultLayout regs)
            (Platform.FFI.writeFfiRegistersToTcb st tid' syscallId x0 x1 x2 x3 x4 x5 x6)
            tid' SeLe4n.arm64DefaultLayout regs 32 with
        | error e => rw [hDec] at h; exact absurd h (by simp)
        | ok decoded' =>
          rw [hDec] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hTid, hDecoded, hFilled⟩ := h
          subst hTid; subst hDecoded; subst hFilled
          refine ⟨rfl, ?_⟩
          unfold lookupThreadRegisterContext at hRegs
          split at hRegs
          · rename_i tcb hTcb
            simp only [Except.ok.injEq, Prod.mk.injEq] at hRegs
            obtain ⟨hR, _⟩ := hRegs
            subst hR
            exact ⟨tcb, hTcb, hDec, rfl⟩
          · exact absurd hRegs (by simp)
          · exact absurd hRegs (by simp)

-- ============================================================================
-- §2  The operands, from the capability the decode addresses
-- ============================================================================

/-- **WS-RR RR7.12**: the caller's TCB and root CNode, under the single-level
resolution guard.

Returns the `SyscallGate` `dispatchSyscallChecked` builds — same root, same
depth, same required right — paired with the caller's TCB, or `none` where a
footprint must not be declared.

The guard is the root capability's guard size plus the root CNode's radix
being 64 (`rootCapGuardSize`), together with the resolved reference landing
back in the root.  `resolveAddressBits` consumes the capability's guard and the
CNode's radix per hop and recurses while address bits remain, so a root that
consumes all 64 bits cannot descend at all — checking the final `ref.cnode`
alone would accept a path that leaves the root and cycles back to it, and the
lookup would still have read an unlocked child CNode on the way.

Why refuse rather than widen: the footprint's only CNode member is the caller's
**root** (every `lockSet_*` takes one `cnodeRootObjId`), a `LockSet` is capped at
`maxLockSetSize`, and a CSpace path is bounded only by the address width.  So a
multi-level resolution cannot be covered by any declared footprint, and a
declared footprint that does not cover the read selecting its own target is the
false footprint this whole family exists to refuse.  A refused entry declares
nothing and the seam keeps the coarser serialisation it already has. -/
def abiEntryGate (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId) (s : SystemState) :
    Option (TCB × SyscallGate) :=
  match s.getTcb? tid with
  | none => none
  | some tcb =>
    match s.getCNode? tcb.cspaceRoot with
    | none => none
    | some rootCn =>
      if rootCapGuardSize tcb + rootCn.radixWidth ≠ 64 then none
      else
        match lookupSlot tcb decoded.capAddr s with
        | .error _ => none
        | .ok ref =>
          if ref.cnode ≠ tcb.cspaceRoot then none
          else
            some (tcb,
              { callerId := tid, cspaceRootCap := tcb.spaceCells[0],
                capAddr := decoded.capAddr,
                requiredRight := syscallRequiredRight decoded.syscallId })

/-- **WS-RR RR8.12 Cut C4b**: the gate's CSpace root is the caller's own, and the
TCB it returns is the one the state holds at the caller.

Needed by the scheduler domain, which reads a receiver's `cspaceRoot` off the
state rather than off the gate: `schedLockSet_replyRecvTransferOnCore` takes the
root the capability installation walks, the live `.replyRecv` arm hands it
`gate.cspaceRoot`, and `declaredSchedulerLockSetForAbiEntry` resolves it through
`st.getTcb? ops.caller`.  This is what makes those one lookup rather than two
readings of the same question — the shape that would let the footprint name a
root the transition does not install through. -/
theorem abiEntryGate_cspaceRoot (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (s : SystemState) (tcb : TCB) (gate : SyscallGate)
    (h : abiEntryGate decoded tid s = some (tcb, gate)) :
    s.getTcb? tid = some tcb ∧ gate.cspaceRoot = tcb.cspaceRoot ∧ gate.callerId = tid := by
  unfold abiEntryGate at h
  cases hTcb : s.getTcb? tid with
  | none => rw [hTcb] at h; exact absurd h (by simp)
  | some tcb' =>
      rw [hTcb] at h
      simp only at h
      split at h
      · exact absurd h (by simp)
      · rename_i rootCn hRoot
        split at h
        · exact absurd h (by simp)
        · split at h
          · exact absurd h (by simp)
          · rename_i ref hRef
            split at h
            · exact absurd h (by simp)
            · obtain ⟨hT, hG⟩ := Prod.mk.injEq .. ▸ Option.some.inj h
              subst hT
              subst hG
              exact ⟨rfl, rfl, rfl⟩

/-- WS-SX SX6.1: **every lookup an invocation with a declared footprint makes
through the caller's CSpace reads only the caller's root CNode** — the invoked
capability's and each extra capability's (seL4's `lookupExtraCaps`).  The gate
is declared only for a root whose guard and radix take all 64 bits
(`abiEntryGate`), so each lookup resolves in one hop
(`lookupSlot_single_level_read`): it answers the same on any state that agrees
on the root CNode, and a slot it finds is in the root.  The root is the one
CNode every declared footprint read-locks, so the extra capabilities' lookups
need no lock of their own and add nothing to `maxLockSetSize`. -/
theorem abiEntryGate_lookupSlot_root (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (s : SystemState) (tcb : TCB) (gate : SyscallGate)
    (h : abiEntryGate decoded tid s = some (tcb, gate)) (cptr : SeLe4n.CPtr) :
    (∀ s', s'.getCNode? tcb.cspaceRoot = s.getCNode? tcb.cspaceRoot →
        lookupSlot tcb cptr s' = lookupSlot tcb cptr s) ∧
      ∀ ref, lookupSlot tcb cptr s = .ok ref → ref.cnode = tcb.cspaceRoot := by
  unfold abiEntryGate at h
  cases hTcb : s.getTcb? tid with
  | none => rw [hTcb] at h; exact absurd h (by simp)
  | some tcb' =>
      rw [hTcb] at h
      simp only at h
      split at h
      · exact absurd h (by simp)
      · rename_i rootCn hRoot
        split at h
        · exact absurd h (by simp)
        · rename_i hW
          split at h
          · exact absurd h (by simp)
          · split at h
            · exact absurd h (by simp)
            · obtain ⟨hT, -⟩ := Prod.mk.injEq .. ▸ Option.some.inj h
              subst hT
              have hW' : rootCapGuardSize tcb' + rootCn.radixWidth = 64 :=
                Classical.not_not.mp hW
              exact ⟨fun s' hEq =>
                  (lookupSlot_single_level_read hRoot hEq hW' cptr).1,
                (lookupSlot_single_level_read (st₂ := s) hRoot rfl hW' cptr).2⟩

/-- **WS-LS LS2.3**: the gate, field by field — the caller's TCB, its root
CNode, and the `SyscallGate` `dispatchSyscallChecked` builds from the two.

`abiEntryGate_cspaceRoot` reads two fields off it; the seam coverage proof
needs the whole record, because the dispatch builds its own gate from the same
two lookups and the operands' lookup has to be shown to be *that* gate's. -/
theorem abiEntryGate_components (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (s : SystemState) (tcb : TCB) (gate : SyscallGate)
    (h : abiEntryGate decoded tid s = some (tcb, gate)) :
    s.getTcb? tid = some tcb ∧
      ∃ rootCn : CNode, s.getCNode? tcb.cspaceRoot = some rootCn ∧
        gate = { callerId := tid, cspaceRootCap := tcb.spaceCells[0],
                 capAddr := decoded.capAddr,
                 requiredRight := syscallRequiredRight decoded.syscallId } := by
  unfold abiEntryGate at h
  cases hTcb : s.getTcb? tid with
  | none => rw [hTcb] at h; exact absurd h (by simp)
  | some tcb' =>
      rw [hTcb] at h
      simp only at h
      split at h
      · exact absurd h (by simp)
      · rename_i rootCn hRoot
        split at h
        · exact absurd h (by simp)
        · split at h
          · exact absurd h (by simp)
          · rename_i ref hRef
            split at h
            · exact absurd h (by simp)
            · obtain ⟨hT, hG⟩ := Prod.mk.injEq .. ▸ Option.some.inj h
              subst hT
              subst hG
              exact ⟨rfl, rootCn, hRoot, rfl⟩

/-- **WS-RR RR7.12 / WS-ZA ZA4.7**: what a sending arm's footprint is a function
of: exactly what the live `.send` / `.call` arms hand the transition -- the
invoked capability's badge and grant right.  Whether capabilities travel and
where they land is read from the sender's frame at the state the footprint is
resolved in (`sendCapRequest`, `rendezvousCapsDestination?`), so nothing is
resolved, and no derivation node minted, before the bracket holds its locks. -/
def abiEntryPayload (cap : Capability) : SendPayload :=
  .frame cap.badge (cap.rights.mem .grant) (cap.rights.mem .grantReply)

/-- **The operands a receive declares** on the endpoint `epId`: the reply the
receive resolves, or, when the reply is busy with another thread, the reply its
capability names, through which its footprints name the holder the receive
cancels first (seL4-MCS `receiveIPC`'s `cancelIPC(replyTCB)`,
`cancelRecvBusyReply`); `none` when the reply refuses otherwise.  A `.receive`
declares these, and so does a `.replyRecv` whose reply is skipped. -/
def receiveLockOperands (gate : SyscallGate) (decoded : SyscallDecodeResult)
    (tid : SeLe4n.ThreadId) (epId : SeLe4n.ObjId) (s : SystemState) :
    Option SyscallLockOperands :=
  match resolveRecvReplyId gate decoded s with
  | .error _ =>
      let rid? := recvReplyLookup? gate decoded s
      if (busyReplyHolder? s tid rid?).isSome then
        some { caller := tid, targetObject := some epId, targetReply := rid? }
      else none
  | .ok replyId? =>
      some { caller := tid, targetObject := some epId, targetReply := replyId? }

/-- **The syscall whose footprint an entry declares**: the decoded syscall,
except a `.replyRecv` whose reply is skipped (an extra capability of its message
does not look up: seL4-MCS `handleInvocation` with `isBlocking = false`; or its
reply answers no caller: `doReplyTransfer` returns), which runs the receive
alone and so declares the receive's footprint, the busy reply's holder included
(`receivesWithoutReply`, `replyRecvSkipsReply`). -/
def abiEntryFootprintId (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (s : SystemState) : SyscallId :=
  if decoded.syscallId = .replyRecv ∧ replyRecvSkipsReply decoded tid s = true then .receive
  else decoded.syscallId

/-- The footprint is the receive's exactly when the dispatch runs the receive
arm with no reply leg. -/
theorem abiEntryFootprintId_eq_receive_iff (decoded : SyscallDecodeResult)
    (tid : SeLe4n.ThreadId) (s : SystemState) :
    abiEntryFootprintId decoded tid s = .receive ↔ receivesWithoutReply decoded tid s := by
  unfold abiEntryFootprintId receivesWithoutReply
  by_cases h : decoded.syscallId = .replyRecv ∧ replyRecvSkipsReply decoded tid s = true
  · simp only [h, and_self, ↓reduceIte, or_true]
  · rw [if_neg h]
    constructor
    · exact Or.inl
    · rintro (h' | h')
      · exact h'
      · exact absurd h' h

/-- Every entry but a skipped reply-receive declares its decoded syscall's
footprint. -/
theorem abiEntryFootprintId_of_not_replyRecv (decoded : SyscallDecodeResult)
    (tid : SeLe4n.ThreadId) (s : SystemState) (h : decoded.syscallId ≠ .replyRecv) :
    abiEntryFootprintId decoded tid s = decoded.syscallId := by
  unfold abiEntryFootprintId
  rw [if_neg (fun h' => h h'.1)]

/-- **WS-RR RR7.12**: the operands the declared-footprint resolver takes, read
off the capability the decode addresses.

One arm per shape the resolver can express, and each names what its own live
dispatch arm names:

* thread-directed (`.tcbSuspend`) — the capability's object **as a thread**,
  through `ThreadId.toValid?`, the AL7-A sentinel guard the live arm applies
  through `validateThreadIdArg` before its handler runs.  Declaring a footprint
  for a syscall the dispatch will reject would have the bracket queue on locks
  for a call that cannot execute;
* endpoint-directed with a payload (`.send`, `.call`) — the endpoint the
  capability names plus `abiEntryPayload`, because whether the receiver's CSpace
  root and the state-level lock are members turns on what the send transfers;
* endpoint-directed without one (`.receive`, `.notificationSignal`,
  `.notificationWait`) — a receive's capabilities come from the *parked sender*,
  which the endpoint already names, and the two notification arms carry none.
  `.receive` additionally supplies the **server-supplied** Reply object, resolved
  through `resolveRecvReplyId` exactly as the live arm resolves it;
* reply-directed (`.reply`) — the Reply object the reply capability names;
* both (`.replyRecv`) — the endpoint it will receive on next *and* the reply
  object it answers first, resolved through `resolveReplyRecvReply`, and whether
  the receive's flow gate refuses that endpoint on entry
  (`replyRecvReceiveRefused`: seL4 then answers the caller and refuses the
  receive after it).  That gate reads the labelling context, so the builder
  takes it.

**WS-RR RR8.12 Cut C4b: it serves BOTH domains, and that is one builder rather
than two.**  `declaredSchedulerLockSetForAbiEntry`
(`SyscallSchedFootprint.lean` §2) reads this record too, so a second builder
would be the shape that lets one domain's footprint be acquired around the other
domain's transition — `declaredSchedulerLockSetForAbiEntry_shares_decode` is the
statement that it is not.  Two things follow.  Four arms above gained the
operands the *scheduler* footprints read and the object domain ignores, so their
object-domain answers are byte-identical to the pre-C4b ones: `.call` the
receiver's slot base (its write set re-runs the dispatch), `.reply` the `MessageInfo` and register payload `decodeFaultReply`
reads to tell a restart from an abandon, `.replyRecv` the reply *payload* badged
with the reply capability's own badge, and `.tcbSetAffinity` the destination core
— whose own `Option` is the unpin request, so it must not be collapsed with "not
supplied".  And eight arms the object domain declares nothing for are here
because the scheduler domain declares for them: the five TCB-directed ones and the
three SchedContext ones.  `lockSetForSyscall` answers `none` at
every one of those whatever these fields hold, so adding them left the object
domain untouched.

Every other syscall answers `none`, which every arm undeclared in *both* domains
would get anyway — so this match says what each declared arm needs rather than
enumerating thirty-five cases, and a new declared arm that forgets to add itself
here gets the fail-closed answer.

**WS-ZA ZA4.3**: a yield invokes no capability — the dispatcher runs it before
the caller's TCB or any capability is looked up — so its operands are the caller
alone, answered before the gate rather than through a lookup the yield never
makes. -/
def abiEntryLockOperands (ctx : LabelingContext) (decoded : SyscallDecodeResult)
    (tid : SeLe4n.ThreadId) (s : SystemState) : Option SyscallLockOperands :=
  if decoded.syscallId = .yield then some { caller := tid } else
  -- an extra capability whose lookup fails faults before the invocation's
  -- decode (seL4 `lookupExtraCaps`), so it declares no operands, as a failed
  -- lookup of the operand does
  if (callerExtraCapsFault? s tid
      (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps)).isSome then none else
  match abiEntryGate decoded tid s with
  | none => none
  | some (_, gate) =>
    match syscallLookupCap gate s with
    | .error _ => none
    | .ok (cap, _) =>
      -- a receive refused at its type or its right faults on its lookup
      -- (seL4 `handleRecv`), so it declares no operands, as a failed lookup
      if receiveGateRefuses decoded.syscallId tid s cap then none else
      match decoded.syscallId, cap.target with
      | .tcbSuspend, .object objId =>
          match (SeLe4n.ThreadId.ofNat objId.toNat).toValid? with
          | none => none
          | some valid => some (.ofThreadTarget tid valid.val)
      | .send, .object epId =>
          some (SyscallLockOperands.ofObjectTarget tid epId (some (abiEntryPayload cap)))
      | .call, .object epId =>
          some { caller := tid, targetObject := some epId,
                 payload := some (abiEntryPayload cap) }
      | .receive, .object epId => receiveLockOperands gate decoded tid epId s
      | .notificationSignal, .object nId => some (.ofObjectTarget tid nId)
      | .notificationWait, .object nId => some (.ofObjectTarget tid nId)
      -- **Cut C4b**: `.reply` carries the message the live arm builds and the
      -- `MessageInfo` / register payload `decodeFaultReply` reads to tell a
      -- restart from an abandon — the branch whose home-core member the
      -- dispatch-level footprint never names (`v0.35.163`).
      | .reply, .replyCap rid =>
          some { caller := tid, targetReply := some rid,
                 message := some
                   { registers :=
                       Architecture.RegisterDecode.extractMessageRegisters decoded.msgRegs
                         decoded.msgInfo,
                     badge := cap.badge },
                 replyMessageInfo := some decoded.msgInfo,
                 replyRegisters := some decoded.msgRegs }
      -- **Cut C4b**: `.replyRecv` carries the reply *payload* — the whole
      -- message, MR0 on, as the live arm sends it (WS-SX SX7.3: the reply
      -- capability is named by the reply register) — badged with the REPLY
      -- cap's badge rather than the endpoint receive cap's, and the
      -- `MessageInfo` whose label a faulted caller's answer decodes.
      | .replyRecv, .object epId =>
          -- an extra capability whose lookup fails, or a reply that answers no
          -- caller, skips the reply (seL4-MCS `handleInvocation` with
          -- `isBlocking = false`; `doReplyTransfer` returning) and the receive
          -- runs alone, so the operands are the receive's, the busy reply's
          -- holder named as `.receive` names it; the footprint is the
          -- receive's (`abiEntryFootprintId`)
          if (callerExtraCapsFault? s tid decoded.msgInfo.extraCaps).isSome then
            receiveLockOperands gate decoded tid epId s
          else
          match resolveReplyRecvReply gate decoded s with
          | .error _ => none
          | .ok none => receiveLockOperands gate decoded tid epId s
          | .ok (some (rid, prevCaller, replyBadge, replyGrant)) =>
              -- WS-SX SX33: a reply whose caller is not waiting for it is
              -- refused and the receive runs alone, so it declares the
              -- receive's operands, as the skips above do
              if !replyRecvCallerAwaitsReply s prevCaller then
                receiveLockOperands gate decoded tid epId s
              else
              some { caller := tid, targetObject := some epId, targetReply := some rid,
                     message := some
                       { registers := Architecture.RegisterDecode.extractMessageRegisters
                           decoded.msgRegs decoded.msgInfo,
                         badge := replyBadge },
                     replyMessageInfo := some decoded.msgInfo,
                     replyGrant := some replyGrant,
                     replyRecvReceiveRefused :=
                       !endpointFlowGate ctx epId (ctx.endpointLabelOf epId)
                         (ctx.threadLabelOf tid) }
      -- **Cut C4b**: the eight arms the OBJECT domain declares nothing for and
      -- the scheduler domain does.  Each names its target the way its own live
      -- dispatch arm names it — the capability's object read as a thread for the
      -- five TCB-directed ones, as a SchedContext for the two SchedContext ones
      -- that are directed at it, and `.schedContextBind`'s bound thread through
      -- the SAME resolver the live arm binds through
      -- (`resolveSchedContextBindThread`, `v0.35.204`: a TCB capability, extra cap 0,
      -- in the caller's CSpace, where a raw thread id used to be read).
      -- `lockSetForSyscall` answers `none` at every one of them whatever these
      -- fields hold, so the object domain is untouched.
      | .tcbResume, .object objId =>
          some (.ofThreadTarget tid (SeLe4n.ThreadId.ofNat objId.toNat))
      | .tcbSetPriority, .object objId
      | .tcbSetMCPriority, .object objId =>
          some (.ofThreadTarget tid (SeLe4n.ThreadId.ofNat objId.toNat))
      | .tcbSetAffinity, .object objId =>
          match Architecture.SyscallArgDecode.decodeSetAffinityArgs decoded with
          | .error _ => none
          | .ok args =>
              match decodeAffinity args.affinityRaw with
              | .error _ => none
              | .ok affinity =>
                  some { caller := tid,
                         targetThread := some (SeLe4n.ThreadId.ofNat objId.toNat),
                         affinity := some affinity }
      -- WS-ZA ZA6.4: a configure names its context through the SAME resolver
      -- the live arm configures through (`resolveSchedControlConfigureTarget`):
      -- the context capability is extra capability 0 (WS-SX SX6.4), the invoked
      -- capability a core's scheduling control.
      | .schedContextConfigure, .schedControl core =>
          match callerExtraCapAddr? s tid decoded.msgInfo.extraCaps 0 with
          | none => none
          | some scCPtr =>
          match resolveSchedControlConfigureTarget tid core scCPtr decoded.msgInfo.length s with
          | .error _ => none
          | .ok v =>
          match Architecture.SyscallArgDecode.decodeSchedContextConfigureArgsChecked decoded with
          | .error _ => none
          | .ok _ =>
                  if hCore : core < SeLe4n.Kernel.Concurrency.numCores then
                    some { SyscallLockOperands.ofObjectTarget tid v.val with
                           controlCore := some ⟨core, hCore⟩ }
                  else none
      | .schedContextUnbind, .object scId => some (.ofObjectTarget tid scId)
      -- WS-SX SX8.3: an unbind-object names its context, and the thread extra
      -- capability 0 names when it names one (the operand the bind reads); a
      -- notification operand leaves the thread unset.
      | .schedContextUnbindObject, .object scId =>
          match resolveSchedContextBindNotificationCode tid
              (schedContextBindArgsOf s tid decoded.msgInfo.extraCaps) s with
          | _ + 1 => some (.ofObjectTarget tid scId)
          | 0 =>
          match resolveSchedContextBindThread tid
              (schedContextBindArgsOf s tid decoded.msgInfo.extraCaps) s with
          | .error _ => none
          | .ok v => some { SyscallLockOperands.ofObjectTarget tid scId with targetThread := some v.val }
      | .schedContextYieldTo, .object scId => some (.ofObjectTarget tid scId)
      -- WS-ZA ZA6.37: a delete names the CNode and the slot it empties, which
      -- its scheduler footprint reads to decide which cores the finalisation of
      -- the capability there may write.
      | .cspaceDelete, .object cnodeId =>
          match Architecture.SyscallArgDecode.decodeCSpaceDeleteArgs decoded with
          | .error _ => none
          | .ok args =>
              some { caller := tid, targetObject := some cnodeId,
                     targetSlot := some args.targetSlot }
      | .schedContextBind, .object _ =>
          match resolveSchedContextBindThread tid
              (schedContextBindArgsOf s tid decoded.msgInfo.extraCaps) s with
          | .error _ => none
          | .ok v => some (.ofThreadTarget tid v.val)
      | _, _ => none

/-- **WS-RR RR7.12**: the footprint the live ABI seam declares.

`lockSetForSyscall` at the syscall the decode runs (`abiEntryFootprintId`: the
decoded syscall id, or the receive for a reply-receive whose reply is skipped),
the caller the executing core is running, and the operands that caller's
capability names — every input derived from the entry's own resolution rather
than supplied alongside it.  A caller cannot bracket one syscall's footprint
around another's. -/
def declaredLockSetForAbiEntry (ctx : LabelingContext) (executingCore : CoreId)
    (syscallId : UInt32) (x0 x1 x2 x3 x4 x5 x6 : UInt64) (st : SystemState) :
    Option LockSet :=
  match abiEntryPlan ctx executingCore syscallId x0 x1 x2 x3 x4 x5 x6 st with
  | none => none
  | some (tid, decoded, stSpilled) =>
    (abiEntryLockOperands ctx decoded tid stSpilled).bind
      (fun ops => lockSetForSyscall (abiEntryFootprintId decoded tid stSpilled) ops stSpilled)

/-- **WS-RR RR7.12 (the binding, as a theorem)**: a declared footprint is
`lockSetForSyscall`'s output at the decode the dispatch runs, the caller the
executing core is running, and that caller's own operands — at the state the
dispatch runs on.

Stated rather than left to a reader of the definition, so a future cut that
reintroduces an independent argument has to break a proof to do it. -/
theorem declaredLockSetForAbiEntry_binds_decode (ctx : LabelingContext)
    (executingCore : CoreId) (syscallId : UInt32) (x0 x1 x2 x3 x4 x5 x6 : UInt64)
    (st : SystemState) (S : LockSet)
    (h : declaredLockSetForAbiEntry ctx executingCore syscallId x0 x1 x2 x3 x4 x5 x6 st
          = some S) :
    ∃ tid decoded stSpilled ops,
      abiEntryPlan ctx executingCore syscallId x0 x1 x2 x3 x4 x5 x6 st
        = some (tid, decoded, stSpilled) ∧
      abiEntryLockOperands ctx decoded tid stSpilled = some ops ∧
      lockSetForSyscall (abiEntryFootprintId decoded tid stSpilled) ops stSpilled = some S := by
  unfold declaredLockSetForAbiEntry at h
  cases hPlan : abiEntryPlan ctx executingCore syscallId x0 x1 x2 x3 x4 x5 x6 st with
  | none => rw [hPlan] at h; exact absurd h (by simp)
  | some triple =>
    obtain ⟨tid, decoded, stSpilled⟩ := triple
    rw [hPlan] at h
    simp only at h
    cases hOps : abiEntryLockOperands ctx decoded tid stSpilled with
    | none => rw [hOps] at h; exact absurd h (by simp)
    | some ops =>
      rw [hOps] at h
      simp only [Option.bind_some] at h
      exact ⟨tid, decoded, stSpilled, ops, rfl, hOps, h⟩

/-- **WS-RR RR7.12 (the sentinel guard, as a theorem)**: a capability naming the
sentinel thread yields no operands, so no footprint is declared for it. -/
theorem abiEntryLockOperands_tcbSuspend_target_valid {ctx : LabelingContext} (decoded : SyscallDecodeResult)
    (tid : SeLe4n.ThreadId) (s : SystemState) (ops : SyscallLockOperands)
    (t : SeLe4n.ThreadId)
    (hSid : decoded.syscallId = .tcbSuspend)
    (h : abiEntryLockOperands ctx decoded tid s = some ops)
    (hT : ops.targetThread = some t) :
    t ≠ SeLe4n.ThreadId.sentinel := by
  unfold abiEntryLockOperands at h
  rw [if_neg (by rw [hSid]; decide)] at h
  split at h
  · exact absurd h (by simp)
  cases hGate : abiEntryGate decoded tid s with
  | none => rw [hGate] at h; exact absurd h (by simp)
  | some pair =>
    obtain ⟨_, gate⟩ := pair
    rw [hGate] at h
    simp only at h
    cases hLk : syscallLookupCap gate s with
    | error e => rw [hLk] at h; exact absurd h (by simp)
    | ok capPair =>
      obtain ⟨cap, _⟩ := capPair
      rw [hLk, hSid] at h
      simp only [receiveGateRefuses, syscallReceivesOnCap, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte] at h
      -- Only the `.object` arm survives: a suspend names a TCB object, and the
      -- guard is `ThreadId.toValid?`, whose witness carries the refusal.
      cases hTgt : cap.target with
      | cnodeSlotWord _ => rw [hTgt] at h; exact absurd h (by simp)
      | replyCap _ => rw [hTgt] at h; exact absurd h (by simp)
      | auditTrail _ => rw [hTgt] at h; exact absurd h (by simp)
      | schedControl _ => rw [hTgt] at h; exact absurd h (by simp)
      | irqHandler _ => rw [hTgt] at h; exact absurd h (by simp)
      | irqControl _ => rw [hTgt] at h; exact absurd h (by simp)
      | asidControl _ => rw [hTgt] at h; exact absurd h (by simp)
      | asidPool _ => rw [hTgt] at h; exact absurd h (by simp)
      | serviceRegistry _ => rw [hTgt] at h; exact absurd h (by simp)
      | object objId =>
      rw [hTgt] at h
      simp only at h
      cases hV : (SeLe4n.ThreadId.ofNat objId.toNat).toValid? with
      | none => rw [hV] at h; exact absurd h (by simp)
      | some valid =>
        rw [hV] at h
        simp only [Option.some.injEq] at h
        subst h
        have ht : t = valid.val := by
          simpa [SyscallLockOperands.ofThreadTarget] using hT.symm
        rw [ht]
        exact valid.property

/-- A receive's operands name the receiving thread as the caller. -/
theorem receiveLockOperands_caller {gate : SyscallGate} {decoded : SyscallDecodeResult}
    {tid : SeLe4n.ThreadId} {epId : SeLe4n.ObjId} {s : SystemState}
    {ops : SyscallLockOperands}
    (h : receiveLockOperands gate decoded tid epId s = some ops) : ops.caller = tid := by
  unfold receiveLockOperands at h
  split at h
  · dsimp only at h
    split at h
    · rw [← Option.some.inj h]
    · cases h
  · rw [← Option.some.inj h]

/-- **WS-RR RR7.12**: the caller in the operands is the thread the executing core
is running — not a value a caller supplied.

The footprint's CNode member is that thread's CSpace root and its TCB member is
that thread's TCB, so a caller field that could name anything else would declare
a footprint for a different principal.  Trivial by construction, and stated
because "by construction" is what a refactor removes. -/
theorem abiEntryLockOperands_caller {ctx : LabelingContext} (decoded : SyscallDecodeResult)
    (tid : SeLe4n.ThreadId) (s : SystemState) (ops : SyscallLockOperands)
    (h : abiEntryLockOperands ctx decoded tid s = some ops) :
    ops.caller = tid := by
  unfold abiEntryLockOperands at h
  split at h
  · rw [← Option.some.inj h]
  split at h
  · exact absurd h (by simp)
  cases hGate : abiEntryGate decoded tid s with
  | none => rw [hGate] at h; exact absurd h (by simp)
  | some pair =>
    obtain ⟨_, gate⟩ := pair
    rw [hGate] at h
    simp only at h
    cases hLk : syscallLookupCap gate s with
    | error e => rw [hLk] at h; exact absurd h (by simp)
    | ok capPair =>
      obtain ⟨cap, _⟩ := capPair
      rw [hLk] at h
      simp only at h
      repeat' split at h
      all_goals
        first
          | exact receiveLockOperands_caller h
          | (rw [← Option.some.inj h]; rfl)
          | rw [← Option.some.inj h]
          | exact absurd h (by simp)
          | simp_all

/-- A receive's declared operands read only the reply its decode names
(`receiveReplyAddr?`). -/
theorem receiveLockOperands_congr_names (gate : SyscallGate) {d d' : SyscallDecodeResult}
    (tid : SeLe4n.ThreadId) (epId : SeLe4n.ObjId) (s : SystemState)
    (h : receiveReplyAddr? d = receiveReplyAddr? d') :
    receiveLockOperands gate d tid epId s = receiveLockOperands gate d' tid epId s := by
  unfold receiveLockOperands resolveRecvReplyId recvReplyLookup?
  rw [h]

/-- A reply-receive names its reply capability's address as a receive that
can reply does: both read the reply register (`receiveReplyAddr?`). -/
theorem receiveReplyFault?_replyRecv (gate : SyscallGate) (decoded : SyscallDecodeResult)
    (s : SystemState) (hS : decoded.syscallId = .replyRecv) :
    receiveReplyFault? gate decoded s =
      receiveReplyFault? gate { decoded with syscallId := .receive, canReply := true } s := by
  unfold receiveReplyFault? receiveReplyAddr?
  rw [hS]
  rfl

/-- A receive's declared operands mean its reply capability raises no fault:
the reply resolved, or looked up and is busy. -/
theorem receiveLockOperands_receiveReplyFault? (gate : SyscallGate)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId) (epId : SeLe4n.ObjId)
    (s : SystemState) (ops : SyscallLockOperands)
    (h : receiveLockOperands gate decoded tid epId s = some ops) :
    receiveReplyFault? gate decoded s = none := by
  unfold receiveLockOperands at h
  split at h
  · dsimp only at h
    split at h
    · rename_i hB
      cases hR : recvReplyLookup? gate decoded s with
      | none => rw [hR] at hB; simp [busyReplyHolder?] at hB
      | some rid => exact receiveReplyFault?_of_recvReplyLookup?_some gate decoded s rid hR
    · cases h
  · exact receiveReplyFault?_of_resolveRecvReplyId_ok gate decoded s _ (by assumption)

/-- **WS-LS LS2.3**: resolved operands come from a resolved gate and a
successful rights-gated lookup of the capability the decode addresses, at the
very state the operands are read at (the lookup is read-only) — for every
syscall but the capability-free yield. -/
theorem abiEntryLockOperands_gate_lookup {ctx : LabelingContext} (decoded : SyscallDecodeResult)
    (tid : SeLe4n.ThreadId) (s : SystemState) (ops : SyscallLockOperands)
    (hNotYield : decoded.syscallId ≠ .yield)
    (h : abiEntryLockOperands ctx decoded tid s = some ops) :
    ∃ (tcb : TCB) (gate : SyscallGate) (cap : Capability),
      abiEntryGate decoded tid s = some (tcb, gate) ∧
      syscallLookupCap gate s = .ok (cap, s) ∧
      receiveGateRefuses decoded.syscallId tid s cap = false ∧
      receiveReplyFault? gate decoded s = none := by
  unfold abiEntryLockOperands at h
  rw [if_neg hNotYield] at h
  split at h
  · exact absurd h (by simp)
  cases hGate : abiEntryGate decoded tid s with
  | none => rw [hGate] at h; exact absurd h (by simp)
  | some pair =>
    obtain ⟨tcb, gate⟩ := pair
    rw [hGate] at h
    simp only at h
    cases hLk : syscallLookupCap gate s with
    | error e => rw [hLk] at h; exact absurd h (by simp)
    | ok capPair =>
      obtain ⟨cap, s'⟩ := capPair
      have hS := syscallLookupCap_preserves_state gate s s' cap hLk
      subst s'
      rw [hLk] at h
      simp only at h
      cases hG : receiveGateRefuses decoded.syscallId tid s cap
      · refine ⟨tcb, gate, cap, rfl, hLk, hG, ?_⟩
        rw [hG] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hN : syscallNamesReply decoded.syscallId
        · simp only [receiveReplyFault?, receiveReplyAddr?_none_of_namesReply decoded hN]
        · have hS : decoded.syscallId = .receive ∨ decoded.syscallId = .replyRecv := by
            revert hN; cases decoded.syscallId <;> simp [syscallNamesReply]
          rcases hS with hS | hS <;> rw [hS] at h <;> cases hT : cap.target <;>
            simp only [hT] at h <;> (try (simp at h; done))
          · exact receiveLockOperands_receiveReplyFault? gate decoded tid _ s ops h
          · have hAsRecv : ∀ epId,
                receiveLockOperands gate decoded tid epId s = some ops →
                  receiveReplyFault? gate decoded s = none := fun epId h => by
              rw [receiveReplyFault?_replyRecv gate decoded s hS]
              rw [receiveLockOperands_congr_names gate tid epId s
                (d' := { decoded with syscallId := .receive, canReply := true })
                (by rw [receiveReplyAddr?_of_replyRecv' hS]; rfl)] at h
              exact receiveLockOperands_receiveReplyFault? gate _ tid _ s ops h
            split at h
            · exact hAsRecv _ h
            · split at h
              · simp at h
              · exact hAsRecv _ h
              · exact receiveReplyFault?_of_resolveReplyRecvReply_ok gate decoded s _ hS
                  (by assumption)
      · rw [hG] at h; exact absurd h (by simp)

/-- **Declared operands mean the extra capabilities resolved**: every syscall
but the yield declares operands only when none of its extra capabilities'
lookups fails (`callerExtraCapsFault?`), the failure seL4's `lookupExtraCaps`
raises as a fault before the invocation's decode. -/
theorem abiEntryLockOperands_extraCaps {ctx : LabelingContext} (decoded : SyscallDecodeResult)
    (tid : SeLe4n.ThreadId) (s : SystemState) (ops : SyscallLockOperands)
    (hNotYield : decoded.syscallId ≠ .yield)
    (h : abiEntryLockOperands ctx decoded tid s = some ops) :
    callerExtraCapsFault? s tid
      (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) = none := by
  unfold abiEntryLockOperands at h
  rw [if_neg hNotYield] at h
  split at h
  · exact absurd h (by simp)
  · next hX => simpa using hX

/-- **A receive whose named reply is busy declares the busy operands**: the
gate's lookup and the receive's type gate passed (the operands exist), the
reply's resolution refused on the busy reply, so the operands name the reply the
receive's capability names, through which its footprints name the holder. -/
theorem abiEntryLockOperands_receive_busy {ctx : LabelingContext} (decoded : SyscallDecodeResult)
    (tid : SeLe4n.ThreadId) (s : SystemState) (ops : SyscallLockOperands) (tcb : TCB)
    (gate : SyscallGate) (holder : SeLe4n.ThreadId)
    (hRecv : receivesWithoutReply decoded tid s)
    (hGate : abiEntryGate decoded tid s = some (tcb, gate))
    (hB : busyReplyHolder? s tid (recvReplyLookup? gate decoded s) = some holder)
    (h : abiEntryLockOperands ctx decoded tid s = some ops) :
    ∃ epId : SeLe4n.ObjId, ops =
      { caller := tid, targetObject := some epId,
        targetReply := recvReplyLookup? gate decoded s } := by
  have hOps : ∀ epId, receiveLockOperands gate decoded tid epId s = some ops →
      ∃ epId : SeLe4n.ObjId, ops =
        { caller := tid, targetObject := some epId,
          targetReply := recvReplyLookup? gate decoded s } := by
    intro epId hO
    unfold receiveLockOperands at hO
    split at hO
    · simp only [hB, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hO
      exact ⟨epId, hO.symm⟩
    · rename_i hR
      rw [busyReplyHolder?_recvReplyLookup?_of_resolveRecvReplyId_ok tid hR] at hB
      cases hB
  unfold abiEntryLockOperands at h
  rw [if_neg (by rcases hRecv with hS | ⟨hS, -⟩ <;> rw [hS] <;> decide)] at h
  split at h
  · exact absurd h (by simp)
  rw [hGate] at h
  simp only at h
  cases hLk : syscallLookupCap gate s with
  | error e => rw [hLk] at h; exact absurd h (by simp)
  | ok capPair =>
    obtain ⟨cap, s'⟩ := capPair
    rw [hLk] at h
    simp only at h
    split at h
    · exact absurd h (by simp)
    rcases hRecv with hS | ⟨hS, hX⟩ <;> rw [hS] at h <;> cases hT : cap.target <;>
      simp only [hT] at h <;> (try (simp at h; done))
    · exact hOps _ h
    · have hGc : resolveReplyRecvReply gate decoded s =
          resolveReplyRecvReply (callerReplyGate s tid decoded) decoded s := by
        obtain ⟨hTcb, -, -, hGe⟩ := abiEntryGate_components decoded tid s _ _ hGate
        subst hGe
        have hO := (SystemState.getTcb?_eq_some_iff _ _ _).mp hTcb
        exact resolveReplyRecvReply_congr _ _ decoded rfl
          (by simp only [callerReplyGate, callerCspaceRoot, SystemState.getObject?_eq_getElem, hO])
      unfold replyRecvSkipsReply at hX
      by_cases hXc : (callerExtraCapsFault? s tid decoded.msgInfo.extraCaps).isSome = true
      · rw [if_pos hXc] at h
        exact hOps _ h
      · rw [if_neg hXc, hGc] at h
        cases hR : resolveReplyRecvReply (callerReplyGate s tid decoded) decoded s with
        | error e => rw [hR] at hX; simp [hXc] at hX
        | ok r =>
          cases r with
          | none => rw [hR] at h; exact hOps _ h
          | some r =>
            obtain ⟨rid, c, b, g⟩ := r
            rw [hR] at h hX
            simp only [hXc, Bool.false_or] at hX
            simp only [hX, ↓reduceIte] at h
            exact hOps _ h

end SeLe4n.Kernel
