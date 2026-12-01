-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.ContextLenders.CapabilityDispatch
import SeLe4n.Kernel.ContextLenders.Fault
import SeLe4n.Kernel.KernelRecords.SyscallEntry
import SeLe4n.Kernel.QueueLabels.Entry

/-! # The syscall entry keeps the lenders' flow

WS-SX SX8.  The syscall entry's committed state is a lenders' stage: the
trap-frame save and the IPC-buffer words write no reply object and no context;
the argument spill writes one thread's registers; then the checked entry, or,
on a refusal, the busy reply's cancel and a dropped fault's record, a
capability fault's delivery or the refusal's record; then the caller's return
staging, the local scheduling point, the residency settlement, the activation
and the ledger drains.

The checked dispatch's premises (`LendersDispatchPremises`) and the capability
fault's delivery premises (`FaultLendPremises`) are read off the states those
steps run from, as the other entries read theirs (`docs/REGISTERED_DEBT.md`
table C, "`ipcReachable` is not carried across a trace of kernel entries",
owner WS-PK).  The creating sites' label equations read the endpoint waiters'
labels (`endpointWaitersLabelsEqual`, WS-SX SX11), taken at the entry's own
state beside the records and carried to the dispatch's and the delivery's
states by SX11's frames (WS-SX SX17).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- **What the checked entry's dispatch reads**: for the caller the core runs
and the request its registers decode to, the dispatch premises at the state
the entry runs from. -/
def SyscallEntryLendPremises (ctx : LabelingContext) (layout : SeLe4n.SyscallRegisterLayout)
    (e : CoreId) (regCount : Nat) (st : SystemState) : Prop :=
  ∀ tid p decoded, st.scheduler.currentOnCore e = some tid →
    lookupThreadRegisterContext tid st = .ok p →
    Architecture.RegisterDecode.decodeSyscallArgsFromState
      (threadOperationCode st tid layout p.1) st tid layout p.1 regCount = .ok decoded →
    ∀ tcb, st.getObject? tid.toObjId = some (.tcb tcb) → ∀ cap,
      LendersDispatchPremises ctx decoded tid e
        { callerId := tid, cspaceRootCap := tcb.spaceCells[0], capAddr := decoded.capAddr,
          requiredRight := syscallRequiredRight decoded.syscallId } cap st

/-- **The checked syscall entry keeps the lenders' flow.** -/
theorem syscallEntryChecked_lendersStage {ctx : LabelingContext}
    {layout : SeLe4n.SyscallRegisterLayout} {e : CoreId} {regCount : Nat}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (P : SyscallEntryLendPremises ctx layout e regCount st) (hR : CurrentReady st)
    (hW : endpointWaitersLabelsEqual ctx st)
    (hA : notificationLabelsAgree ctx st)
    (h : syscallEntryChecked ctx layout e regCount st = .ok ((), st')) :
    LendersStage ctx st st' := by
  unfold syscallEntryChecked at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i tid hCur
  split at h
  · cases h
  rename_i regs s0 hP
  split at h
  · cases h
  rename_i decoded hDec
  exact dispatchSyscallChecked_lendersStage ctx decoded tid e st st' hInv
    (P tid (regs, s0) decoded hCur hP hDec) (hR e tid hCur) hW hA h



/-- **What the ABI dispatch reads**: for the caller the core runs, the checked
entry's premises at the state the arguments are spilled to, and a capability
fault's delivery premises at the state its registers are spilled to after a
refused receive's busy-reply cancel, with the context read off the spilled
registers (`Platform.FFI.deliverSyscallCapFault`). -/
structure SyscallAbiLendPremises (ctx : LabelingContext) (e : CoreId) (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64) (st : SystemState) : Prop where
  entry : ∀ tid, st.scheduler.currentOnCore e = some tid →
    SyscallEntryLendPremises ctx SeLe4n.arm64DefaultLayout e 32
      (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
  capFault : ∀ tid (f : Fault), st.scheduler.currentOnCore e = some tid →
    let stW := writeFaultRegistersToTcb (_root_.SeLe4n.Kernel.cancelReceiveBusyReply ctx e
      (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid
      (Platform.FFI.syscallWindow syscallId x0 x1 x2 x3 x4 x5 x6 spEl0 x30)
    FaultLendPremises stW tid f
      (Architecture.faultContextOfThread stW tid (Platform.FFI.svcFaultIP elr) spsr) e

end SeLe4n.Kernel
