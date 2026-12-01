-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.ContextLenders.Call
import SeLe4n.Kernel.FaultEntry
import SeLe4n.Kernel.IPC.Invariant.FaultPreservation
import SeLe4n.Kernel.QueueLabels.ThreadLifecycle

/-! # The fault and unknown-syscall entries keep the lenders' flow

WS-SX SX8.  seL4's `handleFault`: the faulting thread's registers are spilled,
then the fault is sent to its handler as a Call (`faultDeliverOnCore`), which
lends the faulting thread's context — or, with no handler or a
refused flow, the thread is suspended.  The lend reads the chain facts at the
state the delivery runs from and at the state its rendezvous leaves
(`FaultLendPremises`), as `Stage.lean` describes.  The handler Call's lend is a
creating site (WS-SX SX17): its label equation is the checked branch's gate
with the waiters (`endpointWaitersLabelsEqual`, SX11) the entry carries from
its own state to the delivery's. -/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)
open SeLe4n.Kernel.Architecture (faultContextOfThread faultOfExceptionContext)

namespace chainObjectsKept

theorem stageDeliveredMessage (st : SystemState) (t : SeLe4n.ThreadId) (n : Nat)
    (hInv : st.objects.invExt) :
    chainObjectsKept st (Architecture.stageDeliveredMessage st t n) := by
  unfold Architecture.stageDeliveredMessage
  split
  · split
    · split
      · exact (updateTcb st t _ hInv).trans (of_objects_eq rfl)
      · exact refl _
    · exact refl _
  · exact refl _

theorem stageWokenDelivery (st : SystemState) (w? : Option SeLe4n.ThreadId) (n : Nat)
    (hInv : st.objects.invExt) :
    chainObjectsKept st (Architecture.stageWokenDelivery st w? n) := by
  unfold Architecture.stageWokenDelivery
  split
  · exact stageDeliveredMessage st _ n hInv
  · exact refl _

end chainObjectsKept

/-- **What a fault's delivery lends from**, at the state it runs from: the
store's invariant and the donation chain there, and the lenders' premises at
the state the handler rendezvous leaves, for the handler the thread resolves. -/
structure FaultLendPremises (st : SystemState) (tid : SeLe4n.ThreadId)
    (f : Fault) (fctx : FaultContext) (c : CoreId) : Prop where
  invExt : st.objects.invExt
  chain : donationChainWellFormed st
  queueHeads : queueHeadBlockedConsistent st
  mid : ∀ tgt : FaultHandlerTarget, resolveFaultHandler st tid = .ok tgt →
    LendersPremises (endpointCallWithCapsOnCore tgt.endpoint tid
      (.fault f fctx tgt.cap.badge tgt.cap.canLinkReply) c st).1

/-- **What a fault entry's delivery lends from**: for the thread current on the
core, the delivery's premises at the state its registers are spilled to, with
the context read off the spilled registers (`faultDeliveredState`). -/
def FaultEntryLendPremises (st : SystemState) (f : Fault)
    (ectx : Architecture.ExceptionContext)
    (w : FaultRegisterWindow) (c : CoreId) : Prop :=
  ∀ tid, st.scheduler.currentOnCore c = some tid →
    FaultLendPremises (_root_.SeLe4n.Kernel.writeFaultRegistersToTcb st tid w) tid f
      (faultContextOfThread (_root_.SeLe4n.Kernel.writeFaultRegistersToTcb st tid w) tid
        ectx.elr ectx.spsr) c

end SeLe4n.Kernel
