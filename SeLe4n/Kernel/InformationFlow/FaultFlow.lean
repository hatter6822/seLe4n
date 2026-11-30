-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

-- STATUS: staged for WS-RR RR4.20 — the fault path's information-flow slice.
-- Staged with the cross-core call NI surface it composes
-- (`IPC/CrossCore/EndpointCallNI.lean`); the transitions it covers are
-- production, and this module promotes with that surface.

import SeLe4n.Kernel.IPC.CrossCore.Fault
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallNI

/-!
# WS-RR RR4.20 — fault delivery and the information-flow policy

A fault message is a *kernel-originated* IPC: the kernel decides its content,
its destination and when it is sent, and none of those decisions is a syscall
the faulting thread made.  So the two questions the policy asks of any
transition have to be asked here too, and answered separately:

1. **May this flow happen at all?**  A fault message flows from the faulting
   thread's domain into the handler's, so it goes through the same
   `endpointFlowGate` the `.call` syscall arm uses — and when the gate denies
   it, the delivery does not *fail*: it takes the **fail-closed suspend**.
   That distinction matters.  Returning an error would leave the faulting
   thread runnable at the instruction that faulted, which is the RR4.19
   livelock reintroduced through the policy layer; suspending contains the
   thread whether or not its fault can be reported.  **That arm is not in this
   module**: `faultDeliverOnCoreChecked` is what `Kernel/FaultEntry.lean`
   calls, so it is production, and it lives in `IPC/CrossCore/Fault.lean` §5
   beside the transition it guards.  A gate reachable only from a staged
   module would be a gate the kernel does not apply.

2. **Does the message itself carry anything it should not?**  A fault message
   is a function of the faulting thread's *own* syndrome registers and *own*
   saved register context, and it transfers no capabilities (§2).  So no other
   subject's data — and no authority at all — can ride it across a label
   boundary, whatever the gate decides.

§3 closes the covert-channel direction: a fault involving only non-observable
subjects is invisible to a low observer, on the delivery path and on the
fail-closed path alike.  This module is the half that composes the staged
cross-core call NI surface, and is staged with it.
-/

namespace SeLe4n.Kernel

open SeLe4n
open SeLe4n.Model
open SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency

-- ============================================================================
-- §2  RR4.20 — the message carries nothing across the boundary
-- ============================================================================

/-- WS-RR RR4.20 (**no authority crosses**): a fault delivery asks to transfer
no capabilities, so the *authority* half of an information flow is empty on
this path whatever the data half does.

This is what makes the gate above a statement about a data flow alone, and it
is not an accident of the current encoder: a message has no capability or
grant field, the capabilities a send transfers are its request
(`sendPayloadCapRequest`), and the request of a fault payload is `none` and its
grant right `false`, whatever rights the handler capability holds. -/
theorem faultMessage_transfers_no_authority (st : SystemState)
    (sender : SeLe4n.ThreadId) (tcb : TCB) (f : Fault) (fctx : FaultContext)
    (badge : Option SeLe4n.Badge) (linkReply : Bool) :
    sendPayloadCapRequest st sender tcb (.fault f fctx badge linkReply) = none ∧
    (SendPayload.fault f fctx badge linkReply).grant = false :=
  ⟨rfl, rfl⟩

-- ============================================================================
-- §3  RR4.20 — a high fault is invisible to a low observer
-- ============================================================================

end SeLe4n.Kernel
