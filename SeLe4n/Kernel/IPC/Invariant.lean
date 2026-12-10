-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Invariant.Defs
import SeLe4n.Kernel.IPC.Invariant.EndpointPreservation
import SeLe4n.Kernel.IPC.Invariant.CallReplyRecv
import SeLe4n.Kernel.IPC.Invariant.NotificationPreservation
import SeLe4n.Kernel.IPC.Invariant.QueueNoDup
import SeLe4n.Kernel.IPC.Invariant.QueueMembership
import SeLe4n.Kernel.IPC.Invariant.QueueNextBlocking
import SeLe4n.Kernel.IPC.Invariant.Structural
import SeLe4n.Kernel.IPC.Invariant.QueueSplicePreservation
import SeLe4n.Kernel.IPC.Invariant.TimeoutAbortPreservation

/-! # IPC Invariant Preservation — Re-export Hub

Decomposed into:
- **Defs**: Core invariant definitions (ipcInvariant, ipcInvariantFull,
  dualQueueSystemInvariant, ipcSchedulerContractPredicates, notification
  well-formedness, notification waiter consistency).
- **EndpointPreservation**: endpointReply, endpointSendDual, endpointReceiveDual,
  and endpointQueueRemoveDual invariant preservation proofs.
- **CallReplyRecv**: endpointCall and endpointReplyRecv compound operation
  invariant preservation proofs.
- **NotificationPreservation**: notificationSignal and notificationWait
  invariant preservation proofs.
- **Structural**: WS-H5 intrusive dual-queue structural invariants,
  contextMatchesCurrent preservation, allPendingMessagesBounded preservation,
  and ipcInvariantFull composition theorems.
- **QueueSplicePreservation**: the mid-queue endpoint splice
  (`endpointQueueRemoveDual`) decomposed once as `SpliceShape`, and every
  `ipcInvariantFull` conjunct carried across it — nineteen unconditionally,
  the membership conjunct relaxed at the removed thread.  Since WS-OD OD1.3 it
  also carries the *other* removal: `endpointQueueRemove_agrees_with_dual` is
  the theorem OD1.1's comment stood in for, and it transfers the whole surface
  pointwise.
- **TimeoutAbortPreservation**: `abortPendingIpcOnEndpoint`'s bundle carriage —
  the splice's half composed with the receive-completing store's, plus the
  timeout increment staged on top.  Apart from both because it is the first
  place needing the invariant surface *and* the timeout operation.
-/
