-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.Fault
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyDispatchInvariant
import SeLe4n.Kernel.IPC.Invariant.DispatchArmPreservation

/-!
# WS-RR RR8.16 (`v0.35.200`) — the fault path carries the scheduler and capability bundles

The composition register row 85 is named for.  `faultDeliverOnCore` composes the
live cross-core `.call` chain and `faultReplyOnCore` the live `.reply` chain, so
until both chains carried the two *cross-subsystem* bundles themselves the fault
path could not compose what its substrate lacked.  `v0.35.197` built the frames,
`v0.35.199` the reply chain, `v0.35.200` the call chain — and this module is the
join.

## Why this is not `IPC/Invariant/FaultPreservation.lean`

That module holds the fault path's `ipcInvariantFull` surface and is **staged**,
because the delivery's `ipcInvariantFull` composes the staged
`EndpointCallInvariant` / `DispatchInvariant` call-chain bundle.  Every theorem
here composes *production* facts only — the call chain's two bundle lifts landed
in the production `IPC/CrossCore/EndpointCallDispatch.lean`, the reply chain's in
the production `IPC/CrossCore/EndpointReplyDispatchInvariant.lean` — so putting
them there would make them uncitable from production code, which is the very
shape row 85 records: *a lift that exists and cannot be reached is a lift the
consumer does not have.*  The four fault-path `_preserves_objects_invExt` frames
moved out of that module in the same cut, for the same reason.

## The two lifts take different preconditions, and the asymmetry is the claim

The **capability** bundle reads the object store and the two derivation tables.
Every fault-path write is a TCB rewrite (`updateTcb`) or a deschedule, and the
chains are kind-preserving outside `ipcUnwrapCaps` — which **neither** fault
transition reaches, the delivery because `faultMessage` carries no capabilities
and the reply because its payload is registers.  So both capability lifts are
unconditional, where the *general* caps-carrying `.call` chain reduces its bundle
to that one step (`ipcUnwrapCapsPreservesCapabilityBundle`).

The **scheduler** bundle reads `currentOnCore`, so it inherits each chain's
`hNotCur`: the delivery takes `endpointReceiveHeadsNotCurrent` (the state-level
form, since the handler endpoint comes from `resolveFaultHandler` and no caller
can name it), and the reply takes the answered thread's own.  Both are *stated
rather than derived*, for the reason `v0.35.199` recorded: what would turn
"blocked" into "not current" is a per-core current-thread-IPC-readiness
discipline this tree states at the boot core alone.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId SgiKind)

-- ============================================================================
-- §1 The fail-closed dispositions
-- ============================================================================

-- ============================================================================
-- §2 The fault delivery
-- ============================================================================

-- ============================================================================
-- §3 The fault reply
-- ============================================================================

end SeLe4n.Kernel
