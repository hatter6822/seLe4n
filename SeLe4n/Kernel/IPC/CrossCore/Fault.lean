-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Operations.Fault
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallDispatch
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyDispatch
import SeLe4n.Kernel.InformationFlow.Policy

/-!
# WS-RR RR4.12 — fault delivery across cores

The per-core lift of `faultDeliver`.  A thread faults on the core that was
executing it, and its handler may be waiting anywhere in the system, so the
delivery inherits both cross-core substitutions the SM6 IPC transitions use:

* the delivery **is** the live `.call` chain
  (`endpointCallCrossCoreDispatch`): the rendezvous, the SchedContext
  donation and the priority-inheritance walk, in the order the `.call`
  syscall arm runs them.  A remote handler is enqueued on **its own** core and
  the `.reschedule` SGI the runtime fires is surfaced;
* the reply is the live `.reply` chain (`endpointReplyCrossCoreDispatch`),
  which returns the donated SchedContext and reverts the boost;
* the faulting thread is descheduled on **its own** core
  (`removeRunnableOnCore … executingCore`), not on the boot core — the
  bootCore-pinned `faultSuspend` would leave a faulting secondary-core thread
  queued and current where it faulted, which is the multi-core shape of the
  very livelock RR4 exists to close.

Delivery is **total**: no error arm, and both dispositions leave the faulting
thread neither queued nor current on the core it faulted on
(`faultDeliverOnCore_leaves_thread_not_runnable`).

## One delivery, not two

There is deliberately **no** single-core `faultDeliver` beside this.  A
bootCore-pinned form would not be this transition's `bootCoreId` instance —
it would be a *different* transition, since the Call chain's donation and
priority-inheritance legs are per-core — and two fault deliveries that can
diverge is the same defect RR4.25 removes from `trap.rs`'s classification.
The core-independent pieces (handler resolution, the message, the
dispositions, the reply decode) live in `IPC/Operations/Fault.lean`, and
`faultSuspendOnCore … bootCoreId` really is `faultSuspend`.

## Why the whole Call chain and not the bare rendezvous

seL4's `sendFaultIPC` passes `canDonate = true` to `sendIPC`, so a fault
delivered to a **passive** handler donates the faulting thread's scheduling
context — that is how a passive fault handler runs at all.  Composing the
rendezvous alone would have left such a handler with no budget: the fault
message would arrive and nothing would execute, which is the RR4 livelock
with an extra step.  Composing the chain the `.call` arm already runs gets
the donation, the replenishment migration and the priority boost, and gets
their `ipcInvariantFull` preservation with them.

## Why the flow gate is here and not in the information-flow module (§5)

`faultDeliverOnCoreChecked` is the arm `Kernel/FaultEntry.lean` calls, so it
has to be **production**: the live syscall seam gates every endpoint operation
through `syscallEntryChecked`, and an ungated fault delivery would be the one
endpoint flow in the kernel that no policy can refuse.  It reads only
`InformationFlow/Policy.lean` — itself production, and below this module in
the import order — so the gate lives beside the transition it guards.  The
*non-interference* half (projection preservation, message independence) stays
in the staged `InformationFlow/FaultFlow.lean`, which composes the staged
cross-core call NI surface.
-/

namespace SeLe4n.Kernel

open SeLe4n
open SeLe4n.Model
open SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Concurrency

-- ============================================================================
-- §1  Per-core fail-closed dispositions
-- ============================================================================

/-- WS-RR RR4.12: the per-core generalisation of `faultSuspend` — deschedule
the thread on the core it faulted on and mark it `.Inactive`.

The `bootCoreId` instance is exactly the single-core form
(`faultSuspendOnCore_bootCoreId`), the SM5.A backward-compatibility bridge. -/
def faultSuspendOnCore (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId) :
    SystemState :=
  (removeRunnableOnCore st tid c).updateTcb tid fun tcb => { tcb with threadState := .Inactive }

/-- WS-RR RR4.12: at the boot core this is the single-core `faultSuspend`. -/
@[simp] theorem faultSuspendOnCore_bootCoreId (st : SystemState)
    (tid : SeLe4n.ThreadId) : faultSuspendOnCore st tid bootCoreId = faultSuspend st tid :=
  rfl

/-- WS-RR RR4.12: the per-core generalisation of `faultAbandon` — the
reply-declined disposition, retiring the answered fault. -/
def faultAbandonOnCore (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId) :
    SystemState :=
  (removeRunnableOnCore st tid c).updateTcb tid fun tcb =>
    { tcb.setPendingFault none with threadState := .Inactive }

/-- WS-RR RR4.12: and at the boot core, the single-core form. -/
@[simp] theorem faultAbandonOnCore_bootCoreId (st : SystemState)
    (tid : SeLe4n.ThreadId) : faultAbandonOnCore st tid bootCoreId = faultAbandon st tid :=
  rfl

/-- WS-RR RR4.12 (frame): the `.Inactive` store is an object write, so the
scheduler is exactly the deschedule's. -/
theorem faultSuspendOnCore_scheduler_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : CoreId) :
    (faultSuspendOnCore st tid c).scheduler = (removeRunnableOnCore st tid c).scheduler := by
  unfold faultSuspendOnCore
  exact SystemState.updateTcb_scheduler _ _ _

/-- WS-RR RR4.12 (frame): the same for the reply-declined disposition. -/
theorem faultAbandonOnCore_scheduler_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : CoreId) :
    (faultAbandonOnCore st tid c).scheduler = (removeRunnableOnCore st tid c).scheduler := by
  unfold faultAbandonOnCore
  exact SystemState.updateTcb_scheduler _ _ _

-- **WS-RR RR8.16** (`v0.35.200`): relocated here from the staged
-- `IPC/Invariant/FaultPreservation.lean` — a frame over a production transition
-- that reads no staged surface belongs beside that transition, where the
-- production bundle lifts can cite it.

/-- WS-RR RR4.9: and it preserves the object-store invariant. -/
theorem faultSuspendOnCore_preserves_objects_invExt
    (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId)
    (hObjInv : st.objects.invExt) :
    (faultSuspendOnCore st tid c).objects.invExt := by
  unfold faultSuspendOnCore
  exact SystemState.updateTcb_preserves_objects_invExt _ _ _
    (removeRunnableOnCore_objects_invExt st tid c hObjInv)

/-- WS-RR RR4.18: and it preserves the object-store invariant. -/
theorem faultAbandonOnCore_preserves_objects_invExt
    (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId)
    (hObjInv : st.objects.invExt) :
    (faultAbandonOnCore st tid c).objects.invExt := by
  unfold faultAbandonOnCore
  exact SystemState.updateTcb_preserves_objects_invExt _ _ _
    (removeRunnableOnCore_objects_invExt st tid c hObjInv)

/-- **WS-RR RR8.16** (`v0.35.200`): both fail-closed dispositions are
`kindPreservingWrite`s — the deschedule writes only run-queue links and the
`.Inactive` store is `updateTcb` — and neither touches a derivation table. -/
theorem faultSuspendOnCore_kindPreservingWrite (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : CoreId) (hObjInv : st.objects.invExt) :
    kindPreservingWrite st (faultSuspendOnCore st tid c) := by
  unfold faultSuspendOnCore
  exact (removeRunnableOnCore_objectsAgreeOffRunLinks st tid c).kindPreserving.trans
    (SystemState.updateTcb_kindPreservingWrite _ tid _
      (removeRunnableOnCore_objects_invExt st tid c hObjInv))

theorem faultSuspendOnCore_cdt_eq (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId) :
    (faultSuspendOnCore st tid c).cdt = st.cdt := by
  unfold faultSuspendOnCore
  exact (SystemState.updateTcb_cdt _ tid _).trans (removeRunnableOnCore_cdt st tid c)

theorem faultAbandonOnCore_kindPreservingWrite (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : CoreId) (hObjInv : st.objects.invExt) :
    kindPreservingWrite st (faultAbandonOnCore st tid c) := by
  unfold faultAbandonOnCore
  exact (removeRunnableOnCore_objectsAgreeOffRunLinks st tid c).kindPreserving.trans
    (SystemState.updateTcb_kindPreservingWrite _ tid _
      (removeRunnableOnCore_objects_invExt st tid c hObjInv))

theorem faultAbandonOnCore_cdt_eq (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId) :
    (faultAbandonOnCore st tid c).cdt = st.cdt := by
  unfold faultAbandonOnCore
  exact (SystemState.updateTcb_cdt _ tid _).trans (removeRunnableOnCore_cdt st tid c)

/-- **WS-RR RR8.12 Cut C6d** (frame): and the machine mirror is the deschedule's
— the `.Inactive`/`pendingFault := none` store writes the thread's TCB, never
the executing core's register bank. -/
theorem faultAbandonOnCore_machine_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : CoreId) :
    (faultAbandonOnCore st tid c).machine = (removeRunnableOnCore st tid c).machine := by
  unfold faultAbandonOnCore
  exact SystemState.updateTcb_machine _ _ _

/-- WS-RR RR4.12: a suspended thread is out of **its own** core's run queue
and is not its current thread. -/
theorem faultSuspendOnCore_not_runnable (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : CoreId) :
    tid ∉ (faultSuspendOnCore st tid c).scheduler.runQueueOnCore c ∧
    (faultSuspendOnCore st tid c).scheduler.currentOnCore c ≠ some tid := by
  rw [faultSuspendOnCore_scheduler_eq]
  exact ⟨removeRunnableOnCore_not_mem_self st tid c,
         removeRunnableOnCore_currentOnCore_ne_self st tid c⟩

/-- WS-RR RR4.12: and so is an abandoned one. -/
theorem faultAbandonOnCore_not_runnable (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : CoreId) :
    tid ∉ (faultAbandonOnCore st tid c).scheduler.runQueueOnCore c ∧
    (faultAbandonOnCore st tid c).scheduler.currentOnCore c ≠ some tid := by
  rw [faultAbandonOnCore_scheduler_eq]
  exact ⟨removeRunnableOnCore_not_mem_self st tid c,
         removeRunnableOnCore_currentOnCore_ne_self st tid c⟩

-- ============================================================================
-- §2  RR4.12 — the cross-core delivery transition
-- ============================================================================

/-- WS-RR RR4.12: what a cross-core fault delivery produces alongside the
post-state — the disposition, and the optional SGI the runtime must fire once
the state is committed (the handler's home core, when the handler was woken on
a core other than the faulting one). -/
structure FaultDeliveryResult where
  /-- Delivered to a handler endpoint, or suspended fail-closed. -/
  disposition : FaultDisposition
  /-- The cross-core poke to fire after the commit, if any.  `none` on the
      suspend path: a thread that was descheduled on the core it faulted on
      needs no remote core told about it, and the executing core's own
      rescheduling is the trap path's business — exactly the posture the
      `.call` chain takes for its blocked caller. -/
  sgi : Option (CoreId × SgiKind) := none
  deriving Repr, DecidableEq, Inhabited

/-- WS-RR RR4.11/RR4.12 (**fault delivery**): send a thread's fault to its
handler from the core it faulted on, or fail closed.

seL4's `handleFault`, whole:

```c
void handleFault(tcb_t *tptr) {
    if (sendFaultIPC(tptr) != EXCEPTION_NONE) handleDoubleFault(tptr, fault);
}
```

`sendFaultIPC` resolves the handler capability, checks its rights, and issues
a **Call** carrying the fault message — which is exactly
`endpointCallCrossCoreDispatch`, the transition the live `.call` syscall arm
runs.  Every failure converges on `faultSuspendOnCore`.

**Total by construction.**  There is no error arm, so no caller can decline to
handle one, and both dispositions leave the thread not runnable on the core it
faulted on.  The Call chain returns the **pre-state** on its error arm, so the
suspend runs on the state the thread faulted in and no partial Call is ever
observable.

**The woken handler's frame is staged** (review round, PR #887): when the
handler was already blocked in its receive, the Call wakes it with the fault
in `pendingMessage`, and — as the live `.call` arm does through
`Architecture.stageWokenDelivery` — its return frame (`x0` badge, `x1` the
`MessageInfo` carrying the `seL4_Fault_tag`, `x2`-`x5` the first four fault
words) is written into its saved registers here, so the context restore
hands it the message rather than its stale receive-syscall registers.  The
installed-capability count is the transfer summary's, which is `0` for a
fault message.  A handler that receives *later* (the queued ordering) is
staged by its own `.receive` arm.

**On the ordering.** seL4 writes `tptr->tcbFault` *before* `sendIPC`; here the
record is applied to the post-state of each arm.  The two are observationally
identical — `pendingFault` is written only by this path and read only by the
fault reply, and no step inside the Call or the suspend reads it — and the
post-state form is what lets both arms' `ipcInvariantFull` preservation be a
composition of theorems that already exist
(`IPC/Invariant/FaultPreservation.lean`), rather than a re-proof of the Call's
whole precondition pack transported across an extra TCB write. -/
def faultDeliverOnCore (st : SystemState) (tid : SeLe4n.ThreadId) (f : Fault)
    (ctx : FaultContext) (executingCore : CoreId) :
    SystemState × FaultDeliveryResult :=
  let tf : ThreadFault := { fault := f, context := ctx }
  match resolveFaultHandler st tid with
  | .error _ =>
      (recordPendingFault (faultSuspendOnCore st tid executingCore) tid tf,
       { disposition := .suspended })
  | .ok tgt =>
      -- Review round (PR #887): capture the receive-queue head the Call will
      -- wake, exactly as the live `.call` arm does, so the woken handler's
      -- **return frame** is staged below.  Without it the handler's saved
      -- `x1`/`x2`-`x5` stayed whatever its receive syscall left there, and
      -- once the context restore installs it the handler would resume with
      -- neither the fault tag nor `MR0`-`MR3` — the frame the ABI promises.
      let wokenReceiver? := (st.getEndpoint? tgt.endpoint).bind (·.receiveQ.head)
      match endpointCallCrossCoreDispatch tgt.endpoint tid
          (.fault f ctx tgt.cap.badge tgt.cap.canLinkReply) executingCore st with
      | (_, .error _) =>
          (recordPendingFault (faultSuspendOnCore st tid executingCore) tid tf,
           { disposition := .suspended })
      | (st', .ok (summary, sgi?)) =>
          (recordPendingFault
             (Architecture.stageWokenDelivery st' wokenReceiver? summary.capInfo)
             tid tf,
           { disposition := .delivered tgt.endpoint, sgi := sgi? })

/-- WS-RR RR4.10: a fault whose handler does not resolve — for any reason —
takes the fail-closed path. -/
theorem faultDeliverOnCore_suspends_on_unresolvable (st : SystemState)
    (tid : SeLe4n.ThreadId) (f : Fault) (ctx : FaultContext) (c : CoreId)
    (e : KernelError) (hErr : resolveFaultHandler st tid = .error e) :
    faultDeliverOnCore st tid f ctx c =
      (recordPendingFault (faultSuspendOnCore st tid c) tid { fault := f, context := ctx },
       { disposition := .suspended }) := by
  unfold faultDeliverOnCore; rw [hErr]

/-- WS-RR RR4.10 (**the negative**): a thread whose fault-handler slot is empty suspends
on its own core. -/
theorem faultDeliverOnCore_suspends_without_handler (st : SystemState)
    (tid : SeLe4n.ThreadId) (f : Fault) (ctx : FaultContext) (c : CoreId) (tcb : TCB)
    (hTcb : st.getTcb? tid = some tcb) (hNone : tcb.faultHandlerCap = none) :
    faultDeliverOnCore st tid f ctx c =
      (recordPendingFault (faultSuspendOnCore st tid c) tid { fault := f, context := ctx },
       { disposition := .suspended }) :=
  faultDeliverOnCore_suspends_on_unresolvable st tid f ctx c _
    (resolveFaultHandler_none_of_noHandler st tid tcb hTcb hNone)

/-- WS-RR RR4.12: the fail-closed path fires no SGI — nothing was woken. -/
theorem faultDeliverOnCore_suspended_no_sgi (st : SystemState)
    (tid : SeLe4n.ThreadId) (f : Fault) (ctx : FaultContext) (c : CoreId)
    (e : KernelError) (hErr : resolveFaultHandler st tid = .error e) :
    (faultDeliverOnCore st tid f ctx c).2.sgi = none := by
  rw [faultDeliverOnCore_suspends_on_unresolvable st tid f ctx c e hErr]

/-- WS-RR RR4.11: the disposition is binary — the delivery either reached an
endpoint or suspended the thread.  There is no third outcome, and in
particular none that leaves the thread where it was. -/
theorem faultDeliverOnCore_disposition_total (st : SystemState)
    (tid : SeLe4n.ThreadId) (f : Fault) (ctx : FaultContext) (c : CoreId) :
    (∃ epId, (faultDeliverOnCore st tid f ctx c).2.disposition = .delivered epId) ∨
    (faultDeliverOnCore st tid f ctx c).2.disposition = .suspended := by
  cases h : (faultDeliverOnCore st tid f ctx c).2.disposition with
  | delivered epId => exact Or.inl ⟨epId, rfl⟩
  | suspended => exact Or.inr rfl

/-- WS-RR RR4.11: a delivered fault went to the endpoint the thread's own
`faultHandler` capability names, and the post-state is the Call chain's with
the fault recorded.  The delivery adds nothing else — which is what lets
`faultDeliverOnCore_preserves_ipcInvariantFull` be a composition rather than a
re-proof. -/
theorem faultDeliverOnCore_delivered_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (f : Fault) (ctx : FaultContext) (c : CoreId) (tgt : FaultHandlerTarget)
    (st' : SystemState) (summary : CapTransferSummary)
    (sgi? : Option (CoreId × SgiKind))
    (hRes : resolveFaultHandler st tid = .ok tgt)
    (hCall : endpointCallCrossCoreDispatch tgt.endpoint tid
        (.fault f ctx tgt.cap.badge tgt.cap.canLinkReply) c st = (st', .ok (summary, sgi?))) :
    faultDeliverOnCore st tid f ctx c =
      (recordPendingFault
         (Architecture.stageWokenDelivery st'
           ((st.getEndpoint? tgt.endpoint).bind (·.receiveQ.head)) summary.capInfo)
         tid { fault := f, context := ctx },
       { disposition := .delivered tgt.endpoint, sgi := sgi? }) := by
  unfold faultDeliverOnCore; rw [hRes]; simp only; rw [hCall]

-- ============================================================================
-- §3  RR4.13–RR4.15 — the fault reply
-- ============================================================================

/-- The core an abandon deschedules the faulted thread on: the core it is
placed on (`placedCoreOf?`, its run-queue links or a current slot — seL4's
`tcbSchedDequeue` reads the thread's own queue membership), else its home core,
where it is neither queued nor running and the deschedule is a no-op on it. -/
def faultAbandonCore (st : SystemState) (faulted : SeLe4n.ThreadId) : CoreId :=
  (placedCoreOf? st faulted).getD (determineTargetCore st faulted)

/-- WS-RR RR4.14/RR4.15: apply a decoded reply outcome to the faulted thread —
restart it with the frame the handler chose, or leave it inactive.

An abandoned thread is descheduled where it is placed (`faultAbandonCore`), not
on the replier's core: the reply chain woke it onto its home core, and the
handler may be running anywhere. -/
def faultReplyApplyOnCore (st : SystemState) (faulted : SeLe4n.ThreadId)
    (outcome : FaultReplyOutcome) : SystemState :=
  match outcome with
  | .restart frame => applyFaultRestart st faulted frame
  | .abandon       => faultAbandonOnCore st faulted (faultAbandonCore st faulted)

/-- WS-RR RR4.13–RR4.15 (**the fault reply**): a handler answers the fault its
client is blocked on.

Three stages, in seL4's order (`doReplyTransfer`'s fault branch):

1. **decode** the reply against the fault the thread carries — the reason
   `TCB.pendingFault` exists, since nothing else on this path knows which
   fault is being answered;
2. **unblock** through the live `.reply` chain
   (`endpointReplyCrossCoreDispatch`), which brings three things with it: the
   replay barrier (only a thread still in `.blockedOnReply` with a recorded
   target is delivered, so a consumed reply cannot be answered twice), the
   **return of the donated SchedContext** the delivery lent a passive
   handler, and the reversion of the priority-inheritance boost;
3. **apply** the outcome: install the restart frame, or leave the thread
   inactive.

The delivered message is `IpcMessage.empty` — a fault reply's payload is
*registers*, not message registers, and the register writeback is stage 3.

**Where the authority is.**  This transition, like `endpointReplyOnCore`
beneath it, does **not** gate on the replier's identity: `replier` is carried
for the donation return and the audit record, not checked against the server
the Call recorded.  The authority to answer a fault is the **reply
capability** the fault Call linked (RR4.13): the live `.reply` dispatch arm
resolves the invoked reply object to its recorded `caller` and reaches this
transition only for that thread, so a thread that does not hold a capability
to the faulted thread's reply object cannot name it here.  A delegated reply
capability (copied or minted to another server) is legitimate authority, as it
is for every seL4-MCS reply — which is why the gate is the capability and not
the thread.  A direct below-API caller therefore has to bring its own
authorisation; the dispatch arm is the one that has it.

Fails `.illegalState` for a thread carrying no fault: that is the *ordinary*
reply's business, and answering it here would let a handler rewrite a
non-faulted thread's program counter. -/
def faultReplyOnCore (replier faulted : SeLe4n.ThreadId) (mi : MessageInfo)
    (regs : Array SeLe4n.RegValue) (executingCore : CoreId) (st : SystemState)
    (keepCurrent : Bool := false) :
    SystemState × Except KernelError (FaultReplyOutcome × Option (CoreId × SgiKind)) :=
  match st.getTcb? faulted with
  | none => (st, .error .objectNotFound)
  | some tcb =>
      match tcb.pendingFault with
      | none => (st, .error .illegalState)
      | some tf =>
          let outcome := decodeFaultReply tf.fault tf.context mi regs
          match endpointReplyCrossCoreDispatch replier faulted IpcMessage.empty
              executingCore st keepCurrent with
          | (_, .error e) => (st, .error e)
          | (st', .ok sgi?) =>
              (faultReplyApplyOnCore st' faulted outcome, .ok (outcome, sgi?))

/-- WS-RR RR4.14: **a thread carrying no fault cannot be fault-replied to.**
The negative that keeps a handler from using the fault path to move an
arbitrary thread's program counter, and keeps a second reply from re-answering
a fault the first already retired (`applyFaultRestart` clears it). -/
theorem faultReplyOnCore_rejects_unfaulted (replier faulted : SeLe4n.ThreadId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (c : CoreId)
    (st : SystemState) (tcb : TCB)
    (hTcb : st.getTcb? faulted = some tcb) (hNone : tcb.pendingFault = none) :
    faultReplyOnCore replier faulted mi regs c st = (st, .error .illegalState) := by
  simp [faultReplyOnCore, hTcb, hNone]

/-- WS-RR RR4.14: and a thread that is not a TCB at all. -/
theorem faultReplyOnCore_rejects_nonThread (replier faulted : SeLe4n.ThreadId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (c : CoreId)
    (st : SystemState) (hNone : st.getTcb? faulted = none) :
    faultReplyOnCore replier faulted mi regs c st = (st, .error .objectNotFound) := by
  simp [faultReplyOnCore, hNone]

/-- WS-RR RR4.14: the outcome a `faultReplyOnCore` reports is exactly what the
carried fault decodes the reply to — the reply semantics are the decoder's,
and the transition adds nothing to them. -/
theorem faultReplyOnCore_outcome_eq (replier faulted : SeLe4n.ThreadId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (c : CoreId)
    (st st' : SystemState) (tcb : TCB) (tf : ThreadFault)
    (outcome : FaultReplyOutcome) (sgi? : Option (CoreId × SgiKind))
    (hTcb : st.getTcb? faulted = some tcb) (hFault : tcb.pendingFault = some tf)
    (hStep : faultReplyOnCore replier faulted mi regs c st = (st', .ok (outcome, sgi?))) :
    outcome = decodeFaultReply tf.fault tf.context mi regs := by
  unfold faultReplyOnCore at hStep
  rw [hTcb] at hStep
  simp only [hFault] at hStep
  split at hStep
  · exact absurd (congrArg Prod.snd hStep) (by simp)
  · have := congrArg Prod.snd hStep
    simp only at this
    exact (congrArg Prod.fst (Except.ok.inj this)).symm

/-- WS-RR RR4.14 (**resume**): a reply that overrides nothing restarts the
thread at the instruction that faulted, with the registers it had.  This is the
ordinary VM-fault answer: the handler mapped the page, the thread retries the
access — and it is a *resume after handler action*, which is exactly what
RR4.19 permits and the pre-RR4 abort path did without. -/
theorem faultReplyOnCore_resume_restores_faultIP (replier faulted : SeLe4n.ThreadId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (c : CoreId)
    (st st' : SystemState) (tcb : TCB) (tf : ThreadFault)
    (outcome : FaultReplyOutcome) (sgi? : Option (CoreId × SgiKind))
    (hTcb : st.getTcb? faulted = some tcb) (hFault : tcb.pendingFault = some tf)
    (hLabel : mi.label = 0) (hLen : mi.length = 0)
    (hStep : faultReplyOnCore replier faulted mi regs c st = (st', .ok (outcome, sgi?))) :
    outcome = .restart (faultRestartFrameOfContext tf.context) ∧
    outcome.restartPC? = some tf.context.faultIP := by
  have hOut := faultReplyOnCore_outcome_eq replier faulted mi regs c st st' tcb tf outcome
    sgi? hTcb hFault hStep
  rw [hOut, decodeFaultReply_resume_of_empty tf.fault tf.context mi regs hLabel hLen]
  exact ⟨rfl, rfl⟩

/-- WS-RR RR4.15 (**restart**): an unknown-syscall reply carrying a restart PC
moves the thread there instead — the thread does **not** resume at the
instruction that trapped. -/
theorem faultReplyOnCore_restart_moves_pc (replier faulted : SeLe4n.ThreadId)
    (n : UInt64) (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (c : CoreId)
    (st st' : SystemState) (tcb : TCB) (tf : ThreadFault)
    (outcome : FaultReplyOutcome) (sgi? : Option (CoreId × SgiKind))
    (hTcb : st.getTcb? faulted = some tcb) (hFault : tcb.pendingFault = some tf)
    (hKind : tf.fault = .unknownSyscall n)
    (hLabel : mi.label = 0) (hLen : 8 < mi.length) (hArr : 8 < regs.size)
    (hStep : faultReplyOnCore replier faulted mi regs c st = (st', .ok (outcome, sgi?))) :
    outcome.restartPC? = some (wordAt regs 8) := by
  have hOut := faultReplyOnCore_outcome_eq replier faulted mi regs c st st' tcb tf outcome
    sgi? hTcb hFault hStep
  rw [hOut, hKind]
  exact decodeFaultReply_unknownSyscall_restartPC n tf.context mi regs hLabel hLen hArr

/-- WS-RR RR4.15 (**abandon**): a nonzero reply label on a register-carrying
fault leaves the thread unrunnable — the handler's "do not continue", obeyed. -/
theorem faultReplyOnCore_abandon_not_runnable (replier faulted : SeLe4n.ThreadId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (c : CoreId)
    (st st' : SystemState) (tcb : TCB) (tf : ThreadFault)
    (outcome : FaultReplyOutcome) (sgi? : Option (CoreId × SgiKind))
    (hTcb : st.getTcb? faulted = some tcb) (hFault : tcb.pendingFault = some tf)
    (hLabel : mi.label ≠ 0)
    (hArm : (∃ n, tf.fault = .unknownSyscall n) ∨
            (∃ n c, tf.fault = .userException n c))
    (hStep : faultReplyOnCore replier faulted mi regs c st = (st', .ok (outcome, sgi?))) :
    outcome = .abandon ∧
    ∃ home : CoreId,
      faulted ∉ st'.scheduler.runQueueOnCore home ∧
      st'.scheduler.currentOnCore home ≠ some faulted := by
  have hOut := faultReplyOnCore_outcome_eq replier faulted mi regs c st st' tcb tf outcome
    sgi? hTcb hFault hStep
  have hAb : outcome = .abandon := by
    rw [hOut]
    exact decodeFaultReply_abandon_of_label tf.fault tf.context mi regs hLabel hArm
  refine ⟨hAb, ?_⟩
  unfold faultReplyOnCore at hStep
  rw [hTcb] at hStep
  simp only [hFault] at hStep
  split at hStep
  · exact absurd (congrArg Prod.snd hStep) (by simp)
  · rename_i stR sgiR hReply
    have hSt : faultReplyApplyOnCore stR faulted
        (decodeFaultReply tf.fault tf.context mi regs) = st' :=
      congrArg Prod.fst hStep
    have hOutR : decodeFaultReply tf.fault tf.context mi regs = .abandon := by
      rw [← hOut]; exact hAb
    refine ⟨faultAbandonCore stR faulted, ?_, ?_⟩ <;>
      · rw [← hSt]
        simp only [faultReplyApplyOnCore, hOutR]
        first
          | exact (faultAbandonOnCore_not_runnable stR faulted _).1
          | exact (faultAbandonOnCore_not_runnable stR faulted _).2

-- ============================================================================
-- §4  RR4.14/RR4.15 — the reply seam: seL4's `doReplyTransfer` branch
-- ============================================================================

/-- WS-RR RR4.14: does this thread have an unanswered fault?

The predicate the reply path branches on.  It is exactly seL4's
`receiver->tcbFault != seL4_Fault_NullFault` test in `doReplyTransfer`, and it
is a **pre-state** read of the answered thread's own TCB. -/
noncomputable def threadHasPendingFault (st : SystemState) (tid : SeLe4n.ThreadId) : Bool :=
  ((st.getTcb? tid).bind (·.pendingFault)).isSome

/-- WS-ZA ZA6.31: the compiled `threadHasPendingFault` — the kind code of the
thread's fault record tested in place (`TCB.pendingFault_isSome`), so every
reply's branch test builds no decoded record. -/
@[inline] def threadHasPendingFaultImpl (st : SystemState) (tid : SeLe4n.ThreadId) : Bool :=
  match st.getTcb? tid with
  | some t => t.faultWords.isFault
  | none => false

@[csimp] theorem threadHasPendingFault_eq_impl :
    @threadHasPendingFault = @threadHasPendingFaultImpl := by
  funext st tid
  unfold threadHasPendingFault threadHasPendingFaultImpl
  cases st.getTcb? tid with
  | none => rfl
  | some t => exact TCB.pendingFault_isSome t

@[simp] theorem threadHasPendingFault_of_none (st : SystemState) (tid : SeLe4n.ThreadId)
    (h : st.getTcb? tid = none) : threadHasPendingFault st tid = false := by
  simp [threadHasPendingFault, h]

theorem threadHasPendingFault_eq_false_iff (st : SystemState) (tid : SeLe4n.ThreadId) :
    threadHasPendingFault st tid = false ↔
      ∀ tcb, st.getTcb? tid = some tcb → tcb.pendingFault = none := by
  unfold threadHasPendingFault
  cases hT : st.getTcb? tid with
  | none => simp
  | some tcb =>
      cases hF : tcb.pendingFault with
      | none => simp [hF]
      | some tf => simp [hF]

/-- WS-ZA ZA6.22: **a thread whose blocking IPC is cancelled carries no fault.**
Every cancellation restore is `restoreToReadyStaging`'s field clear
(`TCB.restoredToReady`), which retires the fault record as seL4's `cancelIPC`
resets `tcbFault`.  So a fault-blocked thread whose fault IPC is destroyed
leaves the cancellation unfaulted, and the reply seam never answers its later
ordinary Call through the fault branch (`replyTransferOnCore_of_no_fault`). -/
theorem threadHasPendingFault_restoreToReadyStaging (st : SystemState)
    (tid : SeLe4n.ThreadId) (restart : Bool)
    (hInv : st.objects.invExt) :
    threadHasPendingFault (Lifecycle.Suspend.restoreToReadyStaging st tid restart) tid = false := by
  rw [threadHasPendingFault_eq_false_iff]
  intro tcb h
  unfold Lifecycle.Suspend.restoreToReadyStaging at h
  rw [SystemState.updateTcb_getTcb?_self _ _ _ hInv] at h
  cases hT : st.getTcb? tid with
  | none => rw [hT] at h; cases h
  | some t => rw [hT] at h; cases h; cases restart <;> rfl

/-- WS-ZA ZA6.22: **a thread carrying a fault record is fault-blocked or
`.Inactive`.**  A fault is recorded on the faulting thread as its fault IPC
blocks it on the handler's endpoint (`.blockedOnCall`) or in the handler's
reply (`.blockedOnReply`); a fault with no handler leaves it `.Inactive`
(`faultSuspendOnCore`).  It is retired by the handler's reply
(`applyFaultRestart`, `faultAbandon`), by every cancellation restore
(`TCB.restoredToReady`), by the budget-timeout abort
(`abortPendingIpcOnEndpoint`) and by a resume (`retirePendingFaultForResume`), each
before the thread runs again.  So a thread that runs, and in particular one
that issues an ordinary Call, carries none
(`threadHasPendingFault_eq_false_of_faultRecordParked`). -/
def _root_.SeLe4n.Model.SystemState.faultRecordParked (st : SystemState) : Prop :=
  ∀ t tcb, st.getTcb? t = some tcb → tcb.pendingFault.isSome →
    tcb.threadState = .Inactive ∨ (∃ e, tcb.ipcState = .blockedOnCall e) ∨
      (∃ e r, tcb.ipcState = .blockedOnReply e r)

/-- WS-ZA ZA6.22 (**the fault-reply guard**): under `faultRecordParked`, a
thread that is not `.Inactive` and is blocked on nothing carries no fault, so
the Call it issues is answered through the reply seam's ordinary branch. -/
theorem threadHasPendingFault_eq_false_of_faultRecordParked {st : SystemState}
    {t : SeLe4n.ThreadId} {tcb : TCB} (h : st.faultRecordParked)
    (hT : st.getTcb? t = some tcb) (hReady : tcb.ipcState = .ready)
    (hAct : tcb.threadState ≠ .Inactive) :
    threadHasPendingFault st t = false := by
  rw [threadHasPendingFault_eq_false_iff]
  intro tcb' hT'
  rw [hT] at hT'; cases hT'
  cases hF : tcb.pendingFault with
  | none => rfl
  | some _ =>
    rcases h t tcb hT (by rw [hF]; rfl) with hI | ⟨_, hC⟩ | ⟨_, _, hR⟩
    · exact absurd hI hAct
    · rw [hReady] at hC; cases hC
    · rw [hReady] at hR; cases hR

/-- WS-ZA ZA6.22: **every cancellation restore keeps `faultRecordParked`**: the
restored thread leaves it with no fault record, and no other thread is
written. -/
theorem faultRecordParked_restoreToReadyStaging {st : SystemState}
    (tid : SeLe4n.ThreadId) (restart : Bool)
    (hInv : st.objects.invExt) (h : st.faultRecordParked) :
    (Lifecycle.Suspend.restoreToReadyStaging st tid restart).faultRecordParked := by
  intro t tcb hT hF
  by_cases hEq : t = tid
  · subst hEq
    have hNo := (threadHasPendingFault_eq_false_iff _ _).mp
      (threadHasPendingFault_restoreToReadyStaging st t restart hInv) tcb hT
    rw [hNo] at hF; cases hF
  · unfold Lifecycle.Suspend.restoreToReadyStaging at hT
    rw [SystemState.updateTcb_getTcb?_ne _ _ _ hInv t
      (fun h => hEq (SeLe4n.ThreadId.toObjId_injective _ _ h.symm))] at hT
    exact h t tcb hT hF

/-- WS-ZA ZA6.22: **the budget-timeout abort keeps `faultRecordParked`**, as
every cancellation restore does (`faultRecordParked_restoreToReadyStaging`):
the aborted thread leaves it with no fault record, the splice rewrites only
its neighbours' queue links, and no other thread is written. -/
theorem abortPendingIpcOnEndpoint_faultRecordParked {endpointId : SeLe4n.ObjId}
    {isReceiveQ : Bool} {tid : SeLe4n.ThreadId} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (hStep : abortPendingIpcOnEndpoint endpointId isReceiveQ tid st = .ok st')
    (h : st.faultRecordParked) : st'.faultRecordParked := by
  obtain ⟨st1, tcb1, hRem, -, hStore⟩ := abortPendingIpcOnEndpoint_shape hStep
  have hInv1 := endpointQueueRemove_preserves_objects_invExt _ _ _ _ _ hInv hRem
  intro t tcb hT hF
  have hO := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
  by_cases hEq : t.toObjId = tid.toObjId
  · rw [hEq, storeObject_objects_eq st1 st' tid.toObjId _ hInv1 hStore] at hO
    cases hO
    cases hF
  · rw [storeObject_objects_ne st1 st' tid.toObjId t.toObjId _ hEq hInv1 hStore] at hO
    obtain ⟨ot, hot, hf⟩ := endpointQueueRemove_getTcb_backward_upToField
      (fun x : TCB => (x.pendingFault, x.threadState, x.ipcState)) (fun _ _ _ _ => rfl)
      _ _ _ st st1 hInv hRem _ tcb hO
    simp only [Prod.mk.injEq] at hf
    obtain ⟨hPf, hTs, hIs⟩ := hf
    have hOt : st.getTcb? t = some ot := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hot
    rw [← hTs, ← hIs]
    exact h t ot hOt (by rw [hPf]; exact hF)

/-- WS-RR RR4.14/RR4.15 (**the reply seam**): seL4's `doReplyTransfer`, whose
first act is to ask whether the thread being answered is faulted.

```c
if (receiver->tcbFault == seL4_Fault_NullFault) {
    doIPCTransfer(...); setThreadState(receiver, ThreadState_Running);
} else {
    bool_t restart = handleFaultReply(receiver, sender);
    receiver->tcbFault = seL4_Fault_NullFault;
    setThreadState(receiver, restart ? ThreadState_Restart : ThreadState_Inactive);
}
```

Without this branch the fault reply mechanism is unreachable: a handler answers
with the ordinary `seL4_Reply` on the reply capability the fault Call gave it,
so if the reply path does not consult `tcbFault`, the answered thread is woken
`.ready` with its saved PC still addressing the instruction that faulted, its
fault never retired, and `decodeFaultReply` never consulted — RR4's livelock,
one step further along.

The two branches differ in what they leave behind, which is why the frame
staging is inside rather than after: an ordinary reply stages the delivered
message for the woken caller (WS-RA RA.B.5b), while a fault reply installs a
**restart frame** (or abandons the thread) and has no delivered message to
stage.  Both branches fail closed with the post-state discarded.

## `.replyRecv` gives the same answer

`.replyRecv` — the idiomatic server loop, and the one a real fault handler
uses — answers a faulted caller through the same decode and outcome: its arm's
transition `replyRecvTransferOnCore` (`IPC/CrossCore/EndpointReplyRecv.lean`)
reads the caller's fault record off the pre-state, runs the reply leg with the
empty message this branch delivers, and ends with `faultReplyApplyOnCore` in
place of the delivered-message staging, the receive leg and the donation return
running between unchanged. -/
def replyTransferOnCore (replier callerTid : SeLe4n.ThreadId) (mi : MessageInfo)
    (regs : Array SeLe4n.RegValue) (msg : IpcMessage) (grant : Bool) (executingCore : CoreId)
    (st : SystemState) (keepCurrent : Bool := false) :
    Except KernelError (Unit × SystemState) :=
  if threadHasPendingFault st callerTid then
    match faultReplyOnCore replier callerTid mi regs executingCore st keepCurrent with
    | (st', .ok _) => .ok ((), st')
    | (_, .error e) => .error e
  else
    match endpointReplyCrossCoreDispatch replier callerTid msg executingCore st keepCurrent with
    | (st', .ok _) =>
        -- seL4's `doReplyTransfer` → `doIPCTransfer` under the reply
        -- capability's grant right: the replier's extra capabilities go to the
        -- caller's receive slot, and the frame reports the transfer.
        match replyTransferCaps st replier callerTid grant st' with
        | .ok (summary, st'') =>
            .ok ((), Architecture.stageDeliveredMessage st'' callerTid summary.capInfo)
        | .error e => .error e
    | (_, .error e) => .error e

/-- WS-RR RR4.14: on a thread carrying **no** fault the seam is exactly the
pre-RR4 reply arm — same dispatch, same frame staging, same errors.  This is
what lets every existing `.reply` theorem transfer with one pre-state
hypothesis rather than be re-proved. -/
theorem replyTransferOnCore_of_no_fault (replier callerTid : SeLe4n.ThreadId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (msg : IpcMessage) (grant : Bool)
    (c : CoreId) (st : SystemState)
    (hNoFault : threadHasPendingFault st callerTid = false) (keep : Bool := false) :
    replyTransferOnCore replier callerTid mi regs msg grant c st keep =
      (match endpointReplyCrossCoreDispatch replier callerTid msg c st keep with
       | (st', .ok _) =>
           match replyTransferCaps st replier callerTid grant st' with
           | .ok (summary, st'') =>
               .ok ((), Architecture.stageDeliveredMessage st'' callerTid summary.capInfo)
           | .error e => .error e
       | (_, .error e) => .error e) := by
  simp [replyTransferOnCore, hNoFault]

/-- **A reply that transfers nothing** (`replyTransferCaps_of_inert`: no grant
right, no buffer, or no receive slot) on a thread carrying no fault is the
dispatch and the staging of a frame reporting no capability. -/
theorem replyTransferOnCore_of_no_fault_inert (replier callerTid : SeLe4n.ThreadId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (msg : IpcMessage) (grant : Bool)
    (c : CoreId) (st : SystemState) (ct : TCB)
    (hNoFault : threadHasPendingFault st callerTid = false)
    (hT : st.getTcb? callerTid = some ct)
    (hW : replyTransferInert st replier ct grant = true) (keep : Bool := false) :
    replyTransferOnCore replier callerTid mi regs msg grant c st keep =
      (match endpointReplyCrossCoreDispatch replier callerTid msg c st keep with
       | (st', .ok _) => .ok ((), Architecture.stageDeliveredMessage st' callerTid 0)
       | (_, .error e) => .error e) := by
  rw [replyTransferOnCore_of_no_fault replier callerTid mi regs msg grant c st hNoFault keep]
  rcases endpointReplyCrossCoreDispatch replier callerTid msg c st keep with ⟨st', _ | _⟩
  · rfl
  · simp only [replyTransferCaps_of_inert st replier callerTid grant ct hT hW st',
      CapTransferSummary.capInfo_empty]

/-- WS-RR RR4.15: and on a faulted thread it is the fault reply — the decode,
the restart-or-abandon, and no delivered-message staging. -/
theorem replyTransferOnCore_of_fault (replier callerTid : SeLe4n.ThreadId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (msg : IpcMessage) (grant : Bool)
    (c : CoreId) (st : SystemState)
    (hFault : threadHasPendingFault st callerTid = true) (keep : Bool := false) :
    replyTransferOnCore replier callerTid mi regs msg grant c st keep =
      (match faultReplyOnCore replier callerTid mi regs c st keep with
       | (st', .ok _) => .ok ((), st')
       | (_, .error e) => .error e) := by
  simp [replyTransferOnCore, hFault]

/-- WS-RR RR4.15: **a fault reply retires the fault it answered**, on both
outcomes — so a second reply through this seam takes the *ordinary* branch, and
`faultReplyOnCore_rejects_unfaulted` refuses it there.

Stated at the transition level rather than re-derived here: the restart arm's
clear is `applyFaultRestart_clears_pendingFault` and the abandon arm's is
`faultAbandonOnCore_clears_pendingFault`, both of which need the answered
thread's TCB and the object-store invariant at the *reply dispatch's* post-state
— facts a caller has and this seam does not.  The composed statement is
exercised end to end in `tests/FaultHandlingSuite.lean` §7 ("a second reply
finds no outstanding fault to answer"). -/
theorem replyTransferOnCore_fault_branch_applies (replier callerTid : SeLe4n.ThreadId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (msg : IpcMessage) (grant : Bool)
    (c : CoreId) (st stR st' : SystemState) (tcb : TCB) (tf : ThreadFault)
    (sgi? : Option (CoreId × SgiKind))
    (hTcb : st.getTcb? callerTid = some tcb)
    (hFault : tcb.pendingFault = some tf)
    (hRep : endpointReplyCrossCoreDispatch replier callerTid IpcMessage.empty c st
      = (stR, .ok sgi?))
    (hStep : replyTransferOnCore replier callerTid mi regs msg grant c st = .ok ((), st')) :
    st' = faultReplyApplyOnCore stR callerTid (decodeFaultReply tf.fault tf.context mi regs) := by
  have hHas : threadHasPendingFault st callerTid = true := by
    simp [threadHasPendingFault, hTcb, hFault]
  rw [replyTransferOnCore_of_fault replier callerTid mi regs msg grant c st hHas] at hStep
  unfold faultReplyOnCore at hStep
  rw [hTcb] at hStep
  simp only [hFault, hRep] at hStep
  exact (congrArg Prod.snd (Except.ok.inj hStep)).symm

/-- WS-RR RR4.14/RR4.15: the flow-checked twin of the reply seam, for the
`dispatchWithCapChecked` `.reply` arm.

Only the ordinary branch differs: it routes through
`endpointReplyCrossCoreDispatchChecked`.  The fault branch does **not** need a
second gate — the checked dispatch arm applies
`securityFlowsTo replier→caller` before reaching either branch, which is the
identical test `endpointReplyCrossCoreDispatchChecked` applies, so the two
coincide under it (`replyTransferOnCoreChecked_eq_unchecked_of_flow_allowed`). -/
def replyTransferOnCoreChecked (ctx : LabelingContext)
    (replier callerTid : SeLe4n.ThreadId) (mi : MessageInfo)
    (regs : Array SeLe4n.RegValue) (msg : IpcMessage) (grant : Bool) (executingCore : CoreId)
    (st : SystemState) (keepCurrent : Bool := false) :
    Except KernelError (Unit × SystemState) :=
  if threadHasPendingFault st callerTid then
    match faultReplyOnCore replier callerTid mi regs executingCore st keepCurrent with
    | (st', .ok _) => .ok ((), st')
    | (_, .error e) => .error e
  else
    match endpointReplyCrossCoreDispatchChecked ctx replier callerTid msg executingCore st keepCurrent with
    | (st', .ok _) =>
        match replyTransferCaps st replier callerTid grant st' with
        | .ok (summary, st'') =>
            .ok ((), Architecture.stageDeliveredMessage st'' callerTid summary.capInfo)
        | .error e => .error e
    | (_, .error e) => .error e

/-- A fault reply that succeeds found its faulted thread waiting for the
reply (`replyRecvCallerAwaitsReply`): it runs the reply leg. -/
theorem replyRecvCallerAwaitsReply_of_faultReplyOnCore_ok {replier faulted : SeLe4n.ThreadId}
    {mi : MessageInfo} {regs : Array SeLe4n.RegValue} {c : CoreId} {st st1 : SystemState}
    {x : FaultReplyOutcome × Option (CoreId × SgiKind)} {keep : Bool}
    (h : faultReplyOnCore replier faulted mi regs c st keep = (st1, .ok x)) :
    replyRecvCallerAwaitsReply st faulted = true := by
  unfold faultReplyOnCore at h
  split at h
  · cases h
  split at h
  · cases h
  cases hD : endpointReplyCrossCoreDispatch replier faulted IpcMessage.empty c st keep with
  | mk s1 r =>
    cases r with
    | error e => rw [hD] at h; simp at h
    | ok y => exact replyRecvCallerAwaitsReply_of_endpointReplyCrossCoreDispatch_ok hD

/-- A checked reply transfer that succeeds found its caller waiting for the
reply (`replyRecvCallerAwaitsReply`), on both of its branches. -/
theorem replyRecvCallerAwaitsReply_of_replyTransferOnCoreChecked_ok {ctx : LabelingContext}
    {replier callerTid : SeLe4n.ThreadId} {mi : MessageInfo} {regs : Array SeLe4n.RegValue}
    {msg : IpcMessage} {grant : Bool} {c : CoreId} {st : SystemState} {x : Unit × SystemState}
    {keep : Bool} (h : replyTransferOnCoreChecked ctx replier callerTid mi regs msg grant c st keep = .ok x) :
    replyRecvCallerAwaitsReply st callerTid = true := by
  unfold replyTransferOnCoreChecked at h
  split at h
  · cases hF : faultReplyOnCore replier callerTid mi regs c st keep with
    | mk s1 r =>
      cases r with
      | error e => rw [hF] at h; simp at h
      | ok y => exact replyRecvCallerAwaitsReply_of_faultReplyOnCore_ok hF
  · cases hD : endpointReplyCrossCoreDispatchChecked ctx replier callerTid msg c st keep with
    | mk s1 r =>
      cases r with
      | error e => rw [hD] at h; simp at h
      | ok y =>
        unfold endpointReplyCrossCoreDispatchChecked at hD
        split at hD
        · exact replyRecvCallerAwaitsReply_of_endpointReplyCrossCoreDispatch_ok hD
        · simp at hD

/-- **The checked reply transfer reads its words only through the fault
decode**: two readings of the reply that agree on its label and its first
eleven words (`Architecture.decodeFaultReply_congr`) make one transfer.  An
answer to an unfaulted caller reads `msg` alone. -/
theorem replyTransferOnCoreChecked_congr_words (ctx : LabelingContext)
    (replier callerTid : SeLe4n.ThreadId) (mi₁ mi₂ : MessageInfo)
    (regs₁ regs₂ : Array SeLe4n.RegValue) (msg : IpcMessage) (grant : Bool) (c : CoreId)
    (st : SystemState) (hl : mi₁.label = mi₂.label)
    (hw : ∀ i fb, i ≤ 10 →
      Architecture.replyWordOr mi₁ regs₁ i fb = Architecture.replyWordOr mi₂ regs₂ i fb)
    (keep : Bool := false) :
    replyTransferOnCoreChecked ctx replier callerTid mi₁ regs₁ msg grant c st keep =
      replyTransferOnCoreChecked ctx replier callerTid mi₂ regs₂ msg grant c st keep := by
  have h := fun f fc => Architecture.decodeFaultReply_congr f fc mi₁ mi₂ regs₁ regs₂ hl hw
  unfold replyTransferOnCoreChecked faultReplyOnCore
  simp only [h]

/-- WS-RR RR4.14: under the arm's own flow guard, checked and unchecked reply
transfer coincide — on **both** branches.  This is what keeps
`checkedDispatch_reply_eq_unchecked_when_allowed` a two-line proof after the
fault branch was added. -/
theorem replyTransferOnCoreChecked_eq_unchecked_of_flow_allowed (ctx : LabelingContext)
    (replier callerTid : SeLe4n.ThreadId) (mi : MessageInfo)
    (regs : Array SeLe4n.RegValue) (msg : IpcMessage) (grant : Bool) (c : CoreId) (st : SystemState)
    (hAllow : securityFlowsTo (ctx.threadLabelOf replier) (ctx.threadLabelOf callerTid) = true)
    (keep : Bool := false) :
    replyTransferOnCoreChecked ctx replier callerTid mi regs msg grant c st keep
      = replyTransferOnCore replier callerTid mi regs msg grant c st keep := by
  unfold replyTransferOnCoreChecked replyTransferOnCore
  rw [endpointReplyCrossCoreDispatchChecked_flow_allowed ctx replier callerTid msg c st hAllow keep]

-- ============================================================================
-- §5  RR4.20 — the flow gate on fault delivery (the live arm)
-- ============================================================================

/-- WS-RR RR4.20: **fault delivery under the information-flow policy.**

The gate is `endpointFlowGate` on (faulting thread's label → handler
endpoint's label) — the same global-lattice-plus-endpoint-override check the
live `.call` arm applies, so a deployment that has forbidden a flow to some
endpoint does not find the kernel making it anyway on the fault path.

The destination label is `ctx.endpointLabelOf`, **not** `ctx.objectLabelOf`,
because that is what every other endpoint-keyed gate in the kernel reads
(`endpointCallCrossCoreDispatchChecked`, `endpointSendDualCrossCoreChecked`,
the four `Enforcement/Wrappers.lean` wrappers).  `LabelingContext` carries both
and a deployment may set them differently, so reading the wrong one would give
the fault path its own — possibly more permissive — view of the same
endpoint.

**A denied flow suspends the thread; it does not error.**  This is the whole
design point of the arm: an error would hand the trap layer a state in which
the faulting thread is still runnable at the faulting instruction, which is
exactly the livelock RR4.19 exists to remove — reintroduced through the policy
layer.  Fail-closed here means *contained*, not *reported*: the thread stops,
and its `pendingFault` records why for anything permitted to look.

**The fault's Call lends as the `.call` arm's does**: a fault delivered to a
passive handler lends the faulting thread's context, as seL4-MCS's
`handleFault` does, with no label check of its own (WS-SX SX19, D28 retired):
the thread carries its context's label (`bindingLabelsEqual`). -/
def faultDeliverOnCoreChecked (ctx : LabelingContext) (st : SystemState)
    (tid : SeLe4n.ThreadId) (f : Fault) (fctx : FaultContext)
    (executingCore : CoreId) : SystemState × FaultDeliveryResult :=
  match resolveFaultHandler st tid with
  | .error _ =>
      (recordPendingFault (faultSuspendOnCore st tid executingCore) tid
         { fault := f, context := fctx },
       { disposition := .suspended })
  | .ok tgt =>
      if endpointFlowGate ctx tgt.endpoint (ctx.threadLabelOf tid)
          (ctx.endpointLabelOf tgt.endpoint) then
        faultDeliverOnCore st tid f fctx executingCore
      else
        (recordPendingFault (faultSuspendOnCore st tid executingCore) tid
           { fault := f, context := fctx },
         { disposition := .suspended })

/-- WS-RR RR4.20 (**fail-closed**): a fault whose delivery the policy forbids
suspends the faulting thread — the message is not delivered, and the thread is
not resumed either. -/
theorem faultDeliverOnCoreChecked_flow_denied (ctx : LabelingContext)
    (st : SystemState) (tid : SeLe4n.ThreadId) (f : Fault) (fctx : FaultContext)
    (c : CoreId) (tgt : FaultHandlerTarget)
    (hRes : resolveFaultHandler st tid = .ok tgt)
    (hDeny : endpointFlowGate ctx tgt.endpoint (ctx.threadLabelOf tid)
      (ctx.endpointLabelOf tgt.endpoint) = false) :
    faultDeliverOnCoreChecked ctx st tid f fctx c =
      (recordPendingFault (faultSuspendOnCore st tid c) tid { fault := f, context := fctx },
       { disposition := .suspended }) := by
  simp [faultDeliverOnCoreChecked, hRes, hDeny]

/-- WS-RR RR4.20: and the refused delivery leaves the thread not runnable —
the policy refusal inherits RR4.19's guarantee rather than punching a hole in
it. -/
theorem faultDeliverOnCoreChecked_denied_not_runnable (ctx : LabelingContext)
    (st : SystemState) (tid : SeLe4n.ThreadId) (f : Fault) (fctx : FaultContext)
    (c : CoreId) (tgt : FaultHandlerTarget)
    (hRes : resolveFaultHandler st tid = .ok tgt)
    (hDeny : endpointFlowGate ctx tgt.endpoint (ctx.threadLabelOf tid)
      (ctx.endpointLabelOf tgt.endpoint) = false) :
    tid ∉ (faultDeliverOnCoreChecked ctx st tid f fctx c).1.scheduler.runQueueOnCore c ∧
    (faultDeliverOnCoreChecked ctx st tid f fctx c).1.scheduler.currentOnCore c
      ≠ some tid := by
  rw [faultDeliverOnCoreChecked_flow_denied ctx st tid f fctx c tgt hRes hDeny]
  simp only [recordPendingFault_scheduler_eq]
  exact faultSuspendOnCore_not_runnable st tid c

/-- WS-RR RR4.20: when the policy permits the flow, the checked delivery is
exactly the unchecked one — the gate is a pure precondition, adding nothing to
the transition it guards. -/
theorem faultDeliverOnCoreChecked_flow_allowed (ctx : LabelingContext)
    (st : SystemState) (tid : SeLe4n.ThreadId) (f : Fault) (fctx : FaultContext)
    (c : CoreId) (tgt : FaultHandlerTarget)
    (hRes : resolveFaultHandler st tid = .ok tgt)
    (hAllow : endpointFlowGate ctx tgt.endpoint (ctx.threadLabelOf tid)
      (ctx.endpointLabelOf tgt.endpoint) = true) :
    faultDeliverOnCoreChecked ctx st tid f fctx c =
      faultDeliverOnCore st tid f fctx c := by
  simp [faultDeliverOnCoreChecked, hRes, hAllow]

/-- WS-RR RR4.20: a delivery the checked arm performed had its flow admitted
by the **global lattice**, not merely by an endpoint override — the gate's
shape guarantees it, so no misconfigured endpoint policy can widen the
lattice on the fault path. -/
theorem faultDeliverOnCoreChecked_delivered_flows (ctx : LabelingContext)
    (st : SystemState) (tid : SeLe4n.ThreadId) (f : Fault) (fctx : FaultContext)
    (c : CoreId) (tgt : FaultHandlerTarget) (epId : SeLe4n.ObjId)
    (hRes : resolveFaultHandler st tid = .ok tgt)
    (hDelivered : (faultDeliverOnCoreChecked ctx st tid f fctx c).2.disposition
      = .delivered epId) :
    securityFlowsTo (ctx.threadLabelOf tid) (ctx.endpointLabelOf tgt.endpoint) = true := by
  by_cases hGate : endpointFlowGate ctx tgt.endpoint (ctx.threadLabelOf tid)
      (ctx.endpointLabelOf tgt.endpoint) = true
  · exact endpointFlowGate_implies_securityFlowsTo ctx tgt.endpoint _ _ hGate
  · rw [faultDeliverOnCoreChecked_flow_denied ctx st tid f fctx c tgt hRes
      (by simpa using hGate)] at hDelivered
    exact absurd hDelivered (by simp)

-- ============================================================================
-- §6  WS-RR RR8.12 Cut C3a — the live `.reply` ARM's scheduler-domain footprint
-- ============================================================================
--
-- The arm `API.dispatchWithCapChecked` runs is `replyTransferOnCore`, not the dispatch
-- alone: seL4's `doReplyTransfer` branch (RR4.14/RR4.15).  On an unfaulted caller
-- it is the dispatch plus the delivered-message staging, which writes a register
-- context and no scheduler slot; on a faulted one it is the dispatch at the empty
-- message, then the decoded outcome — a restart, which writes registers, or an
-- abandon, which deschedules the faulted thread on its own home core.  A footprint
-- stated over the dispatch alone would omit that last write, and a footprint that
-- omits a written lock is false.  So the arm's footprint is declared here, where
-- both branches are visible, over the dispatch's derived footprint
-- (`schedLockSet_endpointReplyOnCore`, `EndpointReplyDispatch.lean` §6) at the
-- message each branch hands it.  Inert until the bracket cut wires
-- `schedLockSetForSyscall`.

/-- The cores `faultReplyApplyOnCore` may write: none on a restart, the core the
faulted thread is placed on on an abandon
(`faultAbandonOnCore … (faultAbandonCore st faulted)`), read off the state the
apply runs on — the dispatch's post-state, exactly as the apply reads it. -/
def faultReplyApplyCores (st : SystemState) (faulted : SeLe4n.ThreadId)
    (outcome : FaultReplyOutcome) : List CoreId :=
  match outcome with
  | .restart _ => []
  | .abandon => [faultAbandonCore st faulted]

/-- **WS-RR RR8.12 Cut C3a**: the cores the fault reply may write — the dispatch's
own set at the empty message, then the outcome's at the dispatch's post-state,
where the apply runs.  Mirrors `faultReplyOnCore` clause for clause, so every arm on
which the seam commits nothing returns `[]`. -/
def faultReplyWriteSet (replier faulted : SeLe4n.ThreadId) (mi : MessageInfo)
    (regs : Array SeLe4n.RegValue) (executingCore : CoreId) (st : SystemState) :
    List CoreId :=
  match st.getTcb? faulted with
  | none => []
  | some tcb =>
      match tcb.pendingFault with
      | none => []
      | some tf =>
          match endpointReplyCrossCoreDispatch replier faulted IpcMessage.empty
              executingCore st with
          | (_, .error _) => []
          | (st', .ok _) =>
              endpointReplyDispatchWriteSet replier faulted IpcMessage.empty executingCore st
                ++ faultReplyApplyCores st' faulted (decodeFaultReply tf.fault tf.context mi regs)

/-- **WS-RR RR8.12 Cut C3a**: the cores the live `.reply` arm may write — the seam's
own branch, clause for clause: the fault reply's set on a faulted caller, the
dispatch's at the delivered message otherwise. -/
def replyTransferWriteSet (replier callerTid : SeLe4n.ThreadId) (mi : MessageInfo)
    (regs : Array SeLe4n.RegValue) (msg : IpcMessage) (executingCore : CoreId)
    (st : SystemState) : List CoreId :=
  if threadHasPendingFault st callerTid then
    faultReplyWriteSet replier callerTid mi regs executingCore st
  else
    endpointReplyDispatchWriteSet replier callerTid msg executingCore st

/-- **WS-RR RR8.12 Cut C3a**: and the replenish-queue cores it may migrate between —
the dispatch's, at the message the branch hands it.  Neither the staging nor the
outcome touches a replenish queue
(`replyTransferOnCore_replenishQueueOnCore_of_dispatch`), so the arm's replenish
story is the dispatch's. -/
def replyTransferReplenishCores (replier callerTid : SeLe4n.ThreadId) (msg : IpcMessage)
    (executingCore : CoreId) (st : SystemState) : List CoreId :=
  if threadHasPendingFault st callerTid then
    endpointReplyDispatchReplenishCores replier callerTid IpcMessage.empty executingCore st
  else
    endpointReplyDispatchReplenishCores replier callerTid msg executingCore st

/-- **WS-RR RR8.12 Cut C3a**: the scheduler-domain footprint of the live `.reply`
arm — `schedFootprintOfCores` of the seam's write set and of its replenish cores.
On an unfaulted caller it is exactly the dispatch's footprint
(`schedLockSet_replyTransferOnCore_covers_dispatch_of_no_fault`, an equality of
segments); on a faulted one it is the dispatch's footprint at the empty message
plus, on an abandon, the faulted thread's home-core run-queue write lock.  Every
core is derived, nothing is a parameter, and the branch is the seam's own
predicate `threadHasPendingFault`. -/
def schedLockSet_replyTransferOnCore (replier callerTid : SeLe4n.ThreadId) (mi : MessageInfo)
    (regs : Array SeLe4n.RegValue) (msg : IpcMessage) (executingCore : CoreId)
    (st : SystemState) : List (LockKey × Concurrency.AccessMode) :=
  schedFootprintOfCores (replyTransferWriteSet replier callerTid mi regs msg executingCore st)
    (replyTransferReplenishCores replier callerTid msg executingCore st)

@[simp] theorem replyTransferWriteSet_of_no_fault (replier callerTid : SeLe4n.ThreadId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (msg : IpcMessage)
    (executingCore : CoreId) (st : SystemState)
    (h : threadHasPendingFault st callerTid = false) :
    replyTransferWriteSet replier callerTid mi regs msg executingCore st
      = endpointReplyDispatchWriteSet replier callerTid msg executingCore st := by
  simp [replyTransferWriteSet, h]

@[simp] theorem replyTransferWriteSet_of_fault (replier callerTid : SeLe4n.ThreadId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (msg : IpcMessage)
    (executingCore : CoreId) (st : SystemState)
    (h : threadHasPendingFault st callerTid = true) :
    replyTransferWriteSet replier callerTid mi regs msg executingCore st
      = faultReplyWriteSet replier callerTid mi regs executingCore st := by
  simp [replyTransferWriteSet, h]

@[simp] theorem replyTransferReplenishCores_of_no_fault (replier callerTid : SeLe4n.ThreadId)
    (msg : IpcMessage) (executingCore : CoreId) (st : SystemState)
    (h : threadHasPendingFault st callerTid = false) :
    replyTransferReplenishCores replier callerTid msg executingCore st
      = endpointReplyDispatchReplenishCores replier callerTid msg executingCore st := by
  simp [replyTransferReplenishCores, h]

@[simp] theorem replyTransferReplenishCores_of_fault (replier callerTid : SeLe4n.ThreadId)
    (msg : IpcMessage) (executingCore : CoreId) (st : SystemState)
    (h : threadHasPendingFault st callerTid = true) :
    replyTransferReplenishCores replier callerTid msg executingCore st
      = endpointReplyDispatchReplenishCores replier callerTid IpcMessage.empty executingCore st := by
  simp [replyTransferReplenishCores, h]

/-- The fault reply's write set once the seam has reached its dispatch: the
dispatch's set at the empty message, then the outcome's at the dispatch's
post-state. -/
theorem faultReplyWriteSet_eq_of_dispatch (replier faulted : SeLe4n.ThreadId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (executingCore : CoreId)
    (st st' : SystemState) (tcb : TCB) (tf : ThreadFault) (sgi : Option (CoreId × SgiKind))
    (hTcb : st.getTcb? faulted = some tcb) (hFault : tcb.pendingFault = some tf)
    (hDisp : endpointReplyCrossCoreDispatch replier faulted IpcMessage.empty executingCore st
      = (st', .ok sgi)) :
    faultReplyWriteSet replier faulted mi regs executingCore st
      = endpointReplyDispatchWriteSet replier faulted IpcMessage.empty executingCore st
        ++ faultReplyApplyCores st' faulted (decodeFaultReply tf.fault tf.context mi regs) := by
  unfold faultReplyWriteSet
  simp only [hTcb, hFault, hDisp]

/-- **WS-RR RR8.12 Cut C3a (coverage, the ordinary branch)**: on an unfaulted
caller the arm's footprint **is** the dispatch's, segment for segment. -/
theorem schedLockSet_replyTransferOnCore_covers_dispatch_of_no_fault
    (replier callerTid : SeLe4n.ThreadId) (mi : MessageInfo) (regs : Array SeLe4n.RegValue)
    (msg : IpcMessage) (executingCore : CoreId) (st : SystemState)
    (hNoFault : threadHasPendingFault st callerTid = false) :
    ∀ p ∈ schedLockSet_endpointReplyOnCore replier callerTid msg executingCore st,
      p ∈ schedLockSet_replyTransferOnCore replier callerTid mi regs msg executingCore st := by
  unfold schedLockSet_replyTransferOnCore schedLockSet_endpointReplyOnCore
  rw [replyTransferWriteSet_of_no_fault replier callerTid mi regs msg executingCore st hNoFault,
    replyTransferReplenishCores_of_no_fault replier callerTid msg executingCore st hNoFault]
  exact fun _ h => h

/-- **WS-RR RR8.12 Cut C3a (coverage, the fault branch)**: on a faulted caller the
arm's footprint covers the dispatch's at the empty message — the message the fault
branch hands it — member for member, and names besides whatever the outcome writes. -/
theorem schedLockSet_replyTransferOnCore_covers_dispatch_of_fault
    (replier callerTid : SeLe4n.ThreadId) (mi : MessageInfo) (regs : Array SeLe4n.RegValue)
    (msg : IpcMessage) (executingCore : CoreId) (st st' : SystemState) (tcb : TCB)
    (tf : ThreadFault) (sgi : Option (CoreId × SgiKind))
    (hTcb : st.getTcb? callerTid = some tcb) (hFault : tcb.pendingFault = some tf)
    (hDisp : endpointReplyCrossCoreDispatch replier callerTid IpcMessage.empty executingCore st
      = (st', .ok sgi)) :
    ∀ p ∈ schedLockSet_endpointReplyOnCore replier callerTid IpcMessage.empty executingCore st,
      p ∈ schedLockSet_replyTransferOnCore replier callerTid mi regs msg executingCore st := by
  have hHas : threadHasPendingFault st callerTid = true := by
    simp [threadHasPendingFault, hTcb, hFault]
  unfold schedLockSet_replyTransferOnCore schedLockSet_endpointReplyOnCore
  rw [replyTransferWriteSet_of_fault replier callerTid mi regs msg executingCore st hHas,
    replyTransferReplenishCores_of_fault replier callerTid msg executingCore st hHas,
    faultReplyWriteSet_eq_of_dispatch replier callerTid mi regs executingCore st st' tcb tf sgi
      hTcb hFault hDisp]
  exact schedFootprintOfCores_subset (fun _ h => List.mem_append.mpr (Or.inl h)) (fun _ h => h)

/-- **WS-RR RR8.12 Cut C3a (the abandon)**: on a faulted caller whose reply decodes
to an abandon, the footprint names the run-queue write lock of the core the faulted
thread is placed on at the dispatch's post-state (`faultAbandonCore`) — the core
`faultAbandonOnCore` deschedules it on.  This is the member a footprint over the dispatch alone would have missed. -/
theorem schedLockSet_replyTransferOnCore_contains_abandon_runQueue_write
    (replier callerTid : SeLe4n.ThreadId) (mi : MessageInfo) (regs : Array SeLe4n.RegValue)
    (msg : IpcMessage) (executingCore : CoreId) (st st' : SystemState) (tcb : TCB)
    (tf : ThreadFault) (sgi : Option (CoreId × SgiKind))
    (hTcb : st.getTcb? callerTid = some tcb) (hFault : tcb.pendingFault = some tf)
    (hDisp : endpointReplyCrossCoreDispatch replier callerTid IpcMessage.empty executingCore st
      = (st', .ok sgi))
    (hAbandon : decodeFaultReply tf.fault tf.context mi regs = .abandon) :
    (LockKey.runQueue (faultAbandonCore st' callerTid), Concurrency.AccessMode.write)
      ∈ schedLockSet_replyTransferOnCore replier callerTid mi regs msg executingCore st := by
  have hHas : threadHasPendingFault st callerTid = true := by
    simp [threadHasPendingFault, hTcb, hFault]
  refine (mem_schedFootprintOfCores_runQueue_iff _ _ _).mpr ?_
  rw [replyTransferWriteSet_of_fault replier callerTid mi regs msg executingCore st hHas,
    faultReplyWriteSet_eq_of_dispatch replier callerTid mi regs executingCore st st' tcb tf sgi
      hTcb hFault hDisp, hAbandon]
  simp [faultReplyApplyCores]

/-- **WS-RR RR8.12 Cut C3a (frame)**: the outcome writes no replenish queue — a
restart writes registers, an abandon deschedules. -/
theorem faultReplyApplyOnCore_replenishQueueOnCore (st : SystemState)
    (faulted : SeLe4n.ThreadId) (outcome : FaultReplyOutcome) (c : CoreId) :
    (faultReplyApplyOnCore st faulted outcome).scheduler.replenishQueueOnCore c
      = st.scheduler.replenishQueueOnCore c := by
  cases outcome with
  | restart frame => simp [faultReplyApplyOnCore]
  | abandon =>
    simp only [faultReplyApplyOnCore]
    rw [faultAbandonOnCore_scheduler_eq]
    exact removeRunnableOnCore_replenishQueueOnCore _ _ _ _

/-- **WS-RR RR8.12 Cut C3a (the arm's replenish story is the dispatch's)**: whatever
the dispatch's replenish-queue frame is on a given state, the arm's is the same —
the staging (`stageDeliveredMessage`) and the outcome
(`faultReplyApplyOnCore`) add no replenish write on either branch.  Compose with
`endpointReplyCrossCoreDispatch_replenishQueueOnCore_of_no_head` for the empty
segment's exactness on the arm, at whichever message the branch hands the dispatch. -/
theorem replyTransferOnCore_replenishQueueOnCore_of_dispatch (replier callerTid : SeLe4n.ThreadId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (msg : IpcMessage) (grant : Bool)
    (executingCore : CoreId) (st stOut : SystemState) (c : CoreId)
    (hDisp : ∀ (msg' : IpcMessage) (st' : SystemState) (sgi : Option (CoreId × SgiKind)),
      endpointReplyCrossCoreDispatch replier callerTid msg' executingCore st = (st', .ok sgi) →
      st'.scheduler.replenishQueueOnCore c = st.scheduler.replenishQueueOnCore c)
    (hStep : replyTransferOnCore replier callerTid mi regs msg grant executingCore st = .ok ((), stOut)) :
    stOut.scheduler.replenishQueueOnCore c = st.scheduler.replenishQueueOnCore c := by
  unfold replyTransferOnCore at hStep
  split at hStep
  · unfold faultReplyOnCore at hStep
    cases hTcb : st.getTcb? callerTid with
    | none => rw [hTcb] at hStep; simp at hStep
    | some tcb =>
      rw [hTcb] at hStep
      simp only [] at hStep
      cases hF : tcb.pendingFault with
      | none => rw [hF] at hStep; simp at hStep
      | some tf =>
        rw [hF] at hStep
        simp only [] at hStep
        cases hD : endpointReplyCrossCoreDispatch replier callerTid IpcMessage.empty
            executingCore st with
        | mk st' res =>
          rw [hD] at hStep
          cases res with
          | error e => simp at hStep
          | ok sgi =>
            simp only [] at hStep
            have hOut : stOut = faultReplyApplyOnCore st' callerTid
                (decodeFaultReply tf.fault tf.context mi regs) :=
              ((Prod.mk.inj (Except.ok.inj hStep)).2).symm
            rw [hOut, faultReplyApplyOnCore_replenishQueueOnCore]
            exact hDisp IpcMessage.empty st' sgi hD
  · cases hD : endpointReplyCrossCoreDispatch replier callerTid msg executingCore st with
    | mk st' res =>
      rw [hD] at hStep
      cases res with
      | error e => simp at hStep
      | ok sgi =>
        simp only [] at hStep
        cases hX : replyTransferCaps st replier callerTid grant st' with
        | error e => rw [hX] at hStep; simp at hStep
        | ok p =>
          obtain ⟨summary, st''⟩ := p
          rw [hX] at hStep
          have hOut : stOut = Architecture.stageDeliveredMessage st'' callerTid summary.capInfo :=
            ((Prod.mk.inj (Except.ok.inj hStep)).2).symm
          rw [hOut, Architecture.stageDeliveredMessage_scheduler_eq,
            receiveTransferCaps_scheduler_eq hX]
          exact hDisp msg st' sgi hD

/-- **WS-RR RR8.12 Cut C6c: the fault reply's exactness frame.**

The fault branch composes the ordinary reply dispatch at `IpcMessage.empty` and
then `faultReplyApplyOnCore`, which frames every replenish queue on both its
outcomes — a restart writes a register context and an abandon deschedules — so
the whole claim is the dispatch's own `_ne` frame at the empty message. -/
theorem faultReplyOnCore_replenishQueueOnCore_ne (replier faulted : SeLe4n.ThreadId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (executingCore : CoreId)
    (st : SystemState) (c : CoreId) (hObjInv : st.objects.invExt)
    (hne : c ∉ endpointReplyDispatchReplenishCores replier faulted IpcMessage.empty
      executingCore st) (keep : Bool := false) :
    (faultReplyOnCore replier faulted mi regs executingCore
        st keep).1.scheduler.replenishQueueOnCore c
      = st.scheduler.replenishQueueOnCore c := by
  unfold faultReplyOnCore
  split
  · rfl
  · rename_i tcb hTcb
    split
    · rfl
    · rename_i tf hTf
      simp only
      cases hDisp : endpointReplyCrossCoreDispatch replier faulted IpcMessage.empty executingCore
          st keep with
      | mk stDisp res =>
        cases res with
        | error e => simp only []
        | ok sgi? =>
          simp only [faultReplyApplyOnCore_replenishQueueOnCore]
          have h0 := endpointReplyCrossCoreDispatch_replenishQueueOnCore_ne replier faulted
            IpcMessage.empty executingCore st c hObjInv hne keep
          rw [hDisp] at h0
          exact h0

/-- **WS-RR RR8.12 Cut C6c: the `.reply` ARM's exactness frame.**

Keyed on the footprint's own replenish segment; `…_of_dispatch` above is the
hypothesis-parameterised form, which cannot serve here because the segment is
message-dependent and that form asks for the dispatch's frame at *every* message.

Both branches reduce to the same dispatch at the message the segment names — the
fault branch through `faultReplyOnCore` at `IpcMessage.empty`, the ordinary
branch at `msg`, with the delivered-message staging writing registers only. -/
theorem replyTransferOnCore_replenishQueueOnCore_ne (replier callerTid : SeLe4n.ThreadId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (msg : IpcMessage) (grant : Bool)
    (executingCore : CoreId) (st stOut : SystemState) (c : CoreId)
    (hObjInv : st.objects.invExt)
    (hne : c ∉ replyTransferReplenishCores replier callerTid msg executingCore st)
    {keep : Bool}
    (hStep : replyTransferOnCore replier callerTid mi regs msg grant executingCore st keep
      = .ok ((), stOut)) :
    stOut.scheduler.replenishQueueOnCore c = st.scheduler.replenishQueueOnCore c := by
  unfold replyTransferOnCore replyTransferReplenishCores at *
  by_cases hF : threadHasPendingFault st callerTid
  · rw [if_pos hF] at hne hStep
    cases hFR : faultReplyOnCore replier callerTid mi regs executingCore st keep with
    | mk stF resF =>
      rw [hFR] at hStep
      cases resF with
      | error e => exact absurd hStep (by simp)
      | ok _ =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
        have h0 := faultReplyOnCore_replenishQueueOnCore_ne replier callerTid mi regs
          executingCore st c hObjInv hne keep
        rw [hFR] at h0
        rw [← hStep.2]
        exact h0
  · rw [if_neg hF] at hne hStep
    cases hDisp : endpointReplyCrossCoreDispatch replier callerTid msg executingCore st keep with
    | mk stDisp res =>
      rw [hDisp] at hStep
      cases res with
      | error e => exact absurd hStep (by simp)
      | ok sgi? =>
        simp only [] at hStep
        cases hX : replyTransferCaps st replier callerTid grant stDisp with
        | error e => rw [hX] at hStep; simp at hStep
        | ok p =>
          obtain ⟨summary, st''⟩ := p
          rw [hX] at hStep
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          rw [← hStep.2, Architecture.stageDeliveredMessage_scheduler_eq,
            receiveTransferCaps_scheduler_eq hX]
          have h0 := endpointReplyCrossCoreDispatch_replenishQueueOnCore_ne replier callerTid msg
            executingCore st c hObjInv hne keep
          rw [hDisp] at h0
          exact h0

end SeLe4n.Kernel
