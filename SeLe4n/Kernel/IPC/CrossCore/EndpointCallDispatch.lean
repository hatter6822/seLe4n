-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

-- WS-SM SM6.A: PRODUCTION (LANDED). The pure `.call` dispatch ops below the API
-- layer; the live `API.dispatchWithCapChecked` `.call` arm routes through
-- `endpointCallCrossCoreDispatch{,Checked}` here, passing the core the syscall
-- trapped on, threaded from the entry point. (Former "STATUS: staged"
-- marker replaced with this landing note per the implement-the-improvement rule;
-- see WS-SM SM6.)

import SeLe4n.Kernel.IPC.CrossCore.EndpointCall
import SeLe4n.Kernel.IPC.DualQueue.WithCaps
import SeLe4n.Kernel.IPC.Operations.Donation
import SeLe4n.Kernel.InformationFlow.Policy
import SeLe4n.Kernel.IPC.Invariant.DonationPreservation
import SeLe4n.Kernel.Scheduler.PriorityInheritance.Propagate
import SeLe4n.Kernel.InformationFlow.Enforcement.Wrappers

/-!
# WS-SM SM6.A — Cross-core `.call` dispatch (pure; below the API layer)

The pure cross-core `.call` dispatch operations — `endpointCallWithCapsOnCore`,
`endpointCallCrossCoreDispatch`, and the information-flow-checked
`endpointCallCrossCoreDispatchChecked`. These live *below* `SeLe4n.Kernel.API`
(no `Platform.FFI` dependency) so the live `.call` dispatch arm can route through
them. The BaseIO live driver (`endpointCallCrossCoreEntry`, which reads the
hardware core and fires the SGI) layers on top of these in
`EndpointCallEntry.lean`, which imports `Platform.FFI`.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId SgiKind
  LockKey)

-- ============================================================================
-- §1 Cross-core `endpointCallWithCaps`
-- ============================================================================

/-- WS-SM SM6.A.8 (operation): endpoint call with capability transfer, across
cores. The cross-core `endpointCallOnCore` rendezvous (which surfaces the
receiver-wake SGI), then — on an immediate rendezvous whose caller asks to
transfer capabilities under the grant right (`sendCapRequest`) —
`receiveTransferCaps` resolves them in the caller's CSpace and installs them in
the receiver's (WS-ZA ZA4.7: nothing is looked up on the arm that blocks).
Returns the post-state, the capability-transfer summary, and the optional
cross-core SGI. -/
def endpointCallWithCapsOnCore
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState) :
    SystemState × Except KernelError (CapTransferSummary × Option (CoreId × SgiKind)) :=
  let req := sendCapRequest st endpointId caller payload
  let receiver? := (st.getEndpoint? endpointId).bind (·.receiveQ.head)
  -- The receiver's side of the transfer (its IPC buffer and the receive slot
  -- the buffer names), read from the pre-state as the specification reads it.
  let target? := receiver?.bind (receiverCapTarget? st)
  match endpointCallOnCore endpointId caller payload executingCore st with
  | (st', .error e) => (st', .error e)
  | (st', .ok sgi) =>
      if req.isNone then (st', .ok ({ results := #[] }, sgi))
      else
        match receiver? with
        | some _ =>
          match receiveTransferCaps req endpointId target? st' with
          | .error e => (st', .error e)
          | .ok (summary, st'') => (st'', .ok (summary, sgi))
        | none => (st', .ok ({ results := #[] }, sgi))

-- ============================================================================
-- §2 Full cross-core `.call` dispatch (WithCaps + donation + PIP)
-- ============================================================================

/-- WS-SM SM6.A.5 (operation): the full cross-core `Call` syscall semantics.
The cross-core WithCaps call, then — if a receiver rendezvoused — the
SchedContext **donation** to a passive server and priority-inheritance
propagation. The cross-core `.reschedule` SGI is surfaced for the runtime to
fire after the commit. Mirrors the live single-core `.call` dispatch arm
(`API.dispatchWithCapChecked`).

**WS-RR RR2.7**: the donation is `applyCallDonationOnCore`, not the boot-pinned
`applyCallDonation`. The rebinding of the caller's SchedContext to the receiver
is an object-store-only update and is cross-core-safe on its own, but the
SchedContext's pending CBS replenishments are **not** in the object store — they
live on a per-core replenish queue, the donor's, and the SM5.H affinity
invariant `replenishQueueAffinityConsistentOnCore` says they must live on the
*bound thread's* home core. The per-core form carries them across with
`migrateSchedContextReplenishment`, exactly as the cancellation arm
`cancelDonatedDonationOnCore` has since SM6.E, and
`applyCallDonationOnCore_preserves_replenishQueueAffinityConsistent_smp` proves
the invariant holds on every core afterwards. -/
def endpointCallCrossCoreDispatch
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState) :
    SystemState × Except KernelError (CapTransferSummary × Option (CoreId × SgiKind)) :=
  let maybeReceiver := match st.getEndpoint? endpointId with
    | some ep => ep.receiveQ.head
    | none => none
  match endpointCallWithCapsOnCore endpointId caller payload executingCore st with
  | (st', .error e) => (st', .error e)
  | (st', .ok (summary, sgi)) =>
      match maybeReceiver with
      | some receiverTid =>
        -- seL4's `sendIPC` donates only to a call that links a reply
        -- (`reply_push`); a call that links none (`callRendezvousLinks`, read
        -- from the pre-state exactly as `endpointCallOnCore` reads it) leaves
        -- the caller `Inactive` holding its SchedContext, with no boost to walk.
        if callRendezvousLinks st receiverTid payload then
          match SeLe4n.ThreadId.toValid? caller, SeLe4n.ThreadId.toValid? receiverTid with
          | some callerV, some receiverV =>
            -- WS-RR RR2.7: the live `.call` arm routes through the **migrating**
            -- donation. A SchedContext donated to a server homed on another core
            -- must drag its pending CBS replenishments with it, or the SM5.H
            -- affinity invariant `replenishQueueAffinityConsistentOnCore` breaks on
            -- a reachable path and the donee's budget is refilled by a core that no
            -- longer runs it. Both endpoints are resolved from the **pre**-state
            -- `st`, which is what the `withLockSet` bracket sees when it acquires
            -- the two `LockKey.replenishQueue` write locks
            -- (`endpointCallCrossCoreDispatchLockSet`); the intervening
            -- rendezvous writes `ipcState` / queue links / scheduler slots and the
            -- receiver's CSpace, never a `cpuAffinity`, so the pre-state reading is
            -- the reading at the donation site. Donor and donee on one core makes
            -- the migration a definitional no-op, which is every single-core
            -- configuration.
            -- The lend is seL4-MCS's, unchecked (WS-SX SX19, D28): every
            -- caller holding a context carries its label (`bindingLabelsEqual`),
            -- so no label check can refuse it.
            match applyCallDonationOnCore st' callerV receiverV
                (determineTargetCore st caller) (determineTargetCore st receiverTid) with
            | .error e => (st', .error e)
            | .ok st'' =>
                -- WS-SM SM6.A: propagate the donated-priority boost with the
                -- *cross-core* chain walk (`propagatePipChainCrossCore`, SM5.F.4 — in
                -- the FFI-free `Propagate`, so no import cycle below the API layer);
                -- its `.1` is the post-walk state. Each boosted server's run-queue
                -- bucket migrates on its *home* core (via `pipBoostWithWake`'s
                -- `updatePipBoostOnCore`), so a passive server pinned to a remote core
                -- becomes schedulable at the donated priority there — and the run-queue
                -- change surfaces in the `(pre, post)` diff the syscall seam fires the
                -- cross-core SGI from. On the boot core with an unbound receiver this
                -- is state-identical to the single-core `propagatePriorityInheritance`
                -- (`pipBoostWithWake … bootCoreId` of an unbound thread = `updatePipBoost`).
                ((PriorityInheritance.propagatePipChainCrossCore st'' receiverTid executingCore).1,
                 .ok (summary, sgi))
          | _, _ => (st', .error (.invalidArgument 0))
        else (st', .ok (summary, sgi))
      | none => (st', .ok (summary, sgi))

/-- WS-SM SM6.A (live `.call` enforcement): the **information-flow-checked**
cross-core call dispatch — the cross-core analogue of `endpointCallChecked`
composed with `endpointCallCrossCoreDispatch`. Mirrors the single-core checked
`.call` arm exactly: it first applies the SM-IF security guard
(`securityFlowsTo callerLabel endpointLabel`, rejecting with `.flowDenied` on a
disallowed flow), then runs the full cross-core dispatch (WithCaps +
`applyCallDonation` + PIP propagation), surfacing the cross-core `.reschedule`
SGI. This is the operation the live `dispatchWithCapChecked` `.call` arm routes
through, replacing the boot-pinned `endpointCallChecked` so the receiver is woken
on its *home* core.

The donation is seL4-MCS's, with no label check of its own (WS-SX SX19): a
caller holding a context carries the context's label (`bindingLabelsEqual`),
so the lend reads nothing the endpoint gate has not already admitted. -/
def endpointCallCrossCoreDispatchChecked
    (ctx : LabelingContext) (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState) :
    SystemState × Except KernelError (CapTransferSummary × Option (CoreId × SgiKind)) :=
  -- WS-SM SM8.C: global lattice check AND this endpoint's configured override.
  if endpointFlowGate ctx endpointId (ctx.threadLabelOf caller)
      (ctx.endpointLabelOf endpointId) then
    endpointCallCrossCoreDispatch endpointId caller payload executingCore st
  else
    (st, .error .flowDenied)

/-- WS-SM SM6.A: a disallowed flow is rejected before any state change — the
checked cross-core dispatch is fail-closed (state unchanged, `.flowDenied`). -/
theorem endpointCallCrossCoreDispatchChecked_flow_denied
    (ctx : LabelingContext) (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState)
    (hDeny : securityFlowsTo (ctx.threadLabelOf caller) (ctx.endpointLabelOf endpointId) = false) :
    endpointCallCrossCoreDispatchChecked ctx endpointId caller payload
        executingCore st = (st, .error .flowDenied) := by
  -- WS-SM SM8.C: a denied global flow denies the gate whatever the override says,
  -- so the hypothesis is the one this theorem always had.
  simp [endpointCallCrossCoreDispatchChecked,
    endpointFlowGate_false_of_securityFlowsTo_false ctx endpointId _ _ hDeny]

/-- WS-SM SM6.A: when the flow is permitted, the checked dispatch is exactly the
unchecked cross-core dispatch — the guard is a pure precondition. -/
theorem endpointCallCrossCoreDispatchChecked_flow_allowed
    (ctx : LabelingContext) (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState)
    (hAllow : twoWayLabelGate (ctx.threadLabelOf caller) (ctx.endpointLabelOf endpointId) = true)
    -- WS-SM SM8.C: the endpoint's override must admit the flow too.
    (hOverride : endpointOverrideAllows ctx endpointId (ctx.threadLabelOf caller)
      (ctx.endpointLabelOf endpointId) = true) :
    endpointCallCrossCoreDispatchChecked ctx endpointId caller payload
        executingCore st
      = endpointCallCrossCoreDispatch endpointId caller payload
          executingCore st := by
  simp [endpointCallCrossCoreDispatchChecked,
    endpointFlowGate_of ctx endpointId _ _ hAllow hOverride]

-- ============================================================================
-- §3 Characterisation theorems
-- ============================================================================

/-- WS-SM SM6.A.8: with no capabilities to transfer, the WithCaps cross-core
call is exactly the bare cross-core call (empty transfer summary), so its
surfaced SGI is the bare call's — the SM6.A.3 SGI characterisation carries to
the WithCaps path. -/
theorem endpointCallWithCapsOnCore_no_caps
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState)
    (hCaps : sendCapRequest st endpointId caller payload = none) :
    endpointCallWithCapsOnCore endpointId caller payload executingCore st
      = ((endpointCallOnCore endpointId caller payload executingCore st).1,
         (endpointCallOnCore endpointId caller payload executingCore st).2.map
           (fun sgi => ({ results := #[] }, sgi))) := by
  unfold endpointCallWithCapsOnCore
  cases h : endpointCallOnCore endpointId caller payload executingCore st with
  | mk st' res => cases res with
    | error e => simp [Except.map]
    | ok sgi => simp [hCaps, Except.map]

/-- WS-SM SM6.A.5: on the no-receiver path (the caller blocks as `blockedOnCall`)
the cross-core dispatch performs no donation — it is exactly the WithCaps call.
Donation only fires on an immediate rendezvous with a passive server. -/
theorem endpointCallCrossCoreDispatch_no_receiver
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState)
    (hNoRecv : (match st.getEndpoint? endpointId with
      | some ep => ep.receiveQ.head | none => none) = none) :
    endpointCallCrossCoreDispatch endpointId caller payload
        executingCore st
      = endpointCallWithCapsOnCore endpointId caller payload
          executingCore st := by
  unfold endpointCallCrossCoreDispatch
  rw [hNoRecv]
  cases h : endpointCallWithCapsOnCore endpointId caller payload
      executingCore st with
  | mk st' res => cases res with
    | error e => rfl
    | ok pair => rfl

-- ============================================================================
-- §3 WS-RR RR8.12 Cut C3a — the live `.call` arm's per-core write set and its
--    scheduler-domain footprint
-- ============================================================================
--
-- `lockSet_endpointCall` is an object-domain `LockSet` and cannot name a per-core
-- run-queue or replenish-queue slot at all, so
-- `UncoveredLockDomain.syscallSeamSchedulerDomain` recorded the live `.call` arm's
-- scheduler writes as outside the footprint the RR7.12 seam acquired (that entry is
-- retired at Cut C6h, `v0.35.181`).  This
-- section declares them, in the same cross-domain `LockKey` order every
-- sibling footprint uses (`object < runQueue < replenishQueue`, each same-kind
-- segment `CoreId`-ascending, so the list *is* the SM3.D acquisition sequence).
-- Inert until the bracket cut wires `schedLockSetForSyscall`.
--
-- The arm's SM8.B write set is declared here too, relocated from the staged
-- `InformationFlow/NonInterferenceCrossCore.lean` for the reason Cuts 5, 7, 8a-ii
-- and C2 each applied: a write set declared in a staged module is one the
-- production footprint cannot read.  The confinement theorem
-- (`endpointCallCrossCoreDispatch_confinedToCores`) is in the production
-- `SlotConfinement/IpcArms.lean` since WS-LS LS2.3.

/-- SM8.B.2: the WithCaps call leaves the bare call's run queues in place — every
arm either *is* the bare call's post-state or is that state after an
`ipcUnwrapCaps`, which preserves the scheduler.

Relocated to production at **WS-RR RR8.12 Cut C3a**: the `.call` footprint's
exactness licence composes it, and a staged frame is one a production footprint
cannot read. -/
theorem endpointCallWithCapsOnCore_scheduler_eq (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState) :
    (endpointCallWithCapsOnCore endpointId caller payload
        executingCore st).1.scheduler
      = (endpointCallOnCore endpointId caller payload executingCore st).1.scheduler := by
  unfold endpointCallWithCapsOnCore
  cases hCall : endpointCallOnCore endpointId caller payload executingCore st with
  | mk stCall res =>
    cases res with
    | error e => rfl
    | ok sgi =>
      simp only []
      repeat' split
      all_goals first
        | rfl
        | (rename_i h; exact receiveTransferCaps_scheduler_eq h)

/-- **WS-RR RR8.12 Cut C3a (frame)**: so the WithCaps call writes no replenish
queue either — the bare call's frame `endpointCallOnCore_replenishQueueOnCore`
through the scheduler equality above. -/
theorem endpointCallWithCapsOnCore_replenishQueueOnCore (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState)
    (c : CoreId) :
    (endpointCallWithCapsOnCore endpointId caller payload
        executingCore st).1.scheduler.replenishQueueOnCore c
      = st.scheduler.replenishQueueOnCore c := by
  rw [endpointCallWithCapsOnCore_scheduler_eq]
  exact endpointCallOnCore_replenishQueueOnCore endpointId caller _ executingCore st c

/-- SM8.B.2: **the chain leg the live `.call` actually walks**, recovered from
the pre-state by mirroring `endpointCallCrossCoreDispatch`'s own control flow —
same receiver resolution, same WithCaps call, same `applyCallDonation` — so the
walk is keyed on the *resolved receiver* at the *post-donation* state, which is
where the dispatch keys it. Every arm on which the dispatch does not walk a
chain returns `[]`.

Relocated to production at **WS-RR RR8.12 Cut C3a**, beside the dispatch it mirrors,
so the scheduler-domain footprint `schedLockSet_endpointCallOnCore` can read it; its
confinement theorem is in the production `SlotConfinement/IpcArms.lean` since
WS-LS LS2.3. -/
def endpointCallDispatchChainWriteSet
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId)
    (st : SystemState) : List CoreId :=
  let maybeReceiver := match st.getEndpoint? endpointId with
    | some ep => ep.receiveQ.head
    | none => none
  match endpointCallWithCapsOnCore endpointId caller payload executingCore st with
  | (_, .error _) => []
  | (st', .ok _) =>
      match maybeReceiver with
      | some receiverTid =>
        -- No reply linked, no donation (`endpointCallCrossCoreDispatch`).
        if callRendezvousLinks st receiverTid payload then
          match SeLe4n.ThreadId.toValid? caller, SeLe4n.ThreadId.toValid? receiverTid with
          | some callerV, some receiverV =>
            -- WS-RR RR2.7: mirrors the dispatch's own migrating donation, so the
            -- chain state named here is the state the dispatch really walks from.
            match applyCallDonationOnCore st' callerV receiverV
                (determineTargetCore st caller) (determineTargetCore st receiverTid) with
            | .error _ => []
            | .ok st'' =>
                pipChainWriteSet st'' receiverTid executingCore st''.objects.size
          | _, _ => []
        else []
      | none => []

/-- SM8.B.2: **the cores the live cross-core `.call` may write** — the endpoint
call's own two-core set, plus the chain the dispatch really walks. A function of
the dispatch's own arguments, so it can be evaluated at a call site rather than
supplied by hand.

Relocated to production at **WS-RR RR8.12 Cut C3a**, beside the dispatch it mirrors,
so the scheduler-domain footprint `schedLockSet_endpointCallOnCore` can read it; its
confinement theorem is in the production `SlotConfinement/IpcArms.lean` since
WS-LS LS2.3. -/
def endpointCallDispatchWriteSet
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId)
    (st : SystemState) : List CoreId :=
  endpointCallWriteSet st endpointId executingCore
    ++ endpointCallDispatchChainWriteSet endpointId caller payload
        executingCore st

/-- **WS-RR RR8.16 (`v0.35.189`)**: and installing the call's capabilities writes
no binding either (`ipcUnwrapCaps_sameSchedContextBindings`), so the whole leg the
live `.call` arm runs is a binding frame — the sending-side counterpart of
`endpointReceiveDualWithCapsOnCore_sameSchedContextBindings_of_rendezvous`.

This is the licence `endpointCallDonatedSc?_some_of_post` composes with the
resolver's own bridge: the footprint resolves before the transition runs and
`applyCallDonationOnCore` branches at the post-leg state, and a binding frame is
what makes those one answer. -/
theorem endpointCallWithCapsOnCore_sameSchedContextBindings
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState) (hObjInv : st.objects.invExt) :
    sameSchedContextBindings st
      (endpointCallWithCapsOnCore endpointId caller payload
        executingCore st).1 := by
  have hLeg := endpointCallOnCore_sameSchedContextBindings endpointId caller
    payload executingCore st hObjInv
  have hLegInv :
      ((endpointCallOnCore endpointId caller
        payload executingCore st).1).objects.invExt :=
    endpointCallOnCore_preserves_objects_invExt endpointId caller
      payload executingCore st hObjInv
  unfold endpointCallWithCapsOnCore
  cases hCall : endpointCallOnCore endpointId caller
      payload executingCore st with
  | mk stCall res =>
      rw [hCall] at hLeg hLegInv
      have hLeg' : sameSchedContextBindings st stCall := by simpa using hLeg
      cases res with
      | error e => simpa using hLeg
      | ok sgi =>
          simp only []
          repeat' split
          all_goals first
            | simpa using hLeg
            | (rename_i hUnwrap
               exact hLeg'.trans (receiveTransferCaps_sameSchedContextBindings hLegInv hUnwrap))

/-- **WS-RR RR8.16 (`v0.35.189`): the narrowed `.call` member omits no lock the
transition takes.**

The soundness half of the narrowing, and the reason it needed a frame rather than
an argument.  `applyCallDonationOnCore` migrates exactly when
`callDonationSchedContext?` answers `some` at the state the leg leaves, while
`lockSet_endpointCallOnCore` resolves on the state the bracket acquires at — so
"the transition donates ⟹ the footprint declares" is *post* `some` ⟹ *pre* `some`,
which is the direction `callDonationSchedContext?_some_of_sameSchedContextBindings`
gives and the only one a backward frame can. -/
theorem endpointCallDonatedSc?_some_of_post
    (endpointId : SeLe4n.ObjId) (caller receiver : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState) (scId : SeLe4n.SchedContextId)
    (hObjInv : st.objects.invExt)
    (hRecv : endpointCallReceiver? st endpointId = some receiver)
    (hPost : callDonationSchedContext?
      (endpointCallWithCapsOnCore endpointId caller payload
        executingCore st).1 caller receiver = some scId) :
    endpointCallDonatedSc? st endpointId caller = some scId := by
  rw [endpointCallDonatedSc?_of_receiver st endpointId caller receiver hRecv]
  exact callDonationSchedContext?_some_of_sameSchedContextBindings
    (endpointCallWithCapsOnCore_sameSchedContextBindings endpointId caller payload
      executingCore st hObjInv)
    caller receiver scId hPost

/-- **WS-RR RR8.12 Cut C3a**: the replenish-queue cores the live `.call` dispatch's
donation migrates between — the caller's home and the receiver's — recovered from
the pre-state by mirroring `endpointCallCrossCoreDispatch`'s own control flow, as
`endpointCallDispatchChainWriteSet` mirrors it for the chain: the same WithCaps
leg, the same receiver, the same two `toValid?`s, and the donation's own guard
`callDonationSchedContext?` asked of the two threads the dispatch asks it of, **at
the WithCaps post-state**, which is where `applyCallDonationOnCore` reads it.  The
two homes are read off the pre-state because that is where the dispatch reads
them — `applyCallDonationOnCore st' callerV receiverV (determineTargetCore st
caller) (determineTargetCore st receiverTid)` — so the footprint's pair and the
migration's endpoints are the same two expressions, and no home-core frame stands
between them.

Every arm on which the dispatch migrates nothing returns `[]`: a failed leg, no
receiver, a caller or receiver that does not validate, and a guard that declines
(a bound receiver, or a caller with no context to hand on).  That last one is
exact rather than merely narrow
(`endpointCallCrossCoreDispatch_replenishQueueOnCore_of_no_donation`), and it
matters: lock contention is an observable channel (SM8.D's CC-5), so a segment
naming two cores for a migration that does not happen is a footprint wider than
its operation — the over-declaration Cut C1 removed from the `.receive` segment. -/
def endpointCallDispatchReplenishCores
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId)
    (st : SystemState) : List CoreId :=
  let maybeReceiver := match st.getEndpoint? endpointId with
    | some ep => ep.receiveQ.head
    | none => none
  match endpointCallWithCapsOnCore endpointId caller payload executingCore st with
  | (_, .error _) => []
  | (st', .ok _) =>
      match maybeReceiver with
      | some receiverTid =>
        -- No reply linked, no donation (`endpointCallCrossCoreDispatch`).
        if callRendezvousLinks st receiverTid payload then
          match SeLe4n.ThreadId.toValid? caller, SeLe4n.ThreadId.toValid? receiverTid with
          | some callerV, some receiverV =>
            match callDonationSchedContext? st' callerV.val receiverV.val with
            | some _ => [determineTargetCore st caller, determineTargetCore st receiverTid]
            | none => []
          | _, _ => []
        else []
      | none => []

/-- **WS-RR RR8.12 Cut C3a**: the scheduler-domain footprint of the live `.call`
arm — the object-store table write lock, the run-queue write locks of every core
the dispatch writes (the caller's own, the receiver's home on a rendezvous, and
the home of each priority-inheritance chain member the walk re-buckets), and the
replenish-queue write locks of the two cores the donation migrates between.

**Every core is derived; nothing is a parameter.**  The run segment is
`endpointCallDispatchWriteSet`, the arm's own SM8.B write set, which
`endpointCallCrossCoreDispatch_confinedToCores` is stated at — so the footprint and
the confinement claim cannot name different cores (Cut 7's rule).  The replenish
segment is `endpointCallDispatchReplenishCores`, the donation's own pair by
construction.  Both mirror the dispatch's own control flow, so the footprint's
resolution and the transition's are one computation, and a bracket resolving this
footprint has everything it needs before the transition runs.

**The chain walk is in the run segment, not left to the dynamic extension.**
`endpointCallDispatchWriteSet` appends `pipChainWriteSet` at the post-donation
state the walk really starts from, so every run queue the reversion re-buckets is a
static member here — bounded by the object count rather than by a constant, which
a `LockSet` permits, carrying no cardinality bound.  What
`pipChainStart_endpointCall`'s dynamic walker still adds is the object domain's
per-member TCB write lock, which no scheduler footprint can name.  The RR2.4
parametric `endpointCallCrossCoreDispatchLockSet` is the shape this refines:
on the rendezvous arm whose donation resolves, this footprint covers it at the
resolved cores (`…_covers_parametric`), and names besides the chain members the
parametric form left to the walker. -/
def schedLockSet_endpointCallOnCore
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId)
    (st : SystemState) : List (LockKey × Concurrency.AccessMode) :=
  schedFootprintOfCores
    (endpointCallDispatchWriteSet endpointId caller payload
      executingCore st)
    (endpointCallDispatchReplenishCores endpointId caller payload
      executingCore st)

-- No `_write_only` / `_pairwise_le` restatement here, and that is deliberate: both
-- are `schedFootprintOfCores_write_only` / `_pairwise_le` applied to this
-- footprint's own arguments, so a consumer reaches for the shared lemma directly.

/-- **WS-RR RR8.12 Cut C6c: the `.call` arm's exactness frame.**

Keyed on the footprint's own replenish segment, which is what the coverage proof
consumes — the two `_of_*` frames above are the branch-shaped forms it is built
from.  The dispatch's branch structure and `endpointCallDispatchReplenishCores`'
are the *same* structure, deliberately (Cut C3a), so the proof is one case split
that visits both at once: every arm short of a resolving donation leaves the
segment empty and the step's own frame applies, and the resolving arm is the
migration's `_other` frame at exactly the pair the segment names. -/
theorem endpointCallCrossCoreDispatch_replenishQueueOnCore_ne (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState) (c : CoreId)
    (hne : c ∉ endpointCallDispatchReplenishCores endpointId caller payload
      executingCore st) :
    (endpointCallCrossCoreDispatch endpointId caller payload
        executingCore st).1.scheduler.replenishQueueOnCore c
      = st.scheduler.replenishQueueOnCore c := by
  unfold endpointCallCrossCoreDispatch endpointCallDispatchReplenishCores at *
  cases hW : endpointCallWithCapsOnCore endpointId caller payload
      executingCore st with
  | mk stW res =>
    rw [hW] at hne
    have hFrame : stW.scheduler.replenishQueueOnCore c = st.scheduler.replenishQueueOnCore c := by
      have h0 := endpointCallWithCapsOnCore_replenishQueueOnCore endpointId caller payload
        executingCore st c
      rw [hW] at h0
      exact h0
    simp only at hne ⊢
    cases res with
    | error e => exact hFrame
    | ok pair =>
      obtain ⟨summary, sgi⟩ := pair
      simp only at hne ⊢
      split
      · rename_i receiverTid hRecv
        rw [hRecv] at hne
        simp only [] at hne
        split
        · rename_i hLk
          simp only [hLk, ↓reduceIte] at hne
          split
          · rename_i callerV receiverV hCv hRv
            rw [hCv, hRv] at hne
            simp only [] at hne
            split
            · exact hFrame
            · rename_i st'' hDon
              simp only [PriorityInheritance.propagatePipChainCrossCore_replenishQueueOnCore]
              cases hSc : callDonationSchedContext? stW callerV.val receiverV.val with
              | none =>
                  rw [applyCallDonationOnCore_replenishQueueOnCore_of_no_donation stW st''
                    callerV receiverV (determineTargetCore st caller)
                    (determineTargetCore st receiverTid) hSc hDon c]
                  exact hFrame
              | some scId =>
                  rw [hSc] at hne
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hne
                  rw [applyCallDonationOnCore_replenishQueueOnCore_ne stW st'' callerV receiverV
                    (determineTargetCore st caller) (determineTargetCore st receiverTid) c
                    hne.1 hne.2 hDon]
                  exact hFrame
          · exact hFrame
        · exact hFrame
      · exact hFrame

/-- WS-RR RR2.6: `endpointCallWithCapsOnCore` preserves the object store's
extended invariant. -/
theorem endpointCallWithCapsOnCore_preserves_objects_invExt
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState)
    (hObjInv : st.objects.invExt) :
    (endpointCallWithCapsOnCore endpointId caller payload
      executingCore st).1.objects.invExt := by
  have hBareInv := endpointCallOnCore_preserves_objects_invExt endpointId caller
    payload executingCore st hObjInv
  unfold endpointCallWithCapsOnCore
  cases hCall : endpointCallOnCore endpointId caller
      payload executingCore st with
  | mk stCall res =>
    rw [hCall] at hBareInv
    cases res with
    | error e => exact hBareInv
    | ok sgi =>
      simp only
      repeat' split
      all_goals first
        | exact hBareInv
        | (rename_i h; exact receiveTransferCaps_objects_invExt hBareInv h)

-- ============================================================================
-- §5 WS-RR RR8.16 (`v0.35.200`): the scheduler and capability bundles across
--    the capability-transferring `.call` leg
-- ============================================================================

/-- **WS-RR RR8.16** (`v0.35.200`): *the capability transfer step preserves the
capability invariant bundle* — the one obligation the `.call` chain's own lift
reduces to, stated over the arguments `endpointCallWithCapsOnCore` fixes and
quantified over the two it does not.

**Why a reduction hypothesis and not
`ipcUnwrapCaps_preserves_capabilityInvariantBundle`'s own premises.**  That
lemma takes the transferred capabilities' sources (`hNames`: each capability's
target is the one its source slot holds), which the receive's resolution of the
sender's addresses would have to exhibit.  (Its slot-capacity premise is gone:
WS-ZA ZA5.3 made a CNode's slots a fixed array, so the bound is a theorem; and
its reply-cap backing premise, quantified over every capability, is gone since
the bundle's `capTargetKindBacked` backs a transferred capability through its
source.)  This
hypothesis is instead a statement about the *operation*, and it is exhibited: `receiveTransferCapsPreservesCapabilityBundle_of_none`
discharges it whenever the send asks to transfer nothing (WS-ZA ZA4.7: the
request is `sendCapRequest`, resolved from the sender's CSpace at the rendezvous,
so the obligation also covers the CDT nodes that resolution mints).

The residue — a usable bundle lemma for a grant-bearing transfer — is registered
debt. -/
def receiveTransferCapsPreservesCapabilityBundle
    (req : Option (Capability × Array SeLe4n.CPtr)) (endpointId : Option SeLe4n.ObjId) : Prop :=
  ∀ (target? : Option (TCB × Option CSpaceAddr)) (stI stJ : SystemState)
    (summary : CapTransferSummary),
    capabilityInvariantBundle stI →
    receiveTransferCaps req endpointId target? stI = .ok (summary, stJ) →
    capabilityInvariantBundle stJ

-- **WS-RR RR8.16** (`v0.35.200`): relocated here from the staged
-- `IPC/Invariant/FaultPreservation.lean`, so the production fault-path bundle
-- lifts can cite it — it reads no staged surface, being a composition of each
-- step's own `invExt` frame.

/-- The `.call` chain preserves `objects.invExt` — the rendezvous-plus-transfer
leg, the donation, and the priority-inheritance walk each do, and the chain is
their composition. Needed because the fault delivery writes the fault record
onto the chain's post-state, and that write is an `insert`. -/
theorem endpointCallCrossCoreDispatch_preserves_objects_invExt
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (executingCore : CoreId) (st : SystemState)
    (hObjInv : st.objects.invExt) :
    (endpointCallCrossCoreDispatch endpointId caller payload
      executingCore st).1.objects.invExt := by
  have hWc := endpointCallWithCapsOnCore_preserves_objects_invExt endpointId caller payload
    executingCore st hObjInv
  unfold endpointCallCrossCoreDispatch
  cases hWcEq : endpointCallWithCapsOnCore endpointId caller payload
      executingCore st with
  | mk stW resW =>
      rw [hWcEq] at hWc
      simp only at hWc ⊢
      cases resW with
      | error e => exact hWc
      | ok r =>
          obtain ⟨summaryW, sgiW⟩ := r
          simp only
          split
          · split
            · split
              · split
                · exact hWc
                · rename_i stD hDon
                  exact PriorityInheritance.propagatePipChainCrossCore_preserves_objects_invExt
                    _ _ _ _
                    (((applyCallDonationOnCore_preserves_objects_invExt _ _ _ _ _ _ hWc) hDon))
              · exact hWc
            · exact hWc
          · exact hWc

end SeLe4n.Kernel
