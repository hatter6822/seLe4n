-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.FrozenOps.Operations
import SeLe4n.Kernel.API
import SeLe4n.Model.FrozenState

/-!
# Frozen/live agreement — the correspondence, as something that runs

Each frozen operation re-implements a live transition against the frozen
representation.  Which live transition it re-implements was recorded only in a
markdown table in `FrozenOps/Operations.lean`'s module docstring, and in a
`mirrors X` sentence on each operation.  Nothing ran either one.  A frozen
operation could therefore drift from the transition it claims to mirror and stay
green: the frozen suite exercised the frozen operation alone, asserting against
what a human had read in the live code and written down.

That is not a hypothetical failure mode.  It is the one that actually happened,
five separate times, each found by a reader rather than by the build — a frozen
signal that left a bound thread blocked while the live one delivered to it, a
frozen dequeue that recorded a predecessor the live one did not, a frozen waiter
whose badge vanished.  And the table is *itself* wrong: row 5 names
`notificationSignal` as `frozenNotificationSignal`'s counterpart, while the
frozen operation mirrors the bound-aware composition the live `.notificationSignal`
arm actually runs.  Reading the table is how you get the wrong answer.

This module is the correspondence expressed as a computation.  Run the live
transition on a `SystemState`, run the frozen one on that state's `freeze`, and
compare.  A divergence then fails a test instead of waiting for a reviewer, and
naming the wrong counterpart fails too — because the comparison is against the
transition you actually called.

## What "agree" means

`FrozenKernelObject` re-represents exactly two variants: `.cnode` (slots become
a `CNodeRadix`) and `.vspaceRoot` (mappings become a `FrozenMap`).  The other six
reuse the runtime types verbatim, so agreement on them is *equality*, with no
observation to choose and therefore no field anyone can forget to include — save
a TCB's run-queue links, which represent the live run queue and are compared as
that queue (below).  The
two re-represented variants are compared through their lookups, in both
directions, so neither a missing entry nor an invented one passes.
-/

namespace SeLe4n.Kernel.FrozenOps

open SeLe4n.Model
open SeLe4n.Kernel.RadixTree

/-- Slot-level agreement for the one variant whose slots change representation.

Compared in **both** directions: every live slot must be present and equal in
the frozen tree, and every frozen slot must be present and equal in the live
map.  One direction alone would accept a frozen CNode carrying a capability the
live one does not. -/
def frozenCNodeSlotsAgree (f : FrozenCNode) (l : CNode) : Bool :=
  l.allSlots (fun s c => f.slots.lookup s == some c)
    && f.slots.toList.all (fun kv => l.lookup kv.1 == some kv.2)

/-- Mapping-level agreement for the other re-represented variant, in both
directions for the same reason. -/
def frozenVSpaceMappingsAgree (f : FrozenVSpaceRoot) (l : VSpaceRoot) : Bool :=
  l.mappings.toList.all (fun kv => f.mappings.get? kv.1 == some kv.2)
    && f.mappings.indexMap.toList.all (fun kv =>
         f.mappings.get? kv.1 == l.mappings.get? kv.1)
    -- PR #904 review (`v0.36.41`): the mapping epochs, both directions.
    && l.mappingEpochs.toList.all (fun kv => f.mappingEpochs.get? kv.1 == some kv.2)
    && f.mappingEpochs.indexMap.toList.all (fun kv =>
         f.mappingEpochs.get? kv.1 == l.mappingEpochs.get? kv.1)

/-- Object-level agreement.  Equality on the six verbatim variants; lookup
agreement on the two re-represented ones; a kind mismatch is a disagreement. -/
def frozenObjectAgrees (f : FrozenKernelObject) (l : KernelObject) : Bool :=
  match f, l with
  -- WS-ZA ZA4.5: a TCB is compared off its run-queue links.  The links are the
  -- live run queue's representation — where on its core's queue the thread
  -- sits — and the frozen surface represents its queue in `byPriority`
  -- instead; `frozenStateAgrees` compares the two queues directly.  WS-ZA
  -- ZA4.7: the erasure also clears what a blocked sender's capability filled in
  -- (`TCB.setSendCap`), which both surfaces store identically and a later
  -- receive delivers (and, for the two grant bits, whether the receive links
  -- the caller's reply), so those five fields are compared here.
  | .tcb a,          .tcb b          =>
      a.withoutRunLinks == b.withoutRunLinks
        && a.ipcBadge == b.ipcBadge && a.ipcBadged == b.ipcBadged
        && a.ipcCanGrant == b.ipcCanGrant && a.ipcCanGrantReply == b.ipcCanGrantReply
        && a.ipcFaultSend == b.ipcFaultSend
  | .endpoint a,     .endpoint b     => a == b
  | .notification a, .notification b => a == b
  | .untyped a,      .untyped b      => a == b
  | .schedContext a, .schedContext b => a == b
  | .reply a,        .reply b        => a == b
  -- PR #873 round 16: the two re-represented variants are **destructured**, not
  -- sampled.  Listing the fields to compare is how a field (then `lock`) came to
  -- be omitted, so a frozen operation that moved it differently from its live
  -- counterpart passed.  A binding here that goes unused is a field nobody
  -- compared, which the unused-variable linter reports; adding a field to
  -- either structure breaks this pattern until someone decides about it.
  | .cnode (fc@⟨frw, _fslots, flinks⟩),
    -- The live slot array is compared slot by slot (`frozenCNodeSlotsAgree`
    -- reads it whole, the CNode's slot map is read from it).
    -- The derivation links are compared word for word (PR #956 review): the
    -- frozen CNode carries them, and `frozenStateAgrees` compares the tree's
    -- edges they index.  The spare records are not compared: they are no
    -- slot's capability (`SpareCells`: logically one value).  The occupancy
    -- links are not compared: the frozen CNode keeps no order of its slots,
    -- and the links list exactly the slots the slot map fills (`occ_agree`).
    .cnode (lc@⟨lrw, _lcells, _, llinks, _, _locc, _, _lhead, _, _lspare⟩) =>
      frw == lrw
        && frozenCNodeSlotsAgree fc lc && flinks == llinks
  -- The spare mapping cells are not compared: they are no mapping
  -- (`MappingSpare`, `EpochSpare`, `TableSlotCell`: each logically one value).
  | .vspaceRoot (fv@⟨fasid, _fm, fbase, ftables, _fepochs, _fspare⟩),
    .vspaceRoot (lv@⟨lasid, _lm, lbase, ltables, _lepochs, _lspare, _lespare, _lentries,
      _ltspare⟩) =>
      fasid == lasid && fbase == lbase && ftables == ltables
        && frozenVSpaceMappingsAgree fv lv
  | _, _ => false

/-- State-level agreement over everything both phases model.

The object store is compared over the live object table's keys **and** the frozen
index, so an object appearing on one side only is a disagreement.  (WS-UC UC2:
the live keys are read off the table, not the ghost object index; an `all` does
not depend on the order it visits them in.)  The taint is compared with
the objects it lives in — a thread's and a notification's taint words are among
the fields `frozenObjectAgrees` compares — so provenance recorded against the
wrong carrier is an object disagreement.  The **run queue** is
compared in both directions and by priority, because whether a woken thread can
be selected is not visible in its TCB. -/
def frozenStateAgrees (fs : FrozenSystemState) (ls : SystemState) : Bool :=
  let objectsAgree :=
    ls.objects.toList.all (fun kv =>
      match fs.getObject? kv.1, ls.getObject? kv.1 with
      | some f, some l => frozenObjectAgrees f l
      | none,   none   => true
      | _, _           => false)
    && fs.objects.indexMap.toList.all (fun kv =>
         match fs.getObject? kv.1, ls.getObject? kv.1 with
         | some f, some l => frozenObjectAgrees f l
         | none,   none   => true
         | _, _           => false)
  -- The frozen phase is single-core by construction, and `freeze` takes the
  -- scheduler's state from the boot core; comparing against any other core would
  -- be comparing against something the frozen side never modelled.
  --
  -- PR #873 round 15: **the whole run queue, not just the current thread.**
  -- Comparing `current` alone accepted states whose run queues differ, which is
  -- the difference between a thread the scheduler can select and one it cannot.
  -- It is the divergence a wake produces, so leaving it out made the wake paths
  -- -- the very paths the recorded divergences were on -- the ones this relation
  -- could not see.
  --
  -- The subject is the priority buckets, because that is what *selection* reads:
  -- `frozenChooseThread` folds over its `byPriority` buckets and the live
  -- `chooseThread` over the run queue's buckets (`atPriority`), so two states whose buckets agree can select the same
  -- threads.  `membership` is deliberately not compared -- a `FrozenSet` is a
  -- key-presence map with `Unit` values, so frozen membership cannot change at
  -- all, and `frozenSchedule`'s own docstring records it as a read-only record
  -- of the population at freeze time.  Requiring it to track the live run queue
  -- would be requiring the representation to be something it is not; requiring
  -- the buckets to track it is requiring the frozen kernel to schedule the same
  -- threads, which is the claim that matters.
  --
  -- WS-ZA ZA4.5: the live buckets are read off the boot core's run-queue links
  -- (`bootRunQueueOrder`, `bootRunQueuePrio`), the same derivation `freeze`
  -- takes them from; under the link agreement they are the queue's
  -- (`freezeScheduler_byPriority_eq`).
  let lorder := bootRunQueueOrder ls
  let lb := SeLe4n.Kernel.RunQueue.byPriorityTableOf lorder (bootRunQueuePrio ls)
  let queueAgree :=
    -- Both directions over the union of bucket keys: a thread queued on one side
    -- only is a disagreement whichever side queues it, and an empty bucket on
    -- one side must face an empty or absent bucket on the other.
    (lorder.map (bootRunQueuePrio ls)
        ++ fs.scheduler.byPriority.indexMap.toList.map Prod.fst).all (fun prio =>
      (fs.scheduler.byPriority.get? prio).getD [] == (lb.get? prio).getD [])
  -- The derivation tree's stored part, its edge bound: its edges are a ghost
  -- (WS-ZA ZA5.3 part 5), read through the slot links each CNode arm compares.
  -- WS-ZA ZA6.37: every core's release-queue ends; the links themselves are the
  -- contexts' fields, which `objectsAgree` compares record by record.
  objectsAgree && queueAgree
    && decide (fs.scheduler.releaseHeadCode = ls.scheduler.releaseHeadCode)
    && decide (fs.scheduler.releaseCount = ls.scheduler.releaseCount)
    && fs.cdt.edgeBound == ls.cdt.edgeBound
    && fs.scheduler.current == ls.scheduler.currentOnCore Concurrency.bootCoreId
    && fs.scheduler.activeDomain == ls.scheduler.activeDomainOnCore Concurrency.bootCoreId

/-- Run-level agreement: the same refusal, or two successes whose states agree.

The refusal half is load-bearing.  A frozen operation that accepts what the live
one refuses is a divergence the state comparison never sees, because there is no
live state to compare against — and a frozen guard that went missing is exactly
how a parked sender with no message reached the frozen dequeue. -/
def frozenRunAgrees {α β : Type}
    (resultAgrees : α → β → Bool)
    (fr : Except KernelError (α × FrozenSystemState))
    (lr : Except KernelError (β × SystemState)) : Bool :=
  match fr, lr with
  | .error e, .error e' => e == e'
  | .ok (fa, fs), .ok (la, ls) => resultAgrees fa la && frozenStateAgrees fs ls
  | _, _ => false

/-- The result relation for the transitions that answer `Unit`: nothing to
compare, and saying so takes an argument rather than a wildcard. -/
def unitResultAgrees : Unit → Unit → Bool := fun _ _ => true

/-! ## The readings the two surfaces share, stated rather than assumed

A state comparison catches a frozen transition that *computes* something else.
It cannot catch a frozen transition that reads the same field for a different
reason, and then goes on reading it after the live side stops — which is how a
mirror drifts without any scenario changing.  Where a reading is shared, the
sharing is a theorem here.

`frozenRunAgrees` above is the behavioural half; this is the definitional one,
and unlike that half it needs no fixture to be decisive. -/

/-- **The frozen waiter fold reads a waiter's priority exactly as the live one
does** -- and it reads no live state at all doing it, which is why a surface with
no scheduling-parameter resolution can reproduce the live answer.

The live `computeMaxWaiterPriority` reads `effectiveSchedParams`, whose priority
component is `TCB.boostedPriority` at every binding since `v0.35.133` gave a base
priority one home (`effectiveSchedParams_fst_eq_boostedPriority`); the frozen
fold reads that accessor directly.  Quantifying over **every** `ls` is the
content: the live reading is a function of the waiter's record alone, so
substituting it into the frozen fold changes nothing.

PR #897's review reported the two as diverging, correctly against `v0.35.132`,
where the live reading took a `.bound` waiter's priority from its reservation and
this one did not.  `v0.35.133` closed that and left nothing in the tree saying
so, so the next cut to touch either reading had no way to find out it was
breaking the other.  Stated at the level of the **fold**, not of the accessor, so
a change to either side fails to elaborate: naming only the accessor equality
would be a fact about two functions neither of which this theorem is about.

What it deliberately does not say is that the two folds *agree on a state*.  They
enumerate their waiters differently -- `waitersOf` over `objectIndex.filterMap`,
`frozenWaitersOf` over a `FrozenMap.fold` -- so the visit orders differ, and the
result is order-insensitive only because it is a maximum.  That composite is the
differential's to check; this is the reading. -/
theorem frozenComputeMaxWaiterPriority_eq_live_reading
    (fs : FrozenSystemState) (ls : SystemState) (tid : SeLe4n.ThreadId) :
    frozenComputeMaxWaiterPriority fs tid
      = (frozenWaitersOf fs tid).foldl (fun acc waiterTid =>
          match fs.getTcb? waiterTid with
          | some waiterTcb =>
              let prio := (effectiveSchedParams ls waiterTcb).1
              match acc with
              | none => some prio
              | some curMax => some ⟨Nat.max curMax.val prio.val⟩
          | none => acc) none := by
  simp only [frozenComputeMaxWaiterPriority, effectiveSchedParams_fst_eq_boostedPriority]
  rfl

/-- **And the frozen resume compares the same priority the live resume compares**
(`v0.35.134`).  `resumeThread`'s preemption test is
`(resolveEffectivePrioDeadline st tcb).1`, which is `TCB.boostedPriority`
unconditionally; `frozenResumeThread` compared `TCB.priority` -- the **base** --
until this cut, so the two surfaces disagreed in both directions whenever either
thread carried an inherited boost.

Stated over the accessor rather than over the transition because the two
transitions differ in more than the comparison (the live one re-enqueues the
outgoing thread and calls `schedule`; the frozen spelling of that is clearing
`current`), so an equality of the programs is false while an equality of the
*readings* is the whole of what was wrong. -/
theorem frozenResumePreemptionReading_eq_live
    (ls : SystemState) (tcb : TCB) :
    tcb.boostedPriority = (resolveEffectivePrioDeadline ls tcb).1 :=
  (resolveEffectivePrioDeadline_fst_eq_boostedPriority ls tcb).symm

/-! ## The obligation: claiming coverage means running both

`frozenOpCoverage` (`FrozenOps/Operations.lean`) already says, for every
`SyscallId`, whether a frozen operation exists for it — and being total over the
type, it forces a new syscall to state one way or the other.  What it cannot say
is whether the frozen operation that exists still *does what the live one does*.
It is a claim about existence, and every recorded divergence was a frozen
operation that existed.

`frozenOpDifferentiallyChecked` is the other half: the syscalls whose frozen
operation the suite runs **beside** its live counterpart, on one state, comparing
the results.  It is total over `SyscallId` for the same reason, and the two are
interlocked below, so a covered syscall must either be differentially checked or
carry a stated reason it is not.  A gap is then a row someone wrote, not a row
nobody noticed. -/

/-- **The branches a frozen IPC operation can take.**

The coverage claim was keyed by `SyscallId`, so one scenario satisfied a whole
syscall.  `.send` was claimed on a fixture with *no receiver waiting*: the
rendezvous branch — a different transition, which the live `endpointSendDual`
completes with `storeTcbReceiveComplete` — was never compared against anything,
and neither was the call rendezvous that stages a reply.  Two of the divergences
found in round 17 lived in branches a per-syscall row reported as checked.

A row per branch cannot stop someone adding a branch without listing it; the
`SyscallId` keying could not do that either.  What it does is make the unit of
the claim the unit of the transition, so a `true` means the comparison ran on the
shape being claimed rather than on whichever shape the fixture happened to hit.

The list is the discriminating test each operation actually performs —
`receiveQ.head`, `sendQ.head` plus the dequeued sender's `ipcState`,
`pendingBadge`, `boundTCB` then `waitHead` — not a grouping chosen for the
table. -/
inductive FrozenOpBranch where
  /-- A signal delivered straight to the notification's bound TCB. -/
  | notificationSignalToBoundThread
  /-- A signal delivered to an ordinary waiter popped from the queue head. -/
  | notificationSignalToWaiter
  /-- A signal with no waiter and no bound thread: the badge is stored. -/
  | notificationSignalStoresBadge
  /-- A wait that takes a badge already pending. -/
  | notificationWaitConsumesBadge
  /-- A wait with nothing pending: the caller blocks. -/
  | notificationWaitBlocks
  /-- A send that finds a receiver waiting. -/
  | endpointSendToWaitingReceiver
  /-- A send with no receiver: the sender parks with its message. -/
  | endpointSendParks
  /-- A receive that dequeues a `.blockedOnSend` sender. -/
  | endpointReceiveFromBlockedSender
  /-- A receive that dequeues a `.blockedOnCall` caller. -/
  | endpointReceiveFromBlockedCaller
  /-- A receive with no sender queued: the receiver blocks. -/
  | endpointReceiveBlocks
  /-- A call that finds a receiver waiting. -/
  | endpointCallToWaitingReceiver
  /-- A call with no receiver: the caller parks. -/
  | endpointCallParks
  /-- A reply delivered to a linked `.blockedOnReply` caller. -/
  | endpointReplyToBlockedCaller
  /-- A suspend of a thread blocked in IPC: the blocking is cancelled first
  (seL4's `cancelIPC` from `suspend`), so no queue, reply or waiter list names
  the thread afterwards. -/
  | threadSuspendCancelsBlocking
  /-- A suspend of a runnable thread: it leaves the run queue. -/
  | threadSuspendRunnable
  /-- A suspend of a thread that is already `Inactive`: nothing changes. -/
  | threadSuspendInactive
  deriving DecidableEq, Repr, Inhabited

/-- Every branch, for the totality the interlocks below decide over. -/
def FrozenOpBranch.all : List FrozenOpBranch :=
  [ .notificationSignalToBoundThread, .notificationSignalToWaiter,
    .notificationSignalStoresBadge, .notificationWaitConsumesBadge,
    .notificationWaitBlocks, .endpointSendToWaitingReceiver, .endpointSendParks,
    .endpointReceiveFromBlockedSender, .endpointReceiveFromBlockedCaller,
    .endpointReceiveBlocks, .endpointCallToWaitingReceiver, .endpointCallParks,
    .endpointReplyToBlockedCaller, .threadSuspendCancelsBlocking,
    .threadSuspendRunnable, .threadSuspendInactive ]

/-- The syscall each branch belongs to. -/
def FrozenOpBranch.syscall : FrozenOpBranch → SyscallId
  | .notificationSignalToBoundThread => .notificationSignal
  | .notificationSignalToWaiter => .notificationSignal
  | .notificationSignalStoresBadge => .notificationSignal
  | .notificationWaitConsumesBadge => .notificationWait
  | .notificationWaitBlocks => .notificationWait
  | .endpointSendToWaitingReceiver => .send
  | .endpointSendParks => .send
  | .endpointReceiveFromBlockedSender => .receive
  | .endpointReceiveFromBlockedCaller => .receive
  | .endpointReceiveBlocks => .receive
  | .endpointCallToWaitingReceiver => .call
  | .endpointCallParks => .call
  | .endpointReplyToBlockedCaller => .reply
  | .threadSuspendCancelsBlocking => .tcbSuspend
  | .threadSuspendRunnable => .tcbSuspend
  | .threadSuspendInactive => .tcbSuspend

/-- WS-SM: the **branches** whose frozen transition is run against its live
counterpart by `FrozenOpsSuite`'s differential scenarios. -/
def frozenBranchDifferentiallyChecked : FrozenOpBranch → Bool
  | .notificationSignalToBoundThread => true   -- against `notificationSignalBound`
  | .notificationWaitConsumesBadge => true     -- against `notificationWait`
  | .notificationWaitBlocks => true            -- against `notificationWait` (the
                                               -- idle park; pins the atomic
                                               -- `pendingMessage` clear on both
                                               -- sides -- PR #886 review)
  | .endpointSendParks => true                 -- against `endpointSendDual`
  | .endpointSendToWaitingReceiver => true     -- against `endpointSendDual`
  | .endpointReceiveFromBlockedSender => true  -- against `endpointReceiveDual`
  | .endpointReceiveFromBlockedCaller => true  -- against `endpointReceiveDual`
  | .endpointCallParks => true                 -- against `endpointCall`
  | .endpointCallToWaitingReceiver => true     -- against `endpointCall`
  | .endpointReplyToBlockedCaller => true      -- against the leg named in
                                               -- `frozenBranchLiveLeg` below
  | .threadSuspendCancelsBlocking => true      -- against `suspendThreadOnCore`
  | .threadSuspendRunnable => true             -- against `suspendThreadOnCore`
  | .threadSuspendInactive => true             -- against `suspendThreadOnCore`
  | _ => false

/-- **WHICH live leg a differentially-checked branch is run beside.**

The sibling of `frozenBranchLiveOperation`, and the sweep PR #895 review round 22
owed: that round named the *operation* claim, and this table asked the identical
question — with the identical answer wrong.  The `.reply` row said
`endpointReply`, the **bare** single-core leg, while `frozenEndpointReply` mirrors
`endpointReplyOnCore`, whose `_replier` is unused; the bare leg keeps the
`replier == expected` gate the cross-core spelling dropped (PR #822 review
6J-lYm), so the two part company on a delegated reply-cap holder.  Both claims
were latent for one reason: every fixture made the replier the recorded server,
where the counterparts coincide.

Keeping the two tables symmetric is itself a rule this file has paid for — round
11 found a hidden matrix cell in exactly the asymmetry between a declaration side
and a block side — so the leg counterpart is data here for the same reason the
operation counterpart is. -/
def frozenBranchLiveLeg : FrozenOpBranch → String
  | .notificationSignalToBoundThread => "notificationSignalBound"
  | .notificationWaitConsumesBadge => "notificationWait"
  | .notificationWaitBlocks => "notificationWait"
  | .endpointSendParks => "endpointSendDual"
  | .endpointSendToWaitingReceiver => "endpointSendDual"
  | .endpointReceiveFromBlockedSender => "endpointReceiveDual"
  | .endpointReceiveFromBlockedCaller => "endpointReceiveDual"
  | .endpointCallParks => "endpointCall"
  | .endpointCallToWaitingReceiver => "endpointCall"
  | .endpointReplyToBlockedCaller => "endpointReplyOnCore"
  | .threadSuspendCancelsBlocking => "suspendThreadOnCore"
  | .threadSuspendRunnable => "suspendThreadOnCore"
  | .threadSuspendInactive => "suspendThreadOnCore"
  | _ => ""

/-- **A leg counterpart is named exactly for the differentially-checked branches.**

Both directions, as with the operation table: an unnamed `true` row claims a
comparison against nothing, and a named `false` row reads like a check that does
not run. -/
theorem frozenBranchLiveLeg_named_iff_differentiallyChecked :
    FrozenOpBranch.all.all (fun b =>
      !(frozenBranchLiveLeg b).isEmpty == frozenBranchDifferentiallyChecked b) = true := by
  decide

/-- Why a branch is not yet run beside its live counterpart.  Non-empty exactly
for the unchecked ones, so the interlock cannot be satisfied by a blank row. -/
def frozenBranchUncheckedReason : FrozenOpBranch → String
  | .notificationSignalToWaiter => "ordinary-waiter delivery; scenario owed"
  | .notificationSignalStoresBadge => "store-only signal; scenario owed"
  | .endpointReceiveBlocks => "blocking receive; scenario owed"
  | _ => ""

/-! ### ...and at WHICH UNIT the comparison runs

**A leg-level agreement is not an operation-level one** (PR #895 review round
15).  The rows above say a branch's frozen transition is run beside a live
counterpart; they do not say *which* live counterpart, and for `.reply` the
answer is the **bare** `endpointReply` — a leg.  The live `.reply` *operation*
is that leg followed by the donation return and a priority-inheritance revert
(`endpointReplyWithDonation`), and nothing compared the frozen composite against
it.  So the table read "reply: checked" through three consecutive review rounds
in which the composite was found to be missing the donation pop, then the
server's deschedule, then the inheritance revert — each one a step the live
operation performs and the mirror did not, each one invisible to a differential
that stops at the leg.

This is the project's own *a proxy is not the fact*, and the remedy is round
13's second half: **ask which unit the property is about.**  The leg claim is
true and stays; what was missing is a second, separately stated claim.  A branch
whose live operation pairs further steps with its leg must therefore either
carry an operation-level differential or say why it is owed, exactly as the leg
claim already works — so the next step added to a live composite is a row
somebody has to write.

What this still cannot see is a step with no frozen counterpart *and* no live
constant to name, and a guard the frozen side simply omits: the operation-level
differential catches those only on a state that exercises them, which is why the
scenario is the unit of the claim and not the definition.

### ...and WHICH instance of that unit (PR #895 review round 22)

Round 15 fixed *leg versus operation* and left **which operation**, and the
answer lived in a **comment** — the one artefact nothing here reconciles.  The
row below named `endpointReplyWithDonation`, which is the *single-core* composite
and has no production caller: the live `.reply` arm routes through
`replyTransferOnCoreChecked` → `endpointReplyCrossCoreDispatch`.  The two are not
interchangeable, and they differ on exactly the authority question this surface
mirrors — the cross-core leg dropped the `replier == expected` gate (PR #822
review 6J-lYm: authority is the presented reply capability, and seL4-MCS reply
caps are delegatable) while the single-core composite still opens with the bare
`endpointReply`, which keeps it.  `frozenEndpointReply` accepts a delegated
replier, as the live spine does.  So on a delegated input the frozen composite
agrees with the **kernel** and disagrees with the named counterpart, and the row's
`true` was read as the former.

Latent only because the scenario was non-delegated — the replier *was* the
recorded server, where the two counterparts coincide — which is this project's
own *a proxy is not the fact* at the operation unit.

Three things this cut changes.  The counterpart becomes **data**
(`frozenBranchLiveOperation`) with an interlock, so it is reconciled rather than
read.  Its identity is pinned by a theorem PAIR rather than by a name —
`endpointReplyCrossCoreDispatch_independent_of_replier` and
`endpointReplyWithDonation_refuses_delegated_replier` — because a name check
establishes that some declaration exists, not that it says anything about the
claim citing it (the lesson `API.lean`'s `syscallDelegates` records from review
round 11).  And the live steps the differential does **not** reach are stated
(`frozenBranchOperationFrontier`) instead of implied, so a checked row bounds its
own claim: a number that implies an authority it does not have is what this
project keeps finding.
-/

/-- Whether the branch's **whole live operation** — leg plus every step the live
kernel pairs with it — is run beside the frozen composite. -/
def frozenBranchOperationChecked : FrozenOpBranch → Bool
  | .endpointReplyToBlockedCaller => true   -- `frozenEndpointReplyWithDonationReturn`
                                            -- against the live spine named in
                                            -- `frozenBranchLiveOperation` below
  | _ => false

/-- Why a branch's operation-level differential is owed.  Non-empty exactly for
the branches without one, so the interlock cannot be met by a blank row.

A branch whose live operation **is** its leg says so here rather than claiming an
operation-level check it does not run: that is a statement about the live kernel,
and it is the one that stops being true when someone composes a step onto it. -/
def frozenBranchOperationUncheckedReason : FrozenOpBranch → String
  | .endpointReplyToBlockedCaller => ""
  | .notificationSignalToBoundThread => "live operation is the leg"
  | .notificationSignalToWaiter => "leg differential owed first"
  | .notificationSignalStoresBadge => "leg differential owed first"
  | .notificationWaitConsumesBadge => "live operation is the leg"
  | .notificationWaitBlocks => "live operation is the leg"
  | .endpointSendToWaitingReceiver => "live operation is the leg"
  | .endpointSendParks => "live operation is the leg"
  -- WS-OD OD3.6 gave the live `.receive` rendezvous a SchedContext donation
  -- (`applyReceiveRendezvousDonation`); this surface mirrors the leg only.
  | .endpointReceiveFromBlockedSender => "receive-rendezvous donation not mirrored"
  | .endpointReceiveFromBlockedCaller => "receive-rendezvous donation not mirrored"
  | .endpointReceiveBlocks => "leg differential owed first"
  -- ...and the live `.call` rendezvous donates the caller's context
  -- (`applyCallDonation`), which `frozenEndpointCall` does not perform.
  | .endpointCallToWaitingReceiver => "call-rendezvous donation not mirrored"
  | .endpointCallParks => "call-rendezvous donation not mirrored"
  -- The live `.tcbSuspend` arm calls `suspendThreadOnCore` and nothing else.
  | .threadSuspendCancelsBlocking => "live operation is the leg"
  | .threadSuspendRunnable => "live operation is the leg"
  | .threadSuspendInactive => "live operation is the leg"

/-- **Every branch is either checked at the operation, or says why not.**

The sibling of `frozenBranch_checked_or_reasoned`, and total over
`FrozenOpBranch.all` for the same reason. -/
theorem frozenBranch_operation_checked_or_reasoned :
    FrozenOpBranch.all.all (fun b =>
      frozenBranchOperationChecked b
        || !(frozenBranchOperationUncheckedReason b).isEmpty) = true := by
  decide

/-- **A reason is not a substitute for the check**, at this unit too: no branch
may be both operation-checked and carry a reason it is not. -/
theorem frozenBranchOperationUncheckedReason_only_when_unchecked :
    FrozenOpBranch.all.all (fun b =>
      !(frozenBranchOperationUncheckedReason b).isEmpty
        == !frozenBranchOperationChecked b) = true := by
  decide

/-- **WHICH live operation an operation-checked branch is run beside.**

Data rather than a comment, because the counterpart's identity is the load-bearing
half of the claim and a comment is the one artefact nothing here reconciles: this
row said `endpointReplyWithDonation` — the *single-core* composite, with no
production caller and a reply leg that refuses a delegated reply-cap holder —
while the live `.reply` arm routes through `replyTransferOnCoreChecked` →
`endpointReplyCrossCoreDispatch`, which accepts one (PR #895 review round 22).

A string is not a check, and this one does not pretend to be: what pins the
counterpart is the theorem pair named in the section prose above.  What the
string buys is that the claim *states* its counterpart where the interlocks can
see it, so a branch claiming an operation-level check with no counterpart named
does not elaborate. -/
def frozenBranchLiveOperation : FrozenOpBranch → String
  | .endpointReplyToBlockedCaller => "endpointReplyCrossCoreDispatch"
  | _ => ""

/-- **A counterpart is named exactly for the operation-checked branches.**

Both directions, for the reason every other table here is reconciled both ways: a
`true` row with no counterpart claims a comparison against nothing, and a named
counterpart on an unchecked row reads like a check that does not run. -/
theorem frozenBranchLiveOperation_named_iff_operationChecked :
    FrozenOpBranch.all.all (fun b =>
      !(frozenBranchLiveOperation b).isEmpty == frozenBranchOperationChecked b) = true := by
  decide

/-- **The live steps an operation-level differential does NOT reach.**

Stated rather than implied.  `endpointReplyCrossCoreDispatch` is the live `.reply`
spine, and the arm wraps it in `replyTransferOnCoreChecked` → `replyTransferOnCore`
— seL4's `doReplyTransfer` — which adds a **fault branch** (a faulted caller takes
`faultReplyOnCore` instead) and the WS-RA **delivered-message staging**
(`Architecture.stageDeliveredMessage`, which writes the woken caller's register
context).  This surface mirrors neither, so a claim that stopped at "checked"
would imply an authority over the whole arm that it does not have — the shape this
project keeps finding in figures that read as measurements.

Non-empty is permitted on a *checked* row: unlike
`frozenBranchOperationUncheckedReason`, this is not an excuse for the absence of a
check but the boundary of one that runs. -/
def frozenBranchOperationFrontier : FrozenOpBranch → String
  | .endpointReplyToBlockedCaller =>
      "replyTransferOnCore's fault branch and delivered-message staging"
  | _ => ""

/-- **A frontier bounds a check; it does not stand in for one.**

An unchecked branch states its reason and has no frontier to state, so a frontier
on one would be a boundary drawn around nothing. -/
theorem frozenBranchOperationFrontier_only_when_checked :
    FrozenOpBranch.all.all (fun b =>
      (frozenBranchOperationFrontier b).isEmpty || frozenBranchOperationChecked b) = true := by
  decide

/-- **The operation claim implies the leg claim.**  A differential that runs the
whole operation necessarily runs its leg, so an operation-checked branch whose
leg is unchecked is a table that contradicts itself. -/
theorem frozenBranchOperationChecked_implies_leg_checked :
    FrozenOpBranch.all.all (fun b =>
      !frozenBranchOperationChecked b || frozenBranchDifferentiallyChecked b) = true := by
  decide

/-- **Every branch is either checked or carries a stated reason.**

Decided over `FrozenOpBranch.all`, so a new constructor makes this fail to
elaborate until its row exists. -/
theorem frozenBranch_checked_or_reasoned :
    FrozenOpBranch.all.all (fun b =>
      frozenBranchDifferentiallyChecked b
        || !(frozenBranchUncheckedReason b).isEmpty) = true := by
  decide

/-- A checked branch carries no "owed" reason, and an unchecked one carries no
empty reason: the two tables partition rather than overlap. -/
theorem frozenBranchUncheckedReason_only_when_unchecked :
    FrozenOpBranch.all.all (fun b =>
      frozenBranchDifferentiallyChecked b
        == (frozenBranchUncheckedReason b).isEmpty) = true := by
  decide

/-- WS-SM: a syscall is differentially checked when **every** branch of it is.

The per-syscall claim is now derived from the per-branch ones rather than
asserted beside them, so it cannot say "checked" while a branch of that syscall
has never run.  That is what it used to do: six syscalls read `true` while seven
of their thirteen branches had no comparison behind them. -/
def frozenOpDifferentiallyChecked (sid : SyscallId) : Bool :=
  -- The `any` guard is load-bearing: without it a syscall with no branches
  -- listed would satisfy the `all` vacuously and claim to be checked.
  FrozenOpBranch.all.any (fun b => b.syscall == sid)
    && FrozenOpBranch.all.all (fun b =>
         b.syscall != sid || frozenBranchDifferentiallyChecked b)

/-- WS-SM: why a frozen-covered syscall is not yet run beside its live
counterpart.  Non-empty exactly for the covered-but-unchecked ones, so the
interlock below cannot be satisfied by leaving a row blank. -/
def frozenOpUncheckedReason : SyscallId → String
  -- Partially checked: some branches run beside their live counterpart and some
  -- do not.  Named here rather than rounded up to `true`, which is what the
  -- per-syscall keying used to do -- see `frozenBranchUncheckedReason` for which.
  | .notificationSignal => "branch scenarios owed; see frozenBranchUncheckedReason"
  | .receive => "branch scenarios owed; see frozenBranchUncheckedReason"
  | .cspaceMint => "capability operation; scenario owed"
  | .cspaceDelete => "capability operation; scenario owed"
  | .serviceQuery => "service lookup; scenario owed"
  | .replyRecv => "compound reply+receive; scenario owed"
  | .schedContextConfigure => "budget operation; scenario owed"
  | .schedContextBind => "budget operation; scenario owed"
  | .schedContextUnbind => "budget operation; scenario owed"
  | .tcbSetPriority => "priority operation; scenario owed"
  | .tcbSetMCPriority => "priority operation; scenario owed"
  -- `.tcbSuspend` is checked per branch above, whole state against
  -- `suspendThreadOnCore`.  The resume is compared on its objects only
  -- (`FrozenOpsSuite` FO-060, FO-062 to FO-064): the live restart ends in a
  -- scheduling point that dispatches the picked thread, while
  -- `frozenResumeThread` leaves selection to `frozenSchedule`, so the
  -- `current` and run-queue halves of the whole-state comparison differ by
  -- design.  The resume is therefore not claimed as checked.
  | .tcbResume => "live restart dispatches at its scheduling point; objects compared, scheduler state not"
  | _ => ""

/-- **The interlock.**  Every syscall `frozenOpCoverage` claims a frozen
operation for is either run beside its live counterpart or carries a stated
reason it is not.  Adding a frozen operation and claiming coverage for it
therefore forces a choice: write the differential scenario, or say why not.

Decided by `SyscallId`'s finiteness, so a new constructor makes this theorem
fail to elaborate until its row exists — the same forcing `frozenOpCoverage`
itself relies on. -/
theorem frozenOpCoverage_obliges_differential_check :
    SyscallId.all.all (fun sid =>
      !frozenOpCoverage sid
        || frozenOpDifferentiallyChecked sid
        || !(frozenOpUncheckedReason sid).isEmpty) = true := by
  decide

/-- **The sound direction, load-bearing the other way.**  A differential
scenario may only claim a syscall that has a frozen operation at all — otherwise
the check would be comparing the live transition against nothing. -/
theorem frozenOpDifferentiallyChecked_implies_covered :
    SyscallId.all.all (fun sid =>
      !frozenOpDifferentiallyChecked sid || frozenOpCoverage sid) = true := by
  decide

/-- **A reason is not a substitute for a check.**  No syscall may be both run
and excused: an excuse left behind after the scenario landed would quietly
re-open the interlock's escape hatch. -/
theorem frozenOpUncheckedReason_only_when_unchecked :
    SyscallId.all.all (fun sid =>
      (frozenOpUncheckedReason sid).isEmpty
        || !frozenOpDifferentiallyChecked sid) = true := by
  decide

/-- **A reason names a frozen operation that exists** (`v0.36.38`).  An excuse
for not comparing a syscall the frozen phase does not cover would describe a
comparison nobody could run; the two `vspace` rows said "read-only in the frozen
phase" of arms whose only frozen operation was a lookup, and the coverage claim
has been withdrawn with them. -/
theorem frozenOpUncheckedReason_only_when_covered :
    SyscallId.all.all (fun sid =>
      (frozenOpUncheckedReason sid).isEmpty || frozenOpCoverage sid) = true := by
  decide

end SeLe4n.Kernel.FrozenOps
