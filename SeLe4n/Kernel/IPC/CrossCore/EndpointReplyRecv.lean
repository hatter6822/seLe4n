-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyDispatch
import SeLe4n.Kernel.IPC.CrossCore.Fault
import SeLe4n.Kernel.IPC.Operations.Donation
import SeLe4n.Kernel.Architecture.SyscallReturn
import SeLe4n.Kernel.Scheduler.Operations
import SeLe4n.Kernel.SchedContext.NotificationDonation
import SeLe4n.Kernel.IPC.CrossCore.EndpointReceiveInPlace
import SeLe4n.Kernel.IPC.Operations.DonationRefusalCarrying
import SeLe4n.Kernel.Scheduler.ReturnedContextDrop

/-!
# The ReplyRecv transition, `endpointReplyRecvOnCore`

The one transition the `.replyRecv` syscall arm runs, in both the checked and the
unchecked dispatch (audit IPC-2, `v0.36.49`).  It composes, in seL4-MCS's
`doReplyTransfer` → `reply_remove` → `receiveIPC` order:

1. the reply leg, `endpointReplyOnCore`;
2. the donation pop, `replyRecvPopDonation`;
3. the reply leg's capability transfer, `replyRecvReplyTransfer` (seL4's
   `doReplyTransfer` → `doIPCTransfer` with no endpoint, under the reply
   capability's grant right), into the answered caller's receive slot;
4. the capability-installing receive leg, `endpointReceiveDualWithCapsOnCore`,
   which re-links the same Reply object to the next caller;
5. the post-receive donation, `replyRecvPostReceiveDonation`; and
6. the receive leg's priority hand-off, `applyReceiveLegPipHandoff`, then the
   answer to the replied-to caller and the receive leg's completed-sender stager.

**A faulted caller is answered as `.reply` answers it.**  The reply leg's caller
may be a thread whose fault the server is handling: fault delivery is a Call
(`faultDeliverOnCore`), so the faulted thread is the Reply's recorded caller.
seL4's `handleReplyRecv` runs `doReplyTransfer`, whose fault branch is
`handleFaultReply`, and so does this transition: the arm's transition
`replyRecvTransferOnCore` reads the caller's fault record on the pre-state
(`replyRecvCallerFaultAnswer?`), and on a faulted caller the reply leg delivers
the empty message and the caller is answered with `faultReplyApplyOnCore` — the
restart or the abandon `decodeFaultReply` chooses, with the fault record cleared
— in place of the delivered-message staging.  The receive leg is unchanged.
Both are the body `endpointReplyRecvAnsweringOnCore` at its answer;
`endpointReplyRecvOnCore` is that body for a caller carrying no fault.

Until `v0.36.49` the name `endpointReplyRecvOnCore` belonged to a two-leg
composite (reply leg then the bare receive leg) that no syscall arm called, and
the live body was `replyRecvBody` in `API.lean`.  The live body moved here under
the proved name, and the two-leg composite was deleted with the theorems that
were stated only about it, so every theorem that names `endpointReplyRecvOnCore`
is a theorem about the code the syscall executes.

This module holds the operations: the transition, its two donation halves and the
per-core write sets and scheduler footprint that mirror its control flow.  The
proofs are in `IPC/CrossCore/EndpointReplyRecvInvariant.lean`.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (bootCoreId
  LockKey)

/-- **WS-RM (`v0.35.6`): the pop half**, and the half that must run *before* the
receive leg.

seL4-MCS's `doReplyTransfer` calls `reply_remove` — which on a stack **head** is
`reply_pop`: it hands the scheduling context back and takes the frame off the
stack — and only then does `receiveIPC` run.  This kernel ran the whole donation
resolution *after* both legs, and that order is not merely unfaithful: the
receive leg re-links the very Reply the reply leg just answered, and
`Reply.consumed` keeps a head's stack links deliberately (the pop validates the
head by them), so `Reply.isFree` was false and `linkReply` / `replyStashValid`
both refused with `.replyCapInvalid`.  A passive server whose client donated its
scheduling context — the MCS steady state — could therefore never complete a
`seL4_ReplyRecv`.

Splitting the resolution at the point where it stops depending only on the reply
leg is what fixes that: the return needs nothing the receive leg establishes,
while the re-donation needs the thread the receive leg dequeued.  The returned
context is handed on so the post-receive half knows which arm it is on without
re-reading a binding this step has already cleared.

`returnDonatedSchedContextResolved` resolves the new owner off the context's own
reply stack, on this hop's pre-state — which is the pop's own pre-state, since
nothing runs between the two.  At depth 1 the stack is empty and the resolver
answers `none`, so that call is the pre-OD4 body verbatim
(`returnDonatedSchedContextResolved_eq_legacy_of_no_stack`).

WS-RR RR2.20: the return moves the context's binding from its holder to the
answered caller, so its pending CBS replenishments must follow (SM5.H.4).  Both
endpoints are read from this hop's **pre**-state, which is sound because
`returnDonatedSchedContextValid` never writes a `cpuAffinity`
(`returnDonatedSchedContext_getTcb?_placement_eq`).

**WS-HP HP4.5: this pop is head-driven too, and it has to be.**  The `.reply`
arm's pop reads the answered frame (`replyFrameHeadHolder?`); leaving this one
reading the recorded server's `.donated` binding would be one question answered
two ways on the two arms that ask it, and the two answers diverge on exactly the
state HP6 creates.  Here the frame needs no resolving: `rid` **is** the reply
capability the arm was invoked with, and `target` is the caller it answers, so
this arm is cleaner than `.reply`'s — which has to recover the frame from
`answeredReplyObject?` because its dispatch does not carry the capability.

Two arms rather than four, and what they mean changed: a frame heading no
scheduling context is the identity (where the binding reading said "this server
holds no donation"), and a holder or caller that will not promote to a
`ValidThreadId` is `.invalidArgument`.  The pre-HP4.5 `.objectNotFound` arm — an
unresolvable recorded server — is gone with the lookup it guarded; it was
unreachable, since the recorded server defaults to the invoking receiver, whose
TCB exists by the time the reply leg has succeeded.

**The result carries the HOLDER, and that is the whole of PR #897's second
finding.**  What this pop makes `.unbound` is the answered frame's head context's
own `boundThread`; what the post-receive half descheduled was
`recordedReplyServer?`, the server the answered caller recorded when it *Called*.
HP4.5 above repointed the **trigger** onto the frame and left the **deschedule**
on the binding-era proxy, and HP6.8's splice is what makes the two disagree: a
spliced middle caller leaves an orphan head, so the context's bound thread is no
longer the thread the caller recorded.  Measured on the live body — the holder
ended `.unbound` and still queued (`hasSufficientBudget` is unconditionally `true`
for an unbound thread, so it runs at its legacy TCB band charged to no
reservation), while an unrelated thread that still held its own reservation was
taken off its run queue and left `.ready`, which OD1.7 enumerates as
unrecoverable.  So the pair travels with the arm selector rather than beside it:
one `Option`, so a consumer cannot hold the context and the holder apart and pass
a different thread to the deschedule than the one this pop unbound.

The `.reply` arm's two pops (`applyReplyDonation`, `applyReplyDonationOnCore`)
have always descheduled `holder`; this is the fourth site of the same question,
and it was the only one answering it with a proxy. -/
def replyRecvPopDonation (rid : SeLe4n.ReplyId) (target : SeLe4n.ThreadId) :
    Kernel (Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) :=
  fun st =>
    match replyFrameHeadHolder? st rid with
    | some (oldScId, holder) =>
        -- The two `toValid?` matches are the sentinel refusals and nothing
        -- else: after them the pop and the migration read `holder` and
        -- `target` themselves (`v0.35.61` -- the return took `holderV.val` and
        -- the migration `holder`, one thread under two spellings, and every
        -- proof over this step carried a `toValid?_some_val_eq` rewrite to
        -- reconcile them).
        match holder.toValid?, target.toValid? with
        | some _, some _ =>
            -- The recipient is the answered caller, as seL4-MCS's `reply_pop`
            -- gives it (WS-SX SX12, D31), and the migration's destination is its
            -- home core, as the live `.reply` spine resolves it.
            -- seL4-MCS's `reply_pop` donates only to a recipient holding no
            -- context; one that holds its own leaves the context with its holder,
            -- the head popped (`keepDonatedSchedContext`).  No thread loses a
            -- context there, so there is no holder to deschedule.
            if donationRecipientAcceptable st target then
              match returnDonatedSchedContextResolved st holder oldScId target with
              | .error e => .error e
              | .ok st1' =>
                  .ok (some (oldScId, holder), SchedContextOps.settleReturnedContext st1'
                    (determineTargetCore st target) oldScId)
            else
              match keepDonatedSchedContextResolved st holder oldScId with
              | .error e => .error e
              | .ok st' => .ok (none, st')
        | _, _ => .error (.invalidArgument 0)
    -- **WS-ZA ZA6.34**: a frame heading a context no thread holds is popped as
    -- seL4-MCS's `reply_pop` pops it, the context donated to the answered caller
    -- and settled on its home core; no thread loses a context, so there is no
    -- holder to report.  A frame heading nothing pops nothing.
    | none =>
        match popUnheldReplyHead st rid target (determineTargetCore st target) with
        | .error e => .error e
        | .ok st' => .ok (none, st')

/-- **The pop, its reads first.**  `replyRecvPopDonation` settles a returned
context on the answered caller's home core, which it reads off the state the
pop ran on (`determineTargetCore st target`) — after the return wrote.  This
form reads that core before the return, where the guard that selects the
return is read, so no entry state is alive across the return's writes.  It is
the pop, with no assumption (`replyRecvPopDonation_eq_checked`), through which
the compiler runs it. -/
def replyRecvPopDonationChecked (rid : SeLe4n.ReplyId) (target : SeLe4n.ThreadId) :
    Kernel (Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) :=
  fun st =>
    match replyFrameHeadHolder? st rid with
    | some (oldScId, holder) =>
        match holder.toValid?, target.toValid? with
        | some _, some _ =>
            if donationRecipientAcceptable st target then
              let home := determineTargetCore st target
              match returnDonatedSchedContextResolved st holder oldScId target with
              | .error e => .error e
              | .ok st1' =>
                  .ok (some (oldScId, holder), SchedContextOps.settleReturnedContext st1' home oldScId)
            else
              match keepDonatedSchedContextResolved st holder oldScId with
              | .error e => .error e
              | .ok st' => .ok (none, st')
        | _, _ => .error (.invalidArgument 0)
    | none =>
        match popUnheldReplyHead st rid target (determineTargetCore st target) with
        | .error e => .error e
        | .ok st' => .ok (none, st')

/-- The pop's reads-first form is the pop, with no assumption; the compiler runs
it in the pop's place. -/
@[csimp] theorem replyRecvPopDonation_eq_checked :
    @replyRecvPopDonation = @replyRecvPopDonationChecked := rfl

/-- **The pop, each refusal carrying the state it stopped in** (WS-SX SX34):
`replyRecvPopDonationChecked` with its returns and pops in their
refusal-carrying forms, so a refusal before the pop's first write carries the
state handed in and one after it the state its stores reached; nothing reads
the state handed in once a store has run.  It is the pop with the refusal's
state forgotten, with no assumption (`replyRecvPopDonationR_eq`). -/
def replyRecvPopDonationR (rid : SeLe4n.ReplyId) (target : SeLe4n.ThreadId) :
    RefusalCarrying (Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) :=
  fun st =>
    match replyFrameHeadHolder? st rid with
    | some (oldScId, holder) =>
        match holder.toValid?, target.toValid? with
        | some _, some _ =>
            if donationRecipientAcceptable st target then
              let home := determineTargetCore st target
              match returnDonatedSchedContextResolvedR holder oldScId target st with
              | .error es => .error es
              | .ok st1' =>
                  .ok (some (oldScId, holder), SchedContextOps.settleReturnedContext st1' home oldScId)
            else
              match keepDonatedSchedContextResolvedR holder oldScId st with
              | .error es => .error es
              | .ok st' => .ok (none, st')
        | _, _ => .error (.invalidArgument 0, st)
    | none =>
        match popUnheldReplyHeadR rid target (determineTargetCore st target) st with
        | .error es => .error es
        | .ok st' => .ok (none, st')

theorem replyRecvPopDonationR_eq (rid : SeLe4n.ReplyId) (target : SeLe4n.ThreadId)
    (st : SystemState) :
    (replyRecvPopDonationR rid target st).mapError Prod.fst = replyRecvPopDonation rid target st := by
  unfold replyRecvPopDonationR replyRecvPopDonation
  simp only [← returnDonatedSchedContextResolvedR_eq, ← keepDonatedSchedContextResolvedR_eq,
    ← popUnheldReplyHeadR_eq]
  repeat' (first | rfl | (split <;> (try (rename_i h; simp only [h, refusalCarrying_mapError_error,
      refusalCarrying_mapError_ok]))))

/-- **Whether the donation pop commits, read on the state it runs on**
(seL4-MCS's `reply_pop`, decided before any write): a frame heading a context
bound to a holder pops as the held-head pop does (`heldPopCommits`: the return
to `target` where it holds no context, the held pop where it holds one), its
holder and `target` both promotable to valid threads; a frame heading an unheld
context pops as `unheldPopCommits` admits; a frame heading nothing pops
nothing.  It is the whole refusal surface of `replyRecvPopDonation`
(`replyRecvPopDonation_ok_iff_commits`). -/
def replyRecvPopCommits (st : SystemState) (rid : SeLe4n.ReplyId) (target : SeLe4n.ThreadId) :
    Bool :=
  match replyFrameHeadHolder? st rid with
  | some (scId, holder) =>
      holder.toValid?.isSome && target.toValid?.isSome && heldPopCommits st holder scId target
  | none =>
      match replyFrameHeadContext? st rid with
      | none => true
      | some scId => unheldPopCommits st scId target

/-- Whether the held pop's outer caller is a thread other than `c`. -/
def keptPopOuterIsNot (st : SystemState) (holder : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (c : SeLe4n.ThreadId) : Bool :=
  match replyStackOuterCaller? st scId with
  | .ok n => heldPopOuter? st holder n != some c
  | .error _ => true

/-- **The pop's commit test, read before the reply leg that precedes it.**
The reply leg writes no context, no other frame and no binding, keeps a head
frame's links, and makes the answered caller `c` ready; so every read of
`replyRecvPopCommits` on the leg's state is the same read on the state before
it, except the held pop's outer-caller test at `c` itself, which the leg's
wake falsifies (`keptPopOuterIsNot`).  Equal to the pop's own test on the
leg's state wherever the caller's reply link is the frame or nothing
(`endpointReplyOnCore_popCommits`). -/
def replyRecvPopAdmitsCore (st : SystemState) (rid : SeLe4n.ReplyId) (c : SeLe4n.ThreadId) :
    Bool :=
  match replyFrameHeadHolder? st rid with
  | some (scId, holder) =>
      holder.toValid?.isSome && c.toValid?.isSome &&
        (if donationRecipientAcceptable st c then donatedReturnCommits st holder scId c
         else keptPopCommits st holder scId && keptPopOuterIsNot st holder scId c)
  | none =>
      match replyFrameHeadContext? st rid with
      | none => true
      | some scId => unheldPopCommits st scId c

/-- Whether the answered caller's reply link is the frame `rid` or nothing: the
reply leg's removal then touches no frame but `rid`. -/
def replyRecvCallerFrameIs (st : SystemState) (c : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) :
    Bool :=
  match lookupTcb st c with
  | some t => t.replyObject == none || t.replyObject == some rid
  | none => true

/-- **The reply-receive's pop admission, on its entry state** (seL4-MCS's order:
`reply_pop` cannot refuse, so nothing a pop refusal would undo may be written
before it is decided).  A caller whose reply link names another frame is
refused here too: the leg's removal would then edit that frame's neighbours,
which the admission cannot read ahead. -/
def replyRecvPopAdmits (st : SystemState) (rid : SeLe4n.ReplyId) (c : SeLe4n.ThreadId) : Bool :=
  replyRecvCallerFrameIs st c rid && replyRecvPopAdmitsCore st rid c

/-- The deschedule of the thread the pop unbound, on the Call arm of
`replyRecvPostReceiveDonation`.

The pop has already returned that thread's donated context, so it is passive
unless the receive leg hands it a new one — and the new one goes to the
**receiver** `tid`.  So this is the identity when the holder *is* the receiver
(it keeps running on the new request's budget) and a real deschedule otherwise,
where the holder would stay queued while `.unbound` and run at its legacy TCB
priority charged to no reservation (PR #895 review round 8).

**The argument is the HOLDER, not `recordedReplyServer?`** (PR #897 review).  Both
were `recordedServer` until then, which is the thread the answered caller recorded
when it *Called* — a proxy for the thread the pop unbounds, and one HP6.8's splice
falsifies: an orphan head leaves the context bound to a thread the caller never
recorded.  Measured on the live body, that descheduled a bystander still holding
its own reservation (stranding it `.ready` off every queue) while leaving the
actual holder runnable and unbudgeted.  The holder now arrives inside the arm
selector `replyRecvPopDonation` returns, so no caller can supply a different
thread.  The two coincide on every non-delegated reply, which is why this is the
identity there (`replyRecvHolderDeschedule_eq_of_holder_eq_recordedServer`).

Named rather than inlined so the relation has one spelling and its own frames:
the two facts its consumers need are stated directly below each of them.

**It resolves its own core** (PR #895 review round 10).  The first cut took the
`serverCore` the caller had already computed, which is
`determineExecutingCore st recordedServer` — a core the server is *current* on,
falling back to `bootCoreId`.  A server that is queued rather than running
matches that nowhere, so the deschedule edited the boot core's queue while the
server sat on another, and the temporal-isolation defect this step exists to
close survived untouched on exactly the preempted case.  `determineTargetCore`
is no better: `affinityAdmitsCore` is `true` on every core for an unpinned
thread, so an unpinned server may legitimately sit on any queue while that
resolver answers `bootCoreId`.

Both are *proxies*; the fact a removal is about is where the thread is placed,
and `placedCoreOf?` is that witness.  Taking it as a parameter is what let a
core computed for the priority-inheritance walk decide a run-queue removal, so
the parameter is gone — a caller cannot pass the wrong core to a function that
does not accept one. -/
def replyRecvHolderDeschedule (tid holder : SeLe4n.ThreadId)
    (st : SystemState) : SystemState :=
  if holder = tid then st
  else descheduleAtPlacement st holder

/-- **WS-RM (`v0.35.6`): the post-receive half** — everything the donation
resolution cannot decide until the receive leg has run.

`returned?` is the **(context, holder)** pair `replyRecvPopDonation` handed back,
and it is passed rather than re-derived because the pop has already cleared the
binding that used to select this arm: reading it here would put every reply on the
never-donated path.

* If the receive rendezvoused with a **Call** — `nextThread` is now
  `.blockedOnReply`, a freshly dequeued request whose donation the queued `Call`
  deferred — the new client's context is donated to the **receiver** `tid`
  (`applyRendezvousCallDonation`, the step `.receive` performs too, WS-OD OD3.6),
  so a receiver that is itself the holder keeps running on the new request's
  budget; that donation migrates its own replenishments.  **When the holder is not
  `tid`** it receives nothing here — so it is descheduled on this arm too, exactly
  as on the one below.
* Otherwise (a plain `Send` rendezvous, or the server blocked with no waiter) the
  now-passive **holder** is descheduled at its placement.

A reply that popped **no** context leaves the receiver's binding as it was, so a
receive leg that dequeued a **Call** donates the new client's context to `tid`
exactly as `.receive` does (`applyRendezvousCallDonation`; seL4-MCS
`receiveIPC` → `reply_push` with `canDonate`): a receiver holding no context is
handed the client's, and a receiver already bound, or a client holding none, is
left as it was.  Nothing is descheduled there, since the pop made no thread
passive.  Every arm reverts the reply leg's priority-inheritance boost through
the cross-core chain walk from `recordedServer`.

**Two threads, two questions** (PR #897 review).  `recordedServer` is
`recordedReplyServer?` of the answered caller — the thread it recorded when it
*Called* — and it is the right start for the **chain walk**, which keys on
waiters rather than on donations (WS-HP HP7 kept that resolver for exactly this).
It is the **wrong** thread to deschedule: what the pop unbounds is the answered
frame's head context's `boundThread`, and HP6.8's splice makes the two differ on
reachable states.  Both deschedule arms therefore name the holder the pop
returned and both walks keep `recordedServer`; the two coincide on every
non-delegated reply, so this is the pre-fix body verbatim there. -/
def replyRecvPostReceiveDonation (tid recordedServer : SeLe4n.ThreadId)
    (nextThread : SeLe4n.ThreadId) (serverCore : Concurrency.CoreId)
    (returned? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) (st : SystemState) : Except KernelError (Unit × SystemState) :=
    match returned? with
    | none =>
        -- A reply that popped no context leaves the receiver as it was, and the
        -- receive leg's Call is donated to it exactly as `.receive` donates
        -- (seL4-MCS `receiveIPC` → `reply_push (canDonate)`): the new client's
        -- context goes to the receiver when the receiver holds none and the
        -- client holds one, and `applyRendezvousCallDonation` is the identity
        -- otherwise.  The reply leg has no say in it.
        if rendezvousDequeuedCall st nextThread then
            match applyRendezvousCallDonation st tid nextThread with
            | .error e => .error e
            | .ok st2 =>
                .ok ((), (PriorityInheritance.propagatePipChainCrossCore st2 recordedServer
                  serverCore).1)
        else
            .ok ((), (PriorityInheritance.propagatePipChainCrossCore st recordedServer
              serverCore).1)
    | some (_, holder) =>
        if rendezvousDequeuedCall st nextThread then
            -- New Call: donate to the RECEIVER `tid`, not the (possibly delegated)
            -- recorded server.  WS-RR RR2.20: via the cross-core form, so the new
            -- client's replenishments migrate to the receiver's home core as well.
            --
            -- **...and `tid` IS the HOLDER only when the pop unbound the receiver
            -- itself** (PR #895 review round 8, re-keyed at PR #897's).  Where the
            -- two differ the holder receives nothing here, and the pop has already
            -- made it `.unbound` — so leaving it queued would run it at its legacy
            -- TCB priority charged to no reservation, which is WS-OD OD3.6's
            -- defect on the delegated path.  No IPC bundle conjunct reads the
            -- scheduler, so only this deschedule keeps it off the run queue.
            --
            -- The deschedule runs on the PRE-donation state, because it is a
            -- consequence of the pop rather than of the new donation, and
            -- `removeRunnableOnCore` writes no object — so every object-level
            -- fact the donation needs transports across it unchanged.
            match applyRendezvousCallDonation
                (replyRecvHolderDeschedule tid holder st) tid nextThread with
            | .error e => .error e
            | .ok st2 =>
                .ok ((), (PriorityInheritance.propagatePipChainCrossCore st2 recordedServer serverCore).1)
        else
            -- **The same deschedule, resolved the same way** (PR #895 review
            -- round 11).  This arm passed `serverCore` — which `endpointReplyRecvOnCore`
            -- then computed as a core the server is *current* on, else the
            -- boot core (a resolver since deleted) — so a server preempted
            -- on a non-boot queue was removed from a queue it was not on and
            -- stayed runnable while `.unbound`.  Round 10 removed that proxy
            -- from the sibling arm above and left this one, because the fix
            -- protected a named wrapper while `removeRunnableOnCore` still
            -- accepted a core from anyone.  Both arms call one step now.
            --
            -- **...and on the HOLDER** (PR #897 review): the thread this arm
            -- makes passive is the one the pop unbound, and `recordedServer` is
            -- a *different* thread on an orphan head.  Descheduling it stranded a
            -- bystander that still held its own reservation while the real holder
            -- stayed runnable and unbudgeted.  The walk below still starts at
            -- `recordedServer`, because that one keys on waiters.
            .ok ((), (PriorityInheritance.propagatePipChainCrossCore
              (descheduleAtPlacement st holder) recordedServer serverCore).1)

/-- **The post-receive donation, each refusal carrying the state it stopped
in** (WS-SX SX34): `replyRecvPostReceiveDonation` with the dequeued caller's
donation in its refusal-carrying form (`applyRendezvousCallDonationR`), so a
refusal carries the state the donation stopped in (after the holder's
deschedule where the pop handed a context back) and nothing reads the state
handed in once the donation has written.  It is the post-receive donation with
the refusal's state forgotten, with no assumption
(`replyRecvPostReceiveDonationR_eq`). -/
def replyRecvPostReceiveDonationR (tid recordedServer : SeLe4n.ThreadId)
    (nextThread : SeLe4n.ThreadId) (serverCore : Concurrency.CoreId)
    (returned? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) : RefusalCarrying Unit :=
  fun st =>
    match returned? with
    | none =>
        if rendezvousDequeuedCall st nextThread then
            match applyRendezvousCallDonationR tid nextThread st with
            | .error es => .error es
            | .ok st2 =>
                .ok ((), (PriorityInheritance.propagatePipChainCrossCore st2 recordedServer
                  serverCore).1)
        else
            .ok ((), (PriorityInheritance.propagatePipChainCrossCore st recordedServer
              serverCore).1)
    | some (_, holder) =>
        if rendezvousDequeuedCall st nextThread then
            match applyRendezvousCallDonationR tid nextThread
                (replyRecvHolderDeschedule tid holder st) with
            | .error es => .error es
            | .ok st2 =>
                .ok ((), (PriorityInheritance.propagatePipChainCrossCore st2 recordedServer
                  serverCore).1)
        else
            .ok ((), (PriorityInheritance.propagatePipChainCrossCore
              (descheduleAtPlacement st holder) recordedServer serverCore).1)

theorem replyRecvPostReceiveDonationR_eq (tid recordedServer nextThread : SeLe4n.ThreadId)
    (serverCore : Concurrency.CoreId)
    (returned? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) (st : SystemState) :
    (replyRecvPostReceiveDonationR tid recordedServer nextThread serverCore returned? st).mapError
        Prod.fst =
      replyRecvPostReceiveDonation tid recordedServer nextThread serverCore returned? st := by
  unfold replyRecvPostReceiveDonationR replyRecvPostReceiveDonation
  simp only [← applyRendezvousCallDonationR_eq]
  repeat' (first | rfl | (split <;> (try (rename_i h; simp only [h, refusalCarrying_mapError_error,
      refusalCarrying_mapError_ok]))))

/-- **The reply step's outcome where nothing was received** (D53): the
recorded server's priority-inheritance reversion, after the holder's deschedule
where the pop handed a context back, and the state a refused receive reports
(WS-SX SX33), on the state the receive returned.

**The holder keeps the core** (WS-SX SX36.2, the owner ruling "seL4 order",
plan D63): the deschedule is the holder-only one
(`descheduleKeepingCurrentOnCore` at `serverCore`, the executing core), so a
passive server whose context the pop returned stays the core's current thread,
as seL4's `rescheduleRequired` leaves `ksCurThread`.  A capability fault raised
after the refusal then runs on that thread and blocks it, and a refusal that
raises none leaves it to the scheduling point, which takes it off the core
without re-enqueueing it (`dropReturnedContextCaller`).  A holder that is not
current on `serverCore` is descheduled at its placement, as before.  On a
receive that dequeued no `Call` this differs from `replyRecvPostReceiveDonation`
only there: a successful receive is not followed by a fault, so that arm keeps
its deschedule at the step. -/
def replyRecvNothingReceived (recordedServer : SeLe4n.ThreadId) (serverCore : Concurrency.CoreId)
    (returned? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) (st : SystemState) :
    SystemState :=
  match returned? with
  | none => (PriorityInheritance.propagatePipChainCrossCore st recordedServer serverCore).1
  | some (_, holder) =>
      (PriorityInheritance.propagatePipChainCrossCore
        (descheduleKeepingCurrentOnCore st holder serverCore) recordedServer serverCore).1

/-- On a pop that handed nothing back, a post-receive donation the resolver
declines (`callDonationSchedContext?` answering `none`: the receiver already holds
a context, the dequeued caller holds none, or the two are one thread) is the chain
walk alone, whether or not a `Call` was dequeued. -/
theorem replyRecvPostReceiveDonation_none_of_declined (tid recordedServer nextThread : SeLe4n.ThreadId)
    (serverCore : Concurrency.CoreId) (st : SystemState) (nextV tidV : SeLe4n.ValidThreadId)
    (hNV : nextThread.toValid? = some nextV) (hTV : tid.toValid? = some tidV)
    (hNone : callDonationSchedContext? st nextThread tid = none) :
    replyRecvPostReceiveDonation tid recordedServer nextThread serverCore none st =
      .ok ((), (PriorityInheritance.propagatePipChainCrossCore st recordedServer serverCore).1) := by
  have h := applyReceiveRendezvousDonation_of_no_donation st tid nextThread nextV tidV hNV hTV hNone
  unfold applyReceiveRendezvousDonation at h
  unfold replyRecvPostReceiveDonation
  simp only []
  split
  · next hC => rw [if_pos hC] at h; rw [h]
  · rfl

/-- ...and on a receive leg that blocked, which hands back the receiver itself as
the thread it dequeued, that is always so: a thread donates nothing to itself. -/
theorem replyRecvPostReceiveDonation_none_self (tid recordedServer : SeLe4n.ThreadId)
    (serverCore : Concurrency.CoreId) (st : SystemState) (hRes : tid.isReserved = false) :
    replyRecvPostReceiveDonation tid recordedServer tid serverCore none st =
      .ok ((), (PriorityInheritance.propagatePipChainCrossCore st recordedServer serverCore).1) := by
  obtain ⟨tidV, hTV⟩ := Option.isSome_iff_exists.mp ((SeLe4n.ThreadId.toValid?_isSome_iff tid).mpr hRes)
  exact replyRecvPostReceiveDonation_none_of_declined tid recordedServer tid serverCore st tidV tidV
    hTV hTV (callDonationSchedContext?_self st tid)

/-- **WS-RM RM5.2**: the donation the pop handed back — the scheduling context
**and the thread it unbound** — as a total accessor.  `none` on the refusal arm
for the reason above: the post-receive step never runs there.

Renamed from `replyRecvPoppedDonation` at PR #897's review, with the pair the pop
now returns: an accessor called "context" that answers a `(context, holder)` pair
is a name that no longer describes what it is, and the holder is the load-bearing
half — it is the thread the post-receive half deschedules. -/
def replyRecvPoppedDonation (rid : SeLe4n.ReplyId) (target : SeLe4n.ThreadId)
    (st1 : SystemState) : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId) :=
  match replyRecvPopDonation rid target st1 with
  | .error _ => none
  | .ok (returned?, _) => returned?

/-- **The `MessageInfo` a reply-receive's reply carries**: its label and its
words (`msg.registers`, MR0 on), transferring no capability word.  The one
reading of the reply's message both answers use: a faulted caller's fault reply
(`replyRecvCallerFaultAnswer?`) and the reply a receive that completes a signal
makes (`replyRecvCompletesSignalArm`). -/
abbrev replyRecvReplyMessageInfo (label : Nat) (msg : IpcMessage) : MessageInfo :=
  { length := msg.registers.size, extraCaps := 0, label := label }

/-- **The answer a `.replyRecv` owes the caller it replies to**, read on the
pre-state: `none` for a caller carrying no fault (its message is delivered), and
for a faulted one the outcome `decodeFaultReply` gives the reply against the fault
the caller carries — the one decode the `.reply` arm's `faultReplyOnCore` runs.
The reply's words are `msg.registers` under the reply's `label`. -/
def replyRecvCallerFaultAnswer? (st : SystemState) (prevCaller : SeLe4n.ThreadId)
    (label : Nat) (msg : IpcMessage) : Option Architecture.FaultReplyOutcome :=
  match st.getTcb? prevCaller with
  | none => none
  | some tcb =>
      match tcb.pendingFault with
      | none => none
      | some tf =>
          some (Architecture.decodeFaultReply tf.fault tf.context
            (replyRecvReplyMessageInfo label msg) msg.registers)

/-- The answer is `none` exactly on a caller carrying no fault — the `.reply`
arm's own branch predicate. -/
theorem replyRecvCallerFaultAnswer?_eq_none (st : SystemState) (prevCaller : SeLe4n.ThreadId)
    (label : Nat) (msg : IpcMessage) (h : threadHasPendingFault st prevCaller = false) :
    replyRecvCallerFaultAnswer? st prevCaller label msg = none := by
  unfold threadHasPendingFault at h
  unfold replyRecvCallerFaultAnswer?
  cases hT : st.getTcb? prevCaller with
  | none => rfl
  | some tcb =>
    rw [hT] at h
    cases hF : tcb.pendingFault with
    | none => simp only [hF]
    | some tf => simp [hF] at h

/-- The message the reply leg delivers: the reply's own on an ordinary answer,
the empty message on a fault answer (a fault reply's payload is registers,
`faultReplyOnCore`). -/
@[inline] def replyRecvLegMessage (answer : Option Architecture.FaultReplyOutcome)
    (msg : IpcMessage) : IpcMessage :=
  match answer with
  | none => msg
  | some _ => IpcMessage.empty

/-- What the answered caller is left with: its delivered message staged as its
return frame on an ordinary answer, reporting `capInfo` (the reply leg's
capability transfer, `replyRecvReplyTransfer`); on a fault answer,
`faultReplyApplyOnCore` — the restart frame installed or the thread left
inactive, the fault record cleared — which is what the `.reply` arm's fault
branch applies, and stages no message. -/
@[inline] def replyRecvAnswerCaller (answer : Option Architecture.FaultReplyOutcome)
    (st : SystemState) (prevCaller : SeLe4n.ThreadId) (capInfo : Nat) : SystemState :=
  match answer with
  | none => Architecture.stageDeliveredMessage st prevCaller capInfo
  | some outcome => faultReplyApplyOnCore st prevCaller outcome

/-- **The reply leg's capability transfer** (seL4's `doReplyTransfer` →
`doIPCTransfer` with no endpoint, gated on the reply capability's grant right):
on an ordinary answer the replier's extra capabilities go into the answered
caller's receive slot (`replyTransferCaps`, read off the entry's state `pre`);
a faulted caller takes none, as seL4's `handleFaultReply` branch transfers no
capability. -/
@[inline] def replyRecvReplyTransfer (answer : Option Architecture.FaultReplyOutcome)
    (pre : SystemState) (replier prevCaller : SeLe4n.ThreadId) (grant : Bool) :
    Kernel CapTransferSummary :=
  match answer with
  | none => replyTransferCaps pre replier prevCaller grant
  | some _ => fun s => .ok ({ results := #[] }, s)

@[simp] theorem replyRecvLegMessage_none (msg : IpcMessage) :
    replyRecvLegMessage none msg = msg := rfl

@[simp] theorem replyRecvAnswerCaller_none (st : SystemState) (prevCaller : SeLe4n.ThreadId)
    (capInfo : Nat) :
    replyRecvAnswerCaller none st prevCaller capInfo =
      Architecture.stageDeliveredMessage st prevCaller capInfo :=
  rfl

@[simp] theorem replyRecvReplyTransfer_none (pre : SystemState)
    (replier prevCaller : SeLe4n.ThreadId) (grant : Bool) :
    replyRecvReplyTransfer none pre replier prevCaller grant =
      replyTransferCaps pre replier prevCaller grant := rfl

@[simp] theorem replyRecvReplyTransfer_some (o : Architecture.FaultReplyOutcome)
    (pre : SystemState) (replier prevCaller : SeLe4n.ThreadId) (grant : Bool) (s : SystemState) :
    replyRecvReplyTransfer (some o) pre replier prevCaller grant s = .ok ({ results := #[] }, s) :=
  rfl

/-- The reply leg's transfer is `receiveTransferCaps` on both answers (with no
request on a fault answer), so every frame the receive-side transfer has holds of
it. -/
theorem replyRecvReplyTransfer_eq_receiveTransferCaps
    (answer : Option Architecture.FaultReplyOutcome)
    (pre : SystemState) (replier prevCaller : SeLe4n.ThreadId) (grant : Bool) :
    replyRecvReplyTransfer answer pre replier prevCaller grant =
      receiveTransferCaps (if answer.isSome then none else replyCapRequest pre replier grant)
        none (receiverCapTarget? pre prevCaller) := by
  cases answer with
  | none => rfl
  | some _ => funext s; rfl

/-- **The reply leg's transfer moves nothing** on a fault answer, and on an
ordinary one when the reply capability lacks the grant right or the answered
caller `ct` has no IPC buffer the kernel may write or names no receive slot
(`replyTransferCaps_of_inert`): every in-place form of the arm is taken only
there. -/
theorem replyRecvReplyTransfer_of_inert (answer : Option Architecture.FaultReplyOutcome)
    (pre : SystemState) (replier prevCaller : SeLe4n.ThreadId) (grant : Bool) (ct : TCB)
    (hT : pre.getTcb? prevCaller = some ct)
    (hW : answer = none → replyTransferInert pre replier ct grant = true)
    (s : SystemState) :
    replyRecvReplyTransfer answer pre replier prevCaller grant s = .ok ({ results := #[] }, s) := by
  cases answer with
  | none => exact replyTransferCaps_of_inert pre replier prevCaller grant ct hT (hW rfl) s
  | some _ => rfl

/-- **WS-RM RM5.2**: the state `.replyRecv`'s receive leg runs on — the reply
leg's committed state `st1` with the donation pop applied, the reply leg's
capability transfer (`replyRecvReplyTransfer`, read off the entry's state `pre`)
and the caller's answer (`replyRecvAnswerCaller`), and then seL4-MCS `receiveIPC`'s return of the replier's bound
notification's context (`receiveReturnSchedContext`, blocking: `handleReplyRecv`
always blocks).

A *total* accessor over the two steps, so a hypothesis about the receive
leg's pre-state is a flat pre-state-computable expression rather than a
quantification nested under the steps' own success.  A refusal answers the
state before the refusing step, which is sound because the arm has already
returned `.error` there and the receive leg never runs: a hypothesis stated at
that value is an obligation with no consumer, never a claim about a state the
kernel reaches (`replyRecvReceiveLegState_eq_of_error`); the transfer itself
never refuses (`replyRecvReplyTransfer_ok`).

Derived from the transition rather than restated, so the accessor and the steps
cannot disagree about which state the receive leg sees. -/
def replyRecvReceiveLegState (answer : Option Architecture.FaultReplyOutcome)
    (pre : SystemState) (replier : SeLe4n.ThreadId) (grant : Bool)
    (rid : SeLe4n.ReplyId) (target : SeLe4n.ThreadId)
    (st1 : SystemState) : SystemState :=
  match replyRecvPopDonation rid target st1 with
  | .error _ => st1
  | .ok (_, st1q) =>
      match replyRecvReplyTransfer answer pre replier target grant st1q with
      | .error _ => st1q
      | .ok (xs, st1p) =>
          receiveReturnSchedContext true (replyRecvAnswerCaller answer st1p target xs.capInfo)
            replier


/-- **The state after the reply step** (seL4's `doReplyTransfer`, WS-SX SX32):
the reply leg's committed state `st1` with the donation pop, the reply leg's
capability transfer and the caller's answer applied, before anything of the
receive.  It is the state a refused receive reports (WS-SX SX33), and the
invariant families hold at it from the reply leg's and the pop's success
(`RecordsStep.replyRecvReplyStep` and its siblings).  Total, as
`replyRecvReceiveLegState`: a refusing pop answers the state before it, a value
nothing reads; the transfer never refuses (`replyRecvReplyTransfer_ok`). -/
def replyRecvReplyStepState (answer : Option Architecture.FaultReplyOutcome)
    (pre : SystemState) (replier : SeLe4n.ThreadId) (grant : Bool)
    (rid : SeLe4n.ReplyId) (target : SeLe4n.ThreadId)
    (st1 : SystemState) : SystemState :=
  match replyRecvPopDonation rid target st1 with
  | .error _ => st1
  | .ok (_, st1q) =>
      match replyRecvReplyTransfer answer pre replier target grant st1q with
      | .error _ => st1q
      | .ok (xs, st1p) => replyRecvAnswerCaller answer st1p target xs.capInfo

/-- The cores answering the caller may write: none for the staging (a register
write), and the fault outcome's (`faultReplyApplyCores`: an abandon deschedules
the thread where it is placed) on a fault answer. -/
@[inline] def replyRecvAnswerCores (answer : Option Architecture.FaultReplyOutcome)
    (st : SystemState) (prevCaller : SeLe4n.ThreadId) : List Concurrency.CoreId :=
  match answer with
  | none => []
  | some outcome => faultReplyApplyCores st prevCaller outcome

/-- WS-SM SM6.D (faithful seL4-MCS `ReplyRecv`): the *unchecked* reply-and-receive
body, shared by both dispatch arms (so the checked arm = a flow-gated wrapper over
exactly this).  Steps reusing the verified cross-core transitions:
1. **reply leg** — `endpointReplyOnCore` delivers to `prevCaller` (the recorded
   caller) and, **atomically with the delivery** (PR #827 review #3 fold), tears
   the answered frame off its reply stack and down the reply link
   (`removeCallerReplyFrame`, keyed on the caller's own `replyObject` — the
   single-use barrier).  The PIP reversion and the *deschedule* are deferred to
   step 4 — descheduling the server *before* the receive leg would leave a server
   that immediately rendezvouses with a queued `Call` stuck `.ready` but absent
   from the run queues (PR #822 review, 6J90-w);
2. **donation pop** — `replyRecvPopDonation` hands the old client's SC back.
   **WS-RM (`v0.35.6`) moved it here, between the legs**, which is seL4-MCS's own
   order: `doReplyTransfer` calls `reply_remove` — on a stack head, `reply_pop` —
   before `receiveIPC`.  It has to be here: the receive leg below re-links the
   very Reply `rid` the reply leg just answered, and a frame that *heads* a
   scheduling context keeps its stack links when its caller is consumed
   (`Reply.consumed`, deliberately — the pop validates the head by them), so
   `Reply.isFree` is false until this step takes it off;
3. **receive + re-link leg** — `endpointReceiveDualWithCapsOnCore … (some rid)`
   receives the next message, **installs the capabilities it carries** into the
   server's own CSpace, and, on a `Call` rendezvous, links the *same* freed reply
   object to the next caller atomically (#7.2 fold — faithful one-object reuse,
   formerly the separate `linkReceivedCaller` step);
4. **post-receive donation** — `replyRecvPostReceiveDonation` donates the new
   client's SC when a new `Call` rendezvoused, so the passive server keeps running
   on the new request's budget (seL4-MCS SC-follows-message), deschedules the
   server when nothing rendezvoused and it gave its context back, and always
   reverts the recorded server's priority-inheritance chain.

**The receive leg installs, and why it must** (PR #873 round 7).  It ran the
*bare* per-core receive until this cut, so a capability-bearing sender that parked
before the server invoked `.replyRecv` had its message moved across wholesale and
its capabilities dropped — while a sender that arrived *after* the server blocked
took the WithCaps send path and had them installed.  That is exactly the
arrival-order dependence the `.receive` arms shed one round earlier, surviving in
the one arm that is a receive without being spelled `.receive`.  A server loop
written the seL4-MCS way (`Recv` once, then `ReplyRecv` forever) would have
received capabilities on its first request and silently none afterwards.

The authority is the sender's, recorded on its blocked thread state
(`TCB.ipcCanGrant`, seL4's `blockingIPCCanGrant`) and read by the request the
receive resolves (`blockedSenderCapRequest`), so both orderings ask the same
question.  The summary is **returned** rather than
staged here, because the arm owns the return frame — `.replyRecv`'s `extraCaps`
is now the honest installed count instead of a hardcoded zero.

**The answer** (`answer`): what the replied-to caller is left with, written in
the reply step, after the reply leg's capability transfer and before the receive
leg (`replyRecvAnswerCaller`, WS-SX SX32, seL4's `doReplyTransfer` before
`handleRecv`) — its delivered message staged on `none`, the fault outcome applied
on `some` (`faultReplyApplyOnCore`).  The arm's transition
`replyRecvTransferOnCore` reads it off the caller's fault record and hands the
reply leg the message that answer delivers (`replyRecvLegMessage`); this body takes
the message as given, so every leg is the same transition on both answers. -/
noncomputable def endpointReplyRecvAnsweringOnCore (answer : Option Architecture.FaultReplyOutcome)
    (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (prevCaller : SeLe4n.ThreadId) (msg : IpcMessage) (grant : Bool)
    (executingCore : Concurrency.CoreId) (st : SystemState) :
    Except KernelError (CapTransferSummary × SystemState) :=
    -- WS-SM SM6.D (PR #822 review): capture the recorded server (the passive server
    -- `prevCaller` donated its SC to) and its home core BEFORE the reply leg consumes
    -- `prevCaller.blockedOnReply` — on a delegated reply cap this differs from the
    -- receiver `tid`, and the OLD donation return must key on it (not on `tid`).
    let recordedServer := (recordedReplyServer? st prevCaller).getD tid
    match endpointReplyOnCore tid prevCaller msg executingCore st with
    | (_, .error e) => .error e
    | (st1, .ok _replySgi) =>
        -- **WS-RM (`v0.35.6`): the pop runs here, between the legs** — seL4-MCS's
        -- own order, where `doReplyTransfer` calls `reply_remove` (on a stack head,
        -- `reply_pop`) before `receiveIPC`.  It must: the receive leg below re-links
        -- the very Reply `rid` the reply leg just answered, and a frame that heads a
        -- scheduling context keeps its stack links when its caller is consumed
        -- (`Reply.consumed`, deliberately — the pop validates the head by them), so
        -- `Reply.isFree` is false until this step takes it off.  With the pop last,
        -- `linkCallerReply` and the server-first stash both refused
        -- `.replyCapInvalid` and no passive server whose client had donated could
        -- ever complete a `seL4_ReplyRecv`.
        -- **WS-HP HP4.5**: keyed on the frame the reply capability names and the
        -- caller it answers, so this arm and the `.reply` arm ask one question.
        match replyRecvPopDonation rid prevCaller st1 with
        | .error e => .error e
        | .ok (returnedSc?, st1q) =>
        -- The reply leg's capability transfer, seL4's order: `doReplyTransfer`
        -- runs `reply_remove` (the pop above) and then `doIPCTransfer`, all
        -- before `receiveIPC`.  It must precede the receive leg, whose unwrap
        -- writes the replier's `caps_or_badges` words -- the very words that
        -- name the reply's extra capabilities -- and whose install fills the
        -- replier's receive slot.
        match replyRecvReplyTransfer answer st tid prevCaller grant st1q with
        | .error e => .error e
        | .ok (replySummary, st1p) =>
        -- WS-SM SM6.D (#7.2 fold): the receive leg links the *same* reply object
        -- `rid` (freed by the reply leg's folded consume — PR #827 review #3, and
        -- taken off its reply stack by the pop above — WS-RM) to the next `Call`
        -- caller atomically — faithful one-object reuse, formerly the separate
        -- `linkReceivedCaller nextThread (some rid)` dispatch step.
        -- seL4-MCS `receiveIPC` (always blocking under `handleReplyRecv`): a
        -- receiver that did not complete its bound notification returns that
        -- notification's context before the endpoint is looked at
        -- (`maybeReturnSchedContext`, `receiveReturnSchedContext`), as the
        -- `.receive` arm's leg does.
        -- **The caller is answered here, in the reply step** (WS-SX SX32): its
        -- delivered message staged, or, on a faulted caller, the fault answered
        -- (`replyRecvAnswerCaller`), before the receive leg runs -- seL4's
        -- `doReplyTransfer`, which wakes the caller and writes its frame (or
        -- runs `handleFaultReply`) before `handleRecv`.  The state the receive
        -- starts from is therefore a whole reply: the caller ready with its
        -- frame written and no fault record left to answer.
        match endpointReceiveDualWithCapsOnCore epId tid (some rid) executingCore
            (receiveReturnSchedContext true
              (replyRecvAnswerCaller answer st1p prevCaller replySummary.capInfo) tid) with
        | (_, .error e) => .error e
        | (st2, .ok (nextThread, summary, _)) =>
            -- The return donation's chain walk is told the core THIS syscall
            -- runs on, which is what its SGI decision is relative to ("is the
            -- boosted holder's home core remote?").  It used to be told
            -- `determineExecutingCore st recordedServer`, a core the server is
            -- *current* on or else the boot core: a wrong reference for that
            -- question, and the boot-core fallback this cut retired.  The walk's
            -- state is independent of the core
            -- (`propagatePipChainCrossCore_state_core_independent`).
            match replyRecvPostReceiveDonation tid recordedServer nextThread executingCore
                returnedSc? st2 with
            | .error e => .error e
            | .ok ((), st3) =>
                -- The receive leg's completed plain sender is staged by the arm
                -- (unit frame); its count is the returned `summary`.
                -- **WS-OD OD3.14: the receive leg's priority hand-off.**  The
                -- return donation's walk starts at `recordedServer`, which is the
                -- receiver `tid` on every NON-delegated reply and covers both
                -- legs there; on a *delegated* one they differ and the receiver
                -- has just completed a rendezvous, so `blockingServer` does not
                -- relate them and the reply leg's walk never reaches `tid`.  The
                -- newly dequeued caller's priority would be lost exactly as it
                -- was on `.receive` before OD3.14 -- the same defect at a sibling
                -- site.  Gated on the equality that makes the earlier walk BE
                -- this one, so the non-delegated arm is unchanged.
                .ok (summary, applyReceiveLegPipHandoff st3 tid nextThread recordedServer
                  executingCore)

/-- **The composite after its entry-state reads** (WS-SX SX33, checks first): the
reply-receive composite with the three values it reads off its entry state
handed in -- the recorded server, the reply's capability request and the
answered caller's receive target -- so that nothing reads the entry state once
the reply leg has written.  Out of line, so its arguments are computed before
the leg runs and the entry state is handed to the leg alone. -/
@[noinline] def endpointReplyRecvAnsweringBody (answer : Option Architecture.FaultReplyOutcome)
    (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (prevCaller : SeLe4n.ThreadId) (msg : IpcMessage)
    (executingCore : Concurrency.CoreId) (recordedServer : SeLe4n.ThreadId)
    (req : Option (Capability × Array SeLe4n.CPtr)) (target : Option (TCB × Option CSpaceAddr))
    (st : SystemState) : Except KernelError (CapTransferSummary × SystemState) :=
    match endpointReplyOnCore tid prevCaller msg executingCore st with
    | (_, .error e) => .error e
    | (st1, .ok _replySgi) =>
        match replyRecvPopDonation rid prevCaller st1 with
        | .error e => .error e
        | .ok (returnedSc?, st1q) =>
        match receiveTransferCaps req none target st1q with
        | .error e => .error e
        | .ok (replySummary, st1p) =>
        match endpointReceiveDualWithCapsOnCore epId tid (some rid) executingCore
            (receiveReturnSchedContext true
              (replyRecvAnswerCaller answer st1p prevCaller replySummary.capInfo) tid) with
        | (_, .error e) => .error e
        | (st2, .ok (nextThread, summary, _)) =>
            match replyRecvPostReceiveDonation tid recordedServer nextThread executingCore
                returnedSc? st2 with
            | .error e => .error e
            | .ok ((), st3) =>
                .ok (summary, applyReceiveLegPipHandoff st3 tid nextThread recordedServer
                  executingCore)

/-- The composite with its entry-state reads taken first, so the reply leg is
handed the entry state alone (`endpointReplyRecvAnsweringOnCore_eq_checked`). -/
def endpointReplyRecvAnsweringOnCoreChecked (answer : Option Architecture.FaultReplyOutcome)
    (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (prevCaller : SeLe4n.ThreadId) (msg : IpcMessage) (grant : Bool)
    (executingCore : Concurrency.CoreId) (st : SystemState) :
    Except KernelError (CapTransferSummary × SystemState) :=
  endpointReplyRecvAnsweringBody answer epId tid rid prevCaller msg executingCore
    ((recordedReplyServer? st prevCaller).getD tid)
    (if answer.isSome then none else replyCapRequest st tid grant)
    (receiverCapTarget? st prevCaller) st

/-- The reads-first composite is the composite, with no assumption; the compiler
runs it in the composite's place. -/
@[csimp] theorem endpointReplyRecvAnsweringOnCore_eq_checked :
    @endpointReplyRecvAnsweringOnCore = @endpointReplyRecvAnsweringOnCoreChecked := by
  funext answer epId tid rid prevCaller msg grant executingCore st
  unfold endpointReplyRecvAnsweringOnCore endpointReplyRecvAnsweringOnCoreChecked
    endpointReplyRecvAnsweringBody
  simp only [replyRecvReplyTransfer_eq_receiveTransferCaps]

/-- A reply-receive composite that succeeds found its caller waiting for the
reply (`replyRecvCallerAwaitsReply`): its reply leg checks that first. -/
theorem replyRecvCallerAwaitsReply_of_endpointReplyRecvAnsweringOnCore_ok
    {answer : Option Architecture.FaultReplyOutcome} {epId : SeLe4n.ObjId}
    {tid : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId}
    {msg : IpcMessage} {grant : Bool} {c : Concurrency.CoreId} {st : SystemState}
    {r : CapTransferSummary × SystemState}
    (h : endpointReplyRecvAnsweringOnCore answer epId tid rid prevCaller msg grant c st = .ok r) :
    replyRecvCallerAwaitsReply st prevCaller = true := by
  unfold endpointReplyRecvAnsweringOnCore at h
  cases hR : endpointReplyOnCore tid prevCaller msg c st with
  | mk s1 e =>
    cases e with
    | error e => rw [hR] at h; simp at h
    | ok y => exact replyRecvCallerAwaitsReply_of_endpointReplyOnCore_ok hR

/-- The `.replyRecv` composite for a caller carrying **no** fault: the reply leg
delivers `msg` and its return frame is staged (`endpointReplyRecvAnsweringOnCore`
at `none`).  Every in-place form of the arm is proven equal to this one. -/
def endpointReplyRecvOnCore (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (prevCaller : SeLe4n.ThreadId) (msg : IpcMessage) (grant : Bool)
    (executingCore : Concurrency.CoreId) (st : SystemState) :
    Except KernelError (CapTransferSummary × SystemState) :=
  endpointReplyRecvAnsweringOnCore none epId tid rid prevCaller msg grant executingCore st

/-- **The `.replyRecv` arm's transition**: the composite at the answer the
replied-to caller's own fault record selects on the pre-state
(`replyRecvCallerFaultAnswer?`).  seL4's `handleReplyRecv` → `doReplyTransfer`,
whose `tcbFault` test picks `handleFaultReply` over the message transfer; this is
the `.replyRecv` twin of the `.reply` arm's `replyTransferOnCore`, and both answer a
faulted caller with `decodeFaultReply` and `faultReplyApplyOnCore`.

Without it a fault handler answering with `ReplyRecv` — the idiomatic server loop —
woke the faulted thread `.ready` at the instruction that faulted with its fault
record still set, so the next ordinary reply it received from any server it
called was routed to the fault branch (`threadHasPendingFault`), letting that
server choose its program counter and stack pointer.

`label` is the reply's `MessageInfo` label and `msg` its payload (MR1 onward, the
reply capability's MR0 stripped); the decode reads `msg.registers` as the reply's
words, exactly as the `.reply` arm's decode reads its MR0 onward.

**Checks first** (WS-SX SX33, seL4's `reply_pop`, which cannot refuse): the
pop's admission (`replyRecvPopAdmits`) is read on the entry state, before the
reply leg writes anything, so a pop the kernel refuses leaves the state as it
found it.  It is exact against the pop on the leg's state
(`replyRecvPopDonation_ok_of_admits`, `replyRecvPopAdmits_of_pop_ok`). -/
def replyRecvTransferOnCore (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId) (label : Nat) (msg : IpcMessage)
    (grant : Bool) (executingCore : Concurrency.CoreId) (st : SystemState) : Except KernelError (CapTransferSummary × SystemState) :=
    if replyRecvPopAdmits st rid prevCaller then
      -- A faulted caller is handed the empty message, as `.reply`'s fault branch
      -- hands it (`faultReplyOnCore`): a fault reply's payload is registers.
      endpointReplyRecvAnsweringOnCore (replyRecvCallerFaultAnswer? st prevCaller label msg)
        epId tid rid prevCaller
        (replyRecvLegMessage (replyRecvCallerFaultAnswer? st prevCaller label msg) msg) grant
        executingCore st
    else .error (.invalidArgument 0)

/-- Where the pop is admitted, the arm's transition is the composite at the
caller's answer. -/
theorem replyRecvTransferOnCore_of_admits {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {label : Nat} {msg : IpcMessage}
    {grant : Bool} {c : Concurrency.CoreId} {st : SystemState}
    (h : replyRecvPopAdmits st rid prevCaller = true) :
    replyRecvTransferOnCore epId tid rid prevCaller label msg grant c st =
      endpointReplyRecvAnsweringOnCore (replyRecvCallerFaultAnswer? st prevCaller label msg)
        epId tid rid prevCaller
        (replyRecvLegMessage (replyRecvCallerFaultAnswer? st prevCaller label msg) msg) grant
        c st := by
  unfold replyRecvTransferOnCore; rw [if_pos h]

/-- **What a successful transition is**: the pop admitted on the entry state,
and the composite's own success. -/
theorem replyRecvTransferOnCore_ok {epId : SeLe4n.ObjId} {tid : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {label : Nat} {msg : IpcMessage}
    {grant : Bool} {c : Concurrency.CoreId} {st : SystemState}
    {r : CapTransferSummary × SystemState}
    (h : replyRecvTransferOnCore epId tid rid prevCaller label msg grant c st = .ok r) :
    replyRecvPopAdmits st rid prevCaller = true ∧
      endpointReplyRecvAnsweringOnCore (replyRecvCallerFaultAnswer? st prevCaller label msg)
        epId tid rid prevCaller
        (replyRecvLegMessage (replyRecvCallerFaultAnswer? st prevCaller label msg) msg) grant
        c st = .ok r := by
  unfold replyRecvTransferOnCore at h
  split at h
  · next hA => exact ⟨hA, h⟩
  · cases h

/-- On a caller carrying no fault, its pop admitted, the arm's transition is the
ordinary composite. -/
theorem replyRecvTransferOnCore_of_no_fault (epId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId) (label : Nat) (msg : IpcMessage)
    (grant : Bool) (c : Concurrency.CoreId) (st : SystemState)
    (h : threadHasPendingFault st prevCaller = false)
    (hA : replyRecvPopAdmits st rid prevCaller = true) :
    replyRecvTransferOnCore epId tid rid prevCaller label msg grant c st =
      endpointReplyRecvOnCore epId tid rid prevCaller msg grant c st := by
  rw [replyRecvTransferOnCore_of_admits hA,
    replyRecvCallerFaultAnswer?_eq_none st prevCaller label msg h]
  rfl

/-- The arm's transition that succeeds found its caller waiting for the reply. -/
theorem replyRecvCallerAwaitsReply_of_replyRecvTransferOnCore_ok {epId : SeLe4n.ObjId}
    {tid : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {prevCaller : SeLe4n.ThreadId} {label : Nat}
    {msg : IpcMessage} {grant : Bool} {c : Concurrency.CoreId} {st : SystemState}
    {r : CapTransferSummary × SystemState}
    (h : replyRecvTransferOnCore epId tid rid prevCaller label msg grant c st = .ok r) :
    replyRecvCallerAwaitsReply st prevCaller = true :=
  replyRecvCallerAwaitsReply_of_endpointReplyRecvAnsweringOnCore_ok (replyRecvTransferOnCore_ok h).2


-- ============================================================================
-- WS-RR RR8.12 Cut 8b: the `.replyRecv` arm's per-core write sets
-- ============================================================================
--
-- Relocated from the STAGED `InformationFlow/NonInterferenceCrossCore.lean` at
-- `v0.35.145`, beside the transitions they describe.  A write set declared in a
-- staged module is one a **production** scheduler-domain footprint cannot read,
-- and Cut 7's rule is that an arm's footprint is `schedFootprintOfCores` of the
-- arm's own SM8.B write set rather than of a second resolution of the same cores
-- -- so the footprint and the confinement claim cannot name different cores.
-- That is the same layering correction Cuts 5 and 7 made four times over: *when a
-- question has one owner and an asker that cannot see it, the owner is in the
-- wrong layer.*  The CONFINEMENT theorems stay in the staged module, because
-- `observableSlotsConfinedToCores` is its predicate.
--
-- They keep the `SeLe4n.Kernel` namespace they were declared in, so the move
-- renames nothing and every reference in the tree is untouched.

/-- SM8.B.2: the tail the post-receive half's non-rendezvous arm takes —
deschedule the now-passive **holder** at its placement, then revert the
**recorded server's** chain from the post-deschedule state.

Two threads, because the arm performs two steps that ask different questions
(PR #897 review): the deschedule is about the thread the pop unbound and the walk
about the thread the answered caller recorded.  A write set that named one thread
for both would be false of exactly the orphan head HP6.8's splice produces. -/
def replyRecvDescheduleAndWalkWriteSet (holder recordedServer : SeLe4n.ThreadId)
    (serverCore : Concurrency.CoreId) (st : SystemState) : List Concurrency.CoreId :=
  -- The deschedule's cores come from the SAME resolver the step uses, not from
  -- `serverCore`: this arm removed the server at `determineExecutingCore`'s
  -- answer until round 11, so the footprint named a core the transition did not
  -- write and omitted the one it did.
  descheduleAtPlacementCores st holder
    ++ pipChainWriteSet (descheduleAtPlacement st holder)
      recordedServer serverCore
      (descheduleAtPlacement st holder).objects.size
/-- **PR #895 review round 8**: the cores `replyRecvHolderDeschedule` may write.

None when the holder *is* the receiver, where the step is the identity because
the receiver keeps the new request's budget; the holder's own placement
otherwise, where it is a real deschedule.  Keyed on the holder since PR #897's
review, with the step it mirrors. -/
def replyRecvHolderDescheduleWriteSet (tid holder : SeLe4n.ThreadId)
    (st : SystemState) : List Concurrency.CoreId :=
  if holder = tid then []
  else descheduleAtPlacementCores st holder
/-- **The cores the nothing-received outcome (`replyRecvNothingReceived`) may
write**, mirroring its two arms: the chain walk from `recordedServer` where the
pop handed nothing back, and the holder's deschedule at its placement followed
by that walk where it handed a context back.  A refused receive, and a refused
post-receive donation, report that outcome (WS-SX SX34, D60's option (b)), so
the reply-receive's footprint names these cores on both error arms. -/
def replyRecvNothingReceivedWriteSet (recordedServer : SeLe4n.ThreadId)
    (serverCore : Concurrency.CoreId)
    (returned? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) (st : SystemState) :
    List Concurrency.CoreId :=
  match returned? with
  | none => pipChainWriteSet st recordedServer serverCore st.objects.size
  | some (_, holder) =>
      -- The holder-only deschedule (WS-SX SX36.2) writes no core where the
      -- holder is `serverCore`'s current thread, so the walk runs on `st`.
      if st.scheduler.currentOnCore serverCore = some holder then
        pipChainWriteSet st recordedServer serverCore st.objects.size
      else replyRecvDescheduleAndWalkWriteSet holder recordedServer serverCore st
/-- The chain walk's cores after the post-receive half's `Call` donation: the
walk from `recordedServer` on the donation's post-state.  On a refused donation
the nothing-received outcome's cores on the state handed to the donation, which
is the state a refused donation stops in on a well-formed object table
(`applyRendezvousCallDonationR_stops_at_entry`, D62). -/
def replyRecvRendezvousChainCores (st : SystemState) (tid nextThread recordedServer : SeLe4n.ThreadId)
    (serverCore : Concurrency.CoreId)
    (returned? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) : List Concurrency.CoreId :=
  match applyRendezvousCallDonation st tid nextThread with
  | .error _ => replyRecvNothingReceivedWriteSet recordedServer serverCore returned? st
  | .ok st2 => pipChainWriteSet st2 recordedServer serverCore st2.objects.size

/-- SM8.B.2 / WS-RR RR2.20 / **WS-RM (`v0.35.6`)**: **the cores the post-receive
half may write**, mirroring its own control flow.  Three shapes: a rendezvous
arm (on either pop answer) donates (per-core silent) and walks from the
post-donation state; the arm that popped nothing and dequeued no `Call` walks the
chain from its pre-state; the remaining arm deschedules the recorded server on
its own core first.  A refused donation reports the nothing-received outcome
(WS-SX SX34), so its entry is that outcome's cores
(`replyRecvRendezvousChainCores`); the confinement theorem of the step that
succeeds rules it out.

The arm is selected by `returned?` — the context the pop handed back — rather
than by re-reading a binding the pop has already cleared, which is the same
reason the transition takes it as an argument. -/
def replyRecvPostReceiveDonationWriteSet (tid recordedServer nextThread : SeLe4n.ThreadId)
    (serverCore : Concurrency.CoreId)
    (returned? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId))
    (st : SystemState) : List Concurrency.CoreId :=
  match returned? with
  | none =>
      if rendezvousDequeuedCall st nextThread then
        replyRecvRendezvousChainCores st tid nextThread recordedServer serverCore returned?
      else pipChainWriteSet st recordedServer serverCore st.objects.size
  | some (_, holder) =>
      if rendezvousDequeuedCall st nextThread then
        -- The deschedule's cores come FIRST, because it runs first: the
        -- holder is taken off its own core before the new client's context
        -- is donated to the invoker (PR #895 review round 8).  A footprint
        -- that omitted them would be false of exactly that arm.
        replyRecvHolderDescheduleWriteSet tid holder st ++
          (replyRecvRendezvousChainCores (replyRecvHolderDeschedule tid holder st) tid nextThread
              recordedServer serverCore returned?)
      else replyRecvDescheduleAndWalkWriteSet holder recordedServer serverCore st
/-- The cores the `.replyRecv` tail writes after the post-receive donation: the
receive leg's priority hand-off, on the donation's post-state; empty on the
fail-closed arm.  The answer to the replied-to caller is no longer here: it is
written in the reply step (WS-SX SX32), and its cores are read there. -/
def replyRecvPostDonationTailCores
    (receiver nextThread recordedServer : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId)
    (returned? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) (st2 : SystemState) : List Concurrency.CoreId :=
  match replyRecvPostReceiveDonation receiver recordedServer nextThread executingCore returned? st2 with
  | .error _ => []
  | .ok (_, st3) =>
      receiveLegPipHandoffWriteSet st3 receiver nextThread recordedServer executingCore

/-- SM8.B.2: **the cores the live `.replyRecv` may write** — the answered
caller's home core, the receive leg's set at the reply's post-state, the
donation leg's set at the receive's post-state, and (**WS-OD OD3.14**) the
receive leg's priority hand-off at the donation return's post-state. Each leg is
read at the state that leg actually runs at, which is the discipline
`endpointCallDispatchChainWriteSet` established: reading a later leg at `st`
would name a different chain.

The fourth leg is empty on every **non-delegated** reply, because there the
donation return's own walk already started at the receiver and OD3.14's gate
makes this step the identity — so no pin taken against the three-leg set moves
on any state a non-delegated `.replyRecv` reaches. -/
def endpointReplyRecvAnsweringWriteSet (answer : Option Architecture.FaultReplyOutcome)
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId) (msg : IpcMessage) (grant : Bool)
    (executingCore : Concurrency.CoreId) (st : SystemState) : List Concurrency.CoreId :=
  determineTargetCore st prevCaller ::
    (match endpointReplyOnCore receiver prevCaller msg executingCore st with
     | (_, .error _) => []
     | (st1, .ok _) =>
        -- **WS-RM (`v0.35.6`)**: the pop runs between the legs and writes no core
        -- (`replyRecvPopDonation_confinedToCores`), so it contributes nothing here
        -- — but the states the later legs branch on are its post-state, and a
        -- write set that mirrors a transition has to read the states it reads.
        -- **WS-HP HP4.5**: keyed on the frame and the answered caller, as the
        -- transition is.
        (match replyRecvPopDonation replyId prevCaller st1 with
         | .error _ => []
         | .ok (returnedSc?, st1q) =>
          -- The reply leg's capability transfer writes no core (a CNode and
          -- the derivation tree), but the receive leg runs on its post-state.
          match replyRecvReplyTransfer answer st receiver prevCaller grant st1q with
          | .error _ => []
          | .ok (xs, st1p) =>
            -- The answer to the caller runs here, in the reply step (WS-SX
            -- SX32), on the transfer's post-state.
            replyRecvAnswerCores answer st1p prevCaller ++
            -- The return before the receive leg moves no run queue
            -- (`receiveReturnSchedContext_queues`); the leg runs on its post-state.
            (endpointReceiveDualWriteSet (receiveReturnSchedContext true
                (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo) receiver) endpointId
                executingCore ++
              (match endpointReceiveDualWithCapsOnCore endpointId receiver (some replyId) executingCore
                  (receiveReturnSchedContext true
                    (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo) receiver) with
               -- A refused receive reports the nothing-received outcome on the
               -- receive's state (WS-SX SX34), so its cores are named here.
               | (sE, .error _) =>
                  replyRecvNothingReceivedWriteSet
                    ((recordedReplyServer? st prevCaller).getD receiver) executingCore
                    returnedSc? sE
               | (st2, .ok (nextThread, _, _)) =>
                  -- The hand-off runs on the donation's post-state.
                  replyRecvPostReceiveDonationWriteSet receiver
                    ((recordedReplyServer? st prevCaller).getD receiver) nextThread
                    executingCore returnedSc? st2 ++
                    (replyRecvPostDonationTailCores receiver nextThread
                        ((recordedReplyServer? st prevCaller).getD receiver) executingCore
                        returnedSc? st2)))))

/-- The cores the ordinary `.replyRecv` composite (`endpointReplyRecvOnCore`) may
write: `endpointReplyRecvAnsweringWriteSet` at `none`. -/
def endpointReplyRecvWriteSet (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId) (msg : IpcMessage) (grant : Bool)
    (executingCore : Concurrency.CoreId) (st : SystemState) : List Concurrency.CoreId :=
  endpointReplyRecvAnsweringWriteSet none endpointId receiver replyId prevCaller msg grant
    executingCore st

/-- The cores the `.replyRecv` arm's transition (`replyRecvTransferOnCore`) may
write: the composite's at the answer the caller's fault record selects. -/
def replyRecvTransferWriteSet (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId) (label : Nat) (msg : IpcMessage)
    (grant : Bool) (executingCore : Concurrency.CoreId) (st : SystemState) :
    List Concurrency.CoreId :=
  endpointReplyRecvAnsweringWriteSet (replyRecvCallerFaultAnswer? st prevCaller label msg)
    endpointId receiver replyId prevCaller
    (replyRecvLegMessage (replyRecvCallerFaultAnswer? st prevCaller label msg) msg) grant
    executingCore st

-- ============================================================================
-- WS-RR RR8.12 Cut C2 (`v0.35.162`): the `.replyRecv` arm's scheduler-domain footprint
-- ============================================================================
--
-- The arm performs up to THREE SchedContext hand-offs, each migrating a
-- reservation's CBS replenishments between two cores: the pop between the reply
-- leg and the receive leg (`replyRecvPopDonation`, WS-RM), the pre-receive return on
-- the receive leg's block path (`cleanupPreReceiveDonationMigrated`, `v0.35.161`),
-- and the re-donation to the receiver when the receive leg dequeues a `Call`
-- (`replyRecvPostReceiveDonation`, WS-RR RR2.20).  The replenish segment below
-- mirrors the spine exactly, the way `endpointReplyRecvWriteSet` mirrors it for the run
-- segment: each hand-off is read AT THE STATE IT RUNS ON, through ITS OWN arm
-- selector -- the pop's frame trigger `replyFrameHeadHolder?` (the answer its
-- `returned?` carries, `replyRecvPopDonation_holder_eq_frameHead`), the block path's
-- `receivePreReturn?`, the re-donation's `callDonationSchedContext?` -- so the
-- footprint and the transition
-- cannot disagree about which cores a hand-off moves between.  Nothing is a
-- parameter, and no core is resolved a second way: every reading is one the
-- transition itself performs.
--
-- Why this arm could not take the `.receive` footprint's pre-state form: the pop
-- rewrites the receiver's binding between the reply leg and the receive leg, so a
-- pre-state reading of the receive leg's donation guard would be a proxy for the
-- guard the transition reads two legs later (*a proxy is not the fact*).  Reading
-- each leg at its own state is what `endpointReplyRecvWriteSet` has done since SM8.B.2;
-- this footprint has no such asymmetry, because its resolution and the
-- transition's are the same computation.
--
-- The two chain walks -- the reversion from the recorded server inside
-- `replyRecvPostReceiveDonation` and the receive leg's hand-off
-- (`applyReceiveLegPipHandoff`, WS-OD OD3.14) -- are in the RUN segment, not left
-- to the dynamic extension: `endpointReplyRecvWriteSet` re-runs the spine to the state
-- each walk starts from and appends `pipChainWriteSet` there, so every run queue
-- either walk re-buckets is a static member, bounded by the object count rather
-- than by a constant (a `LockSet` carries no cardinality bound).  What the
-- `pipChainStart_replyRecv*` obligations still add, through
-- `PriorityInheritance.pipChainSchedFootprint`, is the object domain's per-member
-- TCB write lock, which no scheduler footprint can name.  (`v0.35.162` recorded
-- the walks as "declared dynamically"; Cut C3a corrects that here and in the prose
-- that repeated it -- the `.call` and `.reply` write sets carry their walks the
-- same way.)

-- **WS-RR RR8.12 Cut C3a (`v0.35.163`)**: `replyRecvPopReplenishCores` -- the pop's
-- pair keyed on the `returned?` the pop answers -- is retired for the frame-keyed
-- `replyDonationReturnReplenishCores` (`IPC/CrossCore/EndpointReplyDispatch.lean`
-- §1), one owner for both reply-shaped arms: the `.reply` dispatch's return reads
-- the same trigger at the same state, and `replyRecvPopDonation_holder_eq_frameHead`
-- is what says a `returned?` the pop answers IS that trigger's answer.  (A `none`
-- answer is the unheld pop or the held pop that keeps the context with its holder;
-- the footprint names the hand-off's pair on both, a proven superset where the
-- pop moves no replenishment.)  Two spellings of one pair held together by a theorem is
-- the duplication this project retires.

/-- **WS-RR RR8.12 Cut C2**: the replenish-queue cores the post-receive half
migrates between -- the dequeued caller's home and the receiver's, when the
receive leg dequeued a `Call` AND the donation's own resolver answers `some` at
the state the donation runs on (on a pop that handed a context back, the
post-deschedule state, which is scheduler-only relative to the receive leg's
post-state; on one that handed none, the receive leg's post-state itself).  Every
other arm migrates nothing: a non-`Call` arm only walks the chain, after
descheduling the holder where the pop handed one back.

The three-way gate is the transition's own, clause for clause
(`replyRecvPostReceiveDonation`): a footprint keyed on fewer conditions would
declare two replenish locks for a migration that does not happen, and lock
contention is an observable channel (SM8.D's CC-5). -/
def replyRecvPostReceiveReplenishCores (tid nextThread : SeLe4n.ThreadId)
    (returned? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) (st : SystemState) :
    List Concurrency.CoreId :=
  match returned? with
  | none =>
      if rendezvousDequeuedCall st nextThread then
        rendezvousCallDonationReplenishCores st tid nextThread
      else []
  | some (_, holder) =>
      if rendezvousDequeuedCall st nextThread then
        rendezvousCallDonationReplenishCores (replyRecvHolderDeschedule tid holder st)
          tid nextThread
      else []

/-- **WS-RR RR8.12 Cut C2**: the replenish-queue cores the live `.replyRecv` may
write, mirroring the arm's own control flow -- the pop's pair at the reply leg's
post-state, the purge core of seL4-MCS `receiveIPC`'s return of the bound
notification's context (`receiveReturnReplenishCoresAt`, at the reply transfer's
post-state), the receive leg's block-path return at the return's post-state, and the
post-receive half's re-donation at the receive leg's post-state.  Each leg is read
at the state that leg actually runs at, which is the discipline
`endpointReplyRecvWriteSet` established for the run segment: reading a later leg at
`st` would name a different pair.

A failed leg contributes nothing, because the body then commits nothing and there
is no migration to cover. -/
def replyRecvHandoffReplenishCores (answer : Option Architecture.FaultReplyOutcome)
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId) (msg : IpcMessage) (grant : Bool)
    (executingCore : Concurrency.CoreId) (st : SystemState) : List Concurrency.CoreId :=
  match endpointReplyOnCore receiver prevCaller msg executingCore st with
  | (_, .error _) => []
  | (st1, .ok _) =>
      match replyRecvPopDonation replyId prevCaller st1 with
      | .error _ => []
      | .ok (returnedSc?, st1q) =>
        -- The reply leg's capability transfer migrates nothing, but the receive
        -- leg runs on its post-state.
        match replyRecvReplyTransfer answer st receiver prevCaller grant st1q with
        | .error _ => []
        | .ok (xs, st1p) =>
          -- The caller's answer (WS-SX SX32) migrates nothing; the receive leg
          -- runs on its post-state.
          replyDonationReturnReplenishCores st1 replyId prevCaller ++
            (receiveReturnReplenishCoresAt true
              (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo) receiver ++
            (receivePreReturnReplenishCores (receiveReturnSchedContext true
                (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo) receiver) endpointId
                receiver ++
              (match endpointReceiveDualWithCapsOnCore endpointId receiver (some replyId) executingCore
                  (receiveReturnSchedContext true
                    (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo) receiver) with
               | (_, .error _) => []
               | (st2, .ok (nextThread, _, _)) =>
                  replyRecvPostReceiveReplenishCores receiver nextThread returnedSc? st2)))

/-- **WS-RR RR8.12 Cut C2**: the scheduler-domain footprint of the live `.replyRecv`
arm -- the object-store table write lock, the run-queue write locks of
`endpointReplyRecvWriteSet` (the arm's own SM8.B write set, which its confinement
theorem `endpointReplyRecvOnCore_confinedToCores` is stated at, so the footprint and the
confinement claim cannot name different cores -- Cut 7's rule), and the
replenish-queue write locks of `replyRecvHandoffReplenishCores`.

**Every core is derived; nothing is a parameter.**  The remaining arguments are the
syscall's own operands, so a bracket resolving this footprint has everything it
needs before the transition runs.  Inert until the bracket cut, like every sibling.

The three hand-offs are covered by theorem, each at the cores the migration
actually resolves on the state it runs on
(`schedLockSet_endpointReplyRecvOnCore_covers_pop`, `…_covers_preReturnMigration`,
`…_covers_postReceiveDonation`); and where no hand-off fires the segment is empty
(`…_no_replenishQueue_of_no_donation`) and the transition writes no replenish queue
(`endpointReplyRecvOnCore_replenishQueueOnCore_of_no_donation`), so the declaration is exact
in both directions on that shape.  The run segment's coverage is
`endpointReplyRecvOnCore_confinedToCores`, stated at the same list. -/
def schedLockSet_endpointReplyRecvOnCore (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (replyId : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId)
    (msg : IpcMessage) (grant : Bool)
    (executingCore : Concurrency.CoreId) (st : SystemState) :
    List (LockKey × Concurrency.AccessMode) :=
  schedFootprintOfCores
    (endpointReplyRecvWriteSet endpointId receiver replyId prevCaller msg grant executingCore st)
    (replyRecvHandoffReplenishCores none endpointId receiver replyId prevCaller msg grant
      executingCore st)

/-- The scheduler-domain footprint of the `.replyRecv` arm's transition
(`replyRecvTransferOnCore`): the composite's write set and replenish cores at the
answer the caller's fault record selects and the message the reply leg then
delivers.  On a caller carrying no fault it is `schedLockSet_endpointReplyRecvOnCore`. -/
def schedLockSet_replyRecvTransferOnCore (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (replyId : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId)
    (label : Nat) (msg : IpcMessage) (grant : Bool)
    (executingCore : Concurrency.CoreId) (st : SystemState) :
    List (LockKey × Concurrency.AccessMode) :=
  schedFootprintOfCores
    (replyRecvTransferWriteSet endpointId receiver replyId prevCaller label msg grant
      executingCore st)
    (replyRecvHandoffReplenishCores (replyRecvCallerFaultAnswer? st prevCaller label msg)
      endpointId receiver replyId prevCaller
      (replyRecvLegMessage (replyRecvCallerFaultAnswer? st prevCaller label msg) msg) grant
      executingCore st)

/-- On a caller carrying no fault the arm's footprint is the composite's:
nothing is decoded and the reply leg delivers the message as given. -/
theorem schedLockSet_replyRecvTransferOnCore_of_no_fault (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (replyId : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId)
    (label : Nat) (msg : IpcMessage) (grant : Bool)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (h : threadHasPendingFault st prevCaller = false) :
    schedLockSet_replyRecvTransferOnCore endpointId receiver replyId prevCaller label msg grant
        executingCore st =
      schedLockSet_endpointReplyRecvOnCore endpointId receiver replyId prevCaller msg grant
        executingCore st := by
  unfold schedLockSet_replyRecvTransferOnCore replyRecvTransferWriteSet
  rw [replyRecvCallerFaultAnswer?_eq_none st prevCaller label msg h]
  rfl

-- No `_write_only` / `_pairwise_le` restatement here, and that is deliberate: both
-- are `schedFootprintOfCores_write_only` / `_pairwise_le` applied to this
-- footprint's own arguments, so a consumer reaches for the shared lemma directly.

-- No `_write_only` / `_pairwise_le` restatement here, and that is deliberate: both
-- are `schedFootprintOfCores_write_only` / `_pairwise_le` applied to this
-- footprint's own arguments, so a consumer reaches for the shared lemma directly.


/-- **The core a reply-receive's signal completion may donate on**, read on the
entry state: the receiver's home core, when it holds a bound notification;
none otherwise.

seL4-MCS `handleReplyRecv` runs `completeSignal`'s `maybeDonateSchedContext` on
the state the reply left, and the donation writes the receiver's home core
(`schedContextBindWriteSet`).  The reply writes no thread's affinity — its
donation return rewrites bindings and its migration moves a context's
reservation, never a thread (`replyTransferOnCoreChecked_homeCoresKept`) — so
the home core is read here, on the entry state, exactly.  The reply also keeps
the receiver's bound-notification code (`notificationsAndBindingsKept`).  What
the entry state does not settle without running the reply is the guard itself
(the reply may return the receiver's donated context, turning "the receiver
holds no context" true), so the core is named whenever a donation is possible
(`replyRecvDonationCores_eq_home_of_completes`): one core, never more. -/
def replyRecvDonationCores (st : SystemState) (receiver : SeLe4n.ThreadId) :
    List Concurrency.CoreId :=
  match st.getTcb? receiver with
  | some t => if t.boundNotificationCode = 0 then [] else [determineTargetCore st receiver]
  | none => []

/-- **The cores a reply-receive whose receive is refused after its reply may
write** (seL4-MCS `handleReplyRecv`: `handleInvocation` answers the caller, then
`handleRecv` refuses the receive capability): the reply leg's core, the caller's
answer, and the nothing-received outcome on the state the answer left
(`replyRecvNothingReceived`), read as the composite's write set reads them.  The
receive capability is refused after the reply only where the entry refuses it
(the flow gate), which the footprint does not read, so the arm names these cores
too. -/
def replyRecvAfterReplyStopCores (answer : Option Architecture.FaultReplyOutcome)
    (receiver : SeLe4n.ThreadId) (replyId : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId)
    (msg : IpcMessage) (grant : Bool) (executingCore : Concurrency.CoreId) (st : SystemState) :
    List Concurrency.CoreId :=
  determineTargetCore st prevCaller ::
    (match endpointReplyOnCore receiver prevCaller msg executingCore st with
     | (_, .error _) => []
     | (st1, .ok _) =>
        match replyRecvPopDonation replyId prevCaller st1 with
        | .error _ => []
        | .ok (returnedSc?, st1q) =>
          match replyRecvReplyTransfer answer st receiver prevCaller grant st1q with
          | .error _ => []
          | .ok (xs, st1p) =>
            replyRecvAnswerCores answer st1p prevCaller ++
              replyRecvNothingReceivedWriteSet ((recordedReplyServer? st prevCaller).getD receiver)
                executingCore returnedSc?
                (replyRecvAnswerCaller answer st1p prevCaller xs.capInfo))

/-- **The `.replyRecv` arm's scheduler-domain footprint**: the arm runs either the
composite (`replyRecvTransferOnCore`) or, when its receive completes the bound
notification (seL4-MCS `receiveIPC`'s first branch), the reply leg alone
(`replyTransferOnCoreChecked`) followed by the notification's completion, which
writes only the object store.  Which one runs turns on the labelling context the
footprint does not read, so it names both legs' cores: `schedFootprintOfCores` of
the two write sets and of the two replenish-core lists, and the cores the
completion's donation may write (`replyRecvDonationCores`).  Where the entry's
flow gate refuses the receive capability (`receiveRefused`, read on entry: the
gate reads the labelling context and the capability alone), the reply runs and
the receive is refused after it, so the arm names the cores that stop writes
too (`replyRecvAfterReplyStopCores`); an admitted receive's footprint is the
one without them (`schedLockSet_replyRecvArmOnCore_receiveAdmitted`).  The
canonical segments deduplicate the shared cores. -/
def schedLockSet_replyRecvArmOnCore (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (replyId : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId)
    (label : Nat) (msg : IpcMessage) (grant receiveRefused : Bool)
    (executingCore : Concurrency.CoreId) (st : SystemState) :
    List (LockKey × Concurrency.AccessMode) :=
  schedFootprintOfCores
    ((replyRecvTransferWriteSet endpointId receiver replyId prevCaller label msg grant
        executingCore st ++
      (if receiveRefused then
        replyRecvAfterReplyStopCores (replyRecvCallerFaultAnswer? st prevCaller label msg) receiver
          replyId prevCaller
          (replyRecvLegMessage (replyRecvCallerFaultAnswer? st prevCaller label msg) msg) grant
          executingCore st
       else [])) ++
      (replyTransferWriteSet receiver prevCaller (replyRecvReplyMessageInfo label msg)
        msg.registers msg executingCore st ++ replyRecvDonationCores st receiver))
    (replyRecvHandoffReplenishCores (replyRecvCallerFaultAnswer? st prevCaller label msg)
        endpointId receiver replyId prevCaller
        (replyRecvLegMessage (replyRecvCallerFaultAnswer? st prevCaller label msg) msg) grant
        executingCore st ++
      (replyTransferReplenishCores receiver prevCaller msg executingCore st ++
        replyRecvDonationCores st receiver))

/-- The composite's footprint is contained in the arm's. -/
theorem schedLockSet_replyRecvTransferOnCore_subset_arm (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (replyId : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId)
    (label : Nat) (msg : IpcMessage) (grant receiveRefused : Bool)
    (executingCore : Concurrency.CoreId) (st : SystemState) :
    ∀ p ∈ schedLockSet_replyRecvTransferOnCore endpointId receiver replyId prevCaller label msg
        grant executingCore st,
      p ∈ schedLockSet_replyRecvArmOnCore endpointId receiver replyId prevCaller label msg grant
        receiveRefused executingCore st :=
  schedFootprintOfCores_subset (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
    (fun _ h => List.mem_append_left _ h)

/-- **An admitted receive's footprint is the arm's without the after-reply
stop's cores**: where the entry's flow gate admits the receive capability, the
arm's footprint is the union of the two legs' write sets, replenish cores and the
completion's donation cores, exactly as before the receive was read after the
reply. -/
theorem schedLockSet_replyRecvArmOnCore_receiveAdmitted (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (replyId : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId)
    (label : Nat) (msg : IpcMessage) (grant : Bool)
    (executingCore : Concurrency.CoreId) (st : SystemState) :
    schedLockSet_replyRecvArmOnCore endpointId receiver replyId prevCaller label msg grant false
        executingCore st =
      schedFootprintOfCores
        (replyRecvTransferWriteSet endpointId receiver replyId prevCaller label msg grant
            executingCore st ++
          (replyTransferWriteSet receiver prevCaller (replyRecvReplyMessageInfo label msg)
            msg.registers msg executingCore st ++ replyRecvDonationCores st receiver))
        (replyRecvHandoffReplenishCores (replyRecvCallerFaultAnswer? st prevCaller label msg)
            endpointId receiver replyId prevCaller
            (replyRecvLegMessage (replyRecvCallerFaultAnswer? st prevCaller label msg) msg) grant
            executingCore st ++
          (replyTransferReplenishCores receiver prevCaller msg executingCore st ++
            replyRecvDonationCores st receiver)) := by
  simp only [schedLockSet_replyRecvArmOnCore, Bool.false_eq_true, ↓reduceIte, List.append_nil]

end SeLe4n.Kernel
