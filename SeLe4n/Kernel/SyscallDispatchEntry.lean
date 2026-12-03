-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

-- WS-SM SM6.A: PRODUCTION (LANDED).  The cross-core-aware syscall dispatch entry
-- `syscallDispatchCrossCoreEntry` (`@[export lean_syscall_dispatch_cross_core]`)
-- is the live seam the Rust SVC handler resolves against; it runs the verified
-- `syscallDispatchFromAbi` (per-core caller via the threaded `executingCore`) and
-- fires the diff-recovered cross-core `.reschedule` SGIs.  (Former "STATUS:
-- staged" marker replaced with this landing note per the implement-the-improvement
-- rule; see WS-SM SM6.)

import SeLe4n.Kernel.Scheduler.PriorityInheritance.PerCore
import SeLe4n.Kernel.Concurrency.Runtime
import SeLe4n.Kernel.Concurrency.Locks.LockSetForSyscall
-- WS-LS LS2.4: the atomic step the seam commits, the footprint the entry's own
-- decode declares for it, and the proof that the footprint covers the step's
-- writes — the three fields of the seam's `BracketSpec`.
import SeLe4n.Kernel.SyscallDispatchStep
import SeLe4n.Kernel.SyscallSchedFootprint
import SeLe4n.Kernel.SyscallSeamCoverage
-- WS-SM SM6.E: the per-core cancellation and suspend the dispatch arms commit.
import SeLe4n.Kernel.IPC.CrossCore.Cancellation
-- WS-SM SM7.B: the shootdown round's pure transitions + target recovery
-- (`shootdownPostedTargets` / `shootdownPostedOps` /
-- `handleTlbShootdownReqOnCore`), the wait budget, and the typed
-- broadcast-TLBI dispatcher behind `completeShootdownRounds`.
import SeLe4n.Kernel.Architecture.TlbShootdownProtocol
-- WS-SM SM7.C: the catch-up commit drains each target's queue onto its own
-- per-core `perCoreTlb` view (`handleTlbShootdownReqOnCorePerCore`), making
-- the mounted per-core TLB model operative on the live shootdown path.
import SeLe4n.Kernel.Architecture.PerCoreTlbModel
import SeLe4n.Kernel.Architecture.TlbShootdownWait
import SeLe4n.Kernel.Architecture.TlbiForSharing
-- WS-SM SM7.B.12: the RPi5 platform binding — `shootdownSharingDomain`
-- reads `PlatformBinding.sharingDomain` directly, so a multi-cluster
-- port that changes the binding flips the live round's TLBI domain
-- without touching this module.
import SeLe4n.Platform.RPi5.Contract
import SeLe4n.Platform.FFI

/-!
# WS-SM SM6.A — Cross-core syscall dispatch entry (the live SGI-dispatch seam)

The C-callable seam the Rust SVC trap handler (`svc_dispatch::dispatch_svc`)
invokes for every syscall, in its cross-core-aware form.  It is the syscall
analogue of `perCoreTimerTickEntry` (the per-core timer ISR seam): it runs the
verified pure dispatch (`Platform.FFI.syscallDispatchFromAbi`) atomically against
the live kernel state, then **fires the cross-core `.reschedule` SGIs that the
state transition warrants** — recovered purely from the `(pre, post)` diff by
the SM5.F.4 dispatch `computeCrossCoreSgis`.

This closes the live half of the SM5.F.4 diff-based cross-core SGI dispatch for
the syscall path: the existing `Platform.FFI.syscallDispatchInner` commits the
post-state but never pokes a remote core, so a syscall whose effect makes a remote
thread newly runnable (an endpoint-call receiver or notification waiter / bound TCB
woken on another core — WS-SM SM6.A/SM6.B) or migrates its run-queue bucket (a
`.call`'s donation boosting a passive server pinned to another core) would leave
that core unscheduled until its next local timer tick.  This entry fires the IPI
immediately after the commit.  (The `computeCrossCoreSgis` diff recovers *both*
cases — see `crossCoreSgiBody_remote_wake` for the wake direction.)

**Single-core inertness (trace safety).** On the boot core,
`PriorityInheritance.computeCrossCoreSgis pre post bootCoreId = []` whenever every
thread's home core is the boot core (`computeCrossCoreSgis_nil_single_core`), and
a word with no flag raised fires nothing (`Concurrency.fireRaisedReschedules`).  So on the single-core
configuration the entry is observably identical to the boot-pinned
`syscallDispatchInner` — it commits the same state and performs no IPI.  The
model-layer trace harness exercises the pure `syscallEntryChecked`, not this
BaseIO seam, so the golden trace is unaffected.

The `@[export lean_syscall_dispatch_cross_core]` keeps the symbol live for the
Rust extern.  The live switchover (the trap handler calling this instead of the
boot-pinned `syscall_dispatch_inner`) lands with the per-core dispatch seam,
when the executing core is threaded into `syscallDispatchFromAbi` so the calling
thread is identified and descheduled on its own core rather than the boot core.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId SgiKind LockSet BracketSpec)

/-- **WS-SM SM7.B.12**: the sharing domain the live shootdown round's
TLBIs are issued in — read **directly from the platform binding**
(`PlatformBinding.sharingDomain`), so the entry follows the platform:
`.inner` on the single-cluster BCM2712 (the test suite `rfl`-pins the
computed value), `.outer` on a multi-cluster port that changes the
binding — and only this changes: the state protocol is
domain-invariant (`Architecture.tlbShootdown_outer_correct`), so every
SM7.B round theorem carries over unchanged. -/
def shootdownSharingDomain : Concurrency.SharingDomain :=
  Platform.PlatformBinding.sharingDomain
    (platform := Platform.RPi5.RPi5Platform)

/-- **WS-SM SM7.B.12**: the RPi5 binding computes `.inner` — the
single-cluster BCM2712 pin, now derived rather than hardcoded. -/
theorem shootdownSharingDomain_rpi5 :
    shootdownSharingDomain = .inner := rfl

/-- **WS-SM SM7.B.6 + SM7.B.7**: report a fail-closed barrier violation
and then genuinely stop.  **Never returns.**

Lean's `panic!` is a diagnostic, not a barrier.  It requires
`[Inhabited α]` precisely because the runtime prints the message and
then returns the default value — in `BaseIO Unit`, `()` — so a bare
`panic!` reports the violation and lets the caller carry on into the
commit it was meant to prevent (PR #854 review; the process even exits
`0`).  Both shootdown barriers were written that way and were therefore
fail-*open*: the round-lock acquire returned as though it held the lock,
and the acknowledgment timeout fell through to the catch-up commit.

So the two roles are split.  `panic!` still emits the message, because
it is the only thing here that produces one.  `Concurrency.fatalHaltAll`
(Rust `ffi_fatal_halt_all`, `-> !`) is the stop.  The trailing recursion
is unreachable — it exists so that this function is non-returning in
*Lean's* semantics rather than only by the FFI's promise, which is the
distinction the barriers got wrong in the first place.

**The halt is system-wide, not per-PE** (PR #854 review).  Parking only
the core that detected the fault is not a barrier: the mapping change
is already committed, so every other core carries on against a TLB this
one has just declared it could not clean, and the target that never
acknowledged can resume with the stale translation — the very hazard
the barrier exists to stop.  `fatalHaltAll` broadcasts the SM0.H
`haltAll` SGI (INTID 4) before parking; that INTID had been reserved
and documented since SM0.H with **no handler registered**, so this is
also where that declaration finally becomes functional. -/
partial def haltFailClosed (msg : String) : BaseIO Unit := do
  panic! msg
  Concurrency.fatalHaltAll
  haltFailClosed msg

/-- **WS-SM SM7.B.7**: the cooperative round-lock acquire's retry
budget.  Covers > 10⁵ round-lengths of retries (a round completes in
< 1 µs on the 4-core BCM2712, plan §3.4) — exhaustion means a
genuinely wedged round holder. -/
def shootdownRoundLockAcquireFuel : Nat := 1000000

/-- **WS-SM SM7.B.7**: the budget literal, pinned. -/
theorem shootdownRoundLockAcquireFuel_value :
    shootdownRoundLockAcquireFuel = 1000000 := rfl

/-- **WS-SM SM7.B.7**: the cooperative round-lock acquire — spin on the
try-lock, and on every failed attempt **service this core's own
pending shootdown obligation** (its acknowledged generation is below
the round currently published ⇒ an in-flight round is waiting on this
core: invalidate the local TLB and acknowledge that round, exactly the
`.tlbShootdownReq` handler's effect).

Without the servicing arm this loop would deadlock into the holder's
wait-timeout panic: the holder's round waits on THIS core's ack, and
with IRQs masked in the SVC path the `.tlbShootdownReq` SGI can never
preempt the spin.  With it, a lock-waiter discharges the in-flight
round's obligation itself (over-invalidation-safe full local flush —
the same conservative effect as the Rust handler; the holder's
catch-up commit drains the Lean-side queue), so the holder always
completes and releases.

Fuel-bounded fail-closed (the SM7.B.6 discipline): the fuel covers
> 10⁵ round-lengths of retries — exhaustion means a genuinely wedged
round holder, and halting is the safe verdict (proceeding without the
round would be the SMP-C4 hazard). -/
def acquireShootdownRoundLockServicingSelf
    (execCore : Concurrency.CoreId) : BaseIO Unit := do
  let rec go : Nat → BaseIO Unit
    | 0 => haltFailClosed "WS-SM SM7.B.7: shootdown round-lock acquire \
        exhausted its fuel — the in-flight round's holder is wedged; \
        halting fail-closed"
    | fuel + 1 => do
        if (← Concurrency.shootdownRoundLockTryAcquire) then
          pure ()
        else
          -- Self-service is a LOCAL obligation: clean exactly this
          -- core's view (the Rust handler's `tlbi vmalle1`), then
          -- acknowledge the round that flush discharged.  The in-flight
          -- round's initiator owns the broadcast step — no IS-broadcast
          -- here.  The generation read, the flush and the
          -- acknowledgment are ONE Rust call so a newer round cannot
          -- publish between them and make the acknowledgment name a
          -- round this core never serviced (WS-SM SM7.F.3).
          let _ ← Concurrency.shootdownSelfServiceRound execCore
          go fuel
  go shootdownRoundLockAcquireFuel

/-- **WS-SM SM7.B (debt (1))**: publish a round's collapsed operand list
into the Rust per-descriptor mailbox under the seqlock discipline —
`begin`, one `slot` per operand (index-addressed), then `commit len`.
Each `TlbInvalidation` is transmitted as its raw
`(toOpTag, toAsid, toVaddr)` encoding, matching the Rust
`decode_tlb_invalidation` decode (SM7.B op-tag conformance).  Called by
the initiator under the round lock, before the SGIs fire.

**WS-SM SM7.F.3**: the publish also carries the round's *generation*
(`gen`), which each target's handler latches before any TLB work and
acknowledges afterwards.  That is what makes an acknowledgment name the
round it discharged, so a `.tlbShootdownReq` SGI left pending by an
earlier round can never satisfy this one's wait. -/
def publishShootdownOps (ops : List Architecture.TlbInvalidation)
    (gen : Nat) : BaseIO Unit := do
  Concurrency.shootdownPublishBegin
  let mut i : Nat := 0
  for op in ops do
    Concurrency.shootdownPublishSlot i op.toOpTag op.toAsid op.toVaddr
    i := i + 1
  Concurrency.shootdownPublishCommit ops.length gen

/-- **WS-SM SM7.B (the live round runtime)**: complete the shootdown
round(s) a syscall commit posted — the runtime realisation of plan
§3.2 steps 1–6 around the already-committed pure posting.

`changed` is the posted-target set, the cores holding work of a round this
commit opened (`Architecture.shootdownPostedTargets pre post`), `ops` the
deduplicated posted operands (`Architecture.shootdownPostedOps`), and
`(lo, hi)` the diff-recovered **round-generation window** this commit
opened (`Architecture.shootdownRoundWindow pre post`); when no round was
posted this is `pure ()` (single-syscall inertness — no existing
syscall's runtime behaviour changes).

Sequence, under THE global round lock (the SM7.B.7 hardware-round
serialiser; acquired cooperatively,
`acquireShootdownRoundLockServicingSelf`):

1. **Publish the collapsed operands together with the round's
   generation** (`publishShootdownOps`), BEFORE the SGIs — so each
   target's handler latches the generation, retires just this round's
   operands locally (matching the Lean `handleTlbShootdownReqOnCore`
   per-descriptor effect) instead of a blanket `vmalle1`, and then
   acknowledges exactly that generation.  The `dsb ish` in
   `sendSgiToCore` orders the publish before any target can take the SGI
   (SM7.B debt (1)).

   There is deliberately **no ack reset** (WS-SM SM7.F.3, closing a
   stale-SGI hazard).  Under the SM7.A Boolean flag vector a round
   opened by clearing every online target's flag, and a
   `.tlbShootdownReq` SGI left pending by an *earlier* round — the
   cooperative acquire above self-acknowledges without consuming the
   interrupt — could be delivered in the window between that clear and
   this publish.  Its handler would then retire the *previous* round's
   operands and unconditionally set the flag, satisfying this round's
   wait with the target's TLB still holding the translation the round
   was supposed to retire.  Acknowledgments now carry the generation
   they discharged, so a stale delivery can only re-affirm an older
   round and nothing has to be cleared before a round opens.
2. One `.tlbShootdownReq` SGI per **online** non-initiator core (the
   SM7.A PR #838 P1 target-set obligation).  The full non-initiator
   set is poked — not just `changed` — because every online target owes
   this generation, and the handler is idempotent
   (`handleTlbShootdownReqOnCore_idempotent`); poking a subset could
   strand a target and hang the wait.
3. The initiator's local broadcast TLBIs — one `tlbiForSharing` per
   posted operand after the `vmalle1`-dominance collapse
   (`collapseShootdownOps`; effect-exact by
   `collapseShootdownOps_effect_eq`); each ends with the `dsb`+`isb`
   bracket.
4. Bounded wait for **this generation** acknowledged; timeout is a
   fail-closed panic (`shootdown_timeout_handling`: the verdict is
   exact, so the panic only fires on a genuinely hung round).
5. Model catch-up: fold `handleTlbShootdownReqOnCorePerCoreInWindow`
   over the targets — this commit's **own** descriptors drained on each
   target and on the initiator's own view, every model flag re-set,
   restoring quiescence (`shootdownRound_quiescent`) so the next round's
   posting succeeds.  Committed after the hardware acknowledgments
   certified that every target's TLBIs retired
   (`shootdownAck_release_acquire`).

On the v1.0.0 single-online-core boot this degenerates to: the publish,
zero SGIs, the local TLBIs, an immediately-satisfied wait, and the
catch-up commit.

**Model-vs-hardware catch-up fidelity — CLOSED at SM7.F.3.**  The model
*posting* (the pending-queue enqueue) rides the syscall's own atomic
`modifyGetKernelState` (`syscallDispatchCrossCoreEntry`), and this model
catch-up rides a *second* atomic step; neither is under the
`SHOOTDOWN_ROUND_LOCK`, which serialises only the hardware round.  A
concurrently-committed round can therefore have posted descriptors
between the two steps.  The catch-up is keyed on this commit's own
round-generation window, so it drains exactly the descriptors its own
rounds posted and leaves the other round's queued work for that round's
own catch-up
(`Architecture.shootdownCatchUpPerCoreInWindow_preserves_foreign`).  The
model can no longer report a core clean of an invalidation whose SGI has
not yet fired.

**Invariant carriage.**  Because a window drain deliberately leaves
foreign descriptors queued, it does *not* empty the pending queues the
way a whole-queue drain does, so the 12th `proofLayerInvariantBundle`
conjunct has to be carried rather than fall out:
`Architecture.shootdownCatchUpPerCoreInWindow_preserves_pendingBounded`
is the statement for this transition, resting on the per-core window
handler and its fold. -/
def completeShootdownRounds (changed : List Concurrency.CoreId)
    (ops : List Architecture.TlbInvalidation)
    (windowFrom windowTo : Nat)
    (execCore : Concurrency.CoreId) : BaseIO Unit := do
  if changed.isEmpty then
    pure ()
  else do
    -- A posted `vmalle1` supersedes every other operand — collapse to
    -- it once (`collapseShootdownOps_effect_eq`: the collapsed list's
    -- TLB effect is exactly the full list's) and reuse for both the
    -- per-descriptor mailbox publish and the initiator's broadcast.
    let collapsed := Architecture.collapseShootdownOps ops
    acquireShootdownRoundLockServicingSelf execCore
    -- WS-SM SM7.F.3 (PR #854 review P1): the round identity the HARDWARE
    -- side runs under is allocated HERE — under the round lock — and is
    -- deliberately NOT the model's commit-time `windowTo`.
    --
    -- The acknowledgment test is monotone (`acked_gen >= gen`), so this
    -- generation has to order the round against the rounds whose acks
    -- could satisfy its wait: hardware execution order.  The model's
    -- generation is allocated by the pure transition inside the atomic
    -- commit above, which is a *different* order — nothing ties a
    -- commit's position to its position in the round-lock queue.  With
    -- two cores posting concurrently, core A could commit generation N,
    -- stall, watch core B commit N+1 and run B's round to completion
    -- (every target's `acked_gen` now N+1), then acquire the lock and
    -- have its own wait for `>= N` satisfied instantly — returning from
    -- a round no target ever serviced, operands still live in every
    -- remote TLB.  That is an under-invalidation: the SMP-C4 hazard,
    -- and the same failure SM7.F.3 closed for *stale* acknowledgments,
    -- arriving here as the *premature* one.
    --
    -- Allocating under the lock makes allocation order execution order
    -- by construction, so no older round can be certified by a newer
    -- round's acks.  The counter starts at 0 and returns pre-increment
    -- +1, so `roundGen ≥ 1` always: a round never carries the
    -- vacuously-satisfied generation 0 (slots initialise to 0, and
    -- `0 >= 0` would pass with nothing serviced).  The Rust side fails
    -- closed if the counter wraps.
    --
    -- The model window (`windowFrom`, `windowTo`) keeps its own generations and still
    -- keys the catch-up drain below — the two identities answer
    -- different questions and are intentionally independent.  A commit
    -- that opened two model rounds (the retype's destroyed + installed
    -- ASID) still publishes both rounds' operands together and waits
    -- once, now under this single hardware generation.
    let roundGen ← Concurrency.shootdownAllocateRoundGeneration
    -- WS-SM SM7.B (debt (1)) + SM7.F.3: publish the round's exact operands
    -- AND its generation into the per-descriptor mailbox BEFORE firing the
    -- SGIs, so each target's handler latches the generation, retires just
    -- these operands locally (matching the Lean
    -- `handleTlbShootdownReqOnCore` per-descriptor effect) rather than a
    -- blanket `vmalle1`, and acknowledges exactly that generation.  The
    -- `dsb ish` in `sendSgiToCore` (SM1.F.8) orders this publish before any
    -- target can take the SGI.  There is no ack reset to race — see the
    -- header.
    publishShootdownOps collapsed roundGen
    -- One CORE_IRQ_READY snapshot per round (the IRQ-serviceable set,
    -- not the CORE_READY release handshake — PR #839 review P1;
    -- bring-up never overlaps a round per the SM7.A P1 contract, so the
    -- snapshot is stable).
    let onlineMask ← Concurrency.shootdownOnlineMask
    for c in Architecture.shootdownTargets execCore do
      if Concurrency.coreOnlineInMask onlineMask c then
        Concurrency.sendSgiToCore c .tlbShootdownReq
    for op in collapsed do
      Architecture.tlbiForSharing shootdownSharingDomain op
    -- PR #854 review: the wait is driven by **this round's** `onlineMask`,
    -- the same snapshot the SGI loop targeted, not by a fresh
    -- `CORE_IRQ_READY` read on the Rust side.  A secondary that publishes
    -- IRQ-readiness between the two reads would otherwise be absent from the
    -- SGI loop (never poked) yet present in the wait (required to
    -- acknowledge), so the round could only time out — and
    -- `bring_up_secondaries_inner` returns after its `CPU_ON` calls without
    -- waiting for secondaries to publish, so that window is reachable during
    -- ordinary boot.  Harmless while the timeout was fail-open; since
    -- v0.32.117 it halts the core, which is what makes carrying the snapshot
    -- load-bearing rather than tidy.
    let acked ← Concurrency.shootdownWaitAllAcked roundGen execCore onlineMask
      Architecture.shootdownWaitTimeoutTicks
    if !acked then
      -- The round lock is deliberately **not** released here.  A target
      -- never certified its invalidation, so every other core's round must
      -- block rather than proceed against a TLB this one could not clean:
      -- holding the lock quarantines the subsystem, and `haltFailClosed`
      -- broadcasts `haltAll` before parking so the cores that would have
      -- waited on it stop too.  Releasing first — as this did until the PR
      -- #854 review — let the rest of the machine run on with the stale
      -- translation the barrier exists to prevent.
      haltFailClosed "WS-SM SM7.B.6: TLB shootdown round timed out — a \
        target core is hung or deaf; halting fail-closed (a silently \
        skipped invalidation would be the SMP-C4 stale-TLB hazard)"
    -- WS-SM SM7.C + SM7.F.3: the model catch-up drains each *non-initiator*
    -- target's **own** posted descriptors — those in this commit's round-
    -- generation window — onto that core's per-core `perCoreTlb` view
    -- (`handleTlbShootdownReqOnCorePerCoreInWindow`) AND retires the round's
    -- collapsed operands on the *initiator's* own view
    -- (`drainInitiatorPerCoreView`, via `shootdownCatchUpPerCoreInWindow`).
    -- Keying on the window is the SM7.B v0.32.79 model-fidelity closure: a
    -- concurrently-committed round's freshly-posted descriptors survive for
    -- its own catch-up
    -- (`shootdownCatchUpPerCoreInWindow_preserves_foreign`), so the model
    -- never claims a core clean of an invalidation whose SGI has not fired.
    -- Under round serialisation the window drain IS the whole-queue drain
    -- (`shootdownCatchUpPerCoreInWindow_eq_catchUp`), so nothing about a
    -- single-round commit changes.  The initiator drain is the PR #844 P1 fix:
    -- the `tlbiForSharing` loop above is an inner-shareable broadcast that
    -- reaches the issuing PE too, so the initiator's own per-core view must
    -- retire the operands (`shootdownTargets execCore` explicitly excludes the
    -- initiator).  This makes the mounted per-core TLB model reflect the live
    -- round's real per-descriptor drain on **every** reached core, initiator
    -- included — the operative form of Theorem 3.3.1
    -- (`Architecture.shootdownRoundPerCore_invalidates_perCore`).  It stays
    -- **trace-safe**: the initiator drain is `perCoreTlb`-only (the scalar
    -- `st.tlb` boot-core view was already retired in the dispatch), so the
    -- catch-up's `tlb` / `tlbShootdown` effect is definitionally the SM7.B
    -- single-view target fold's (`shootdownCatchUpPerCore_agrees_singleView`);
    -- only the projection-invisible `perCoreTlb` additionally evolves, so the
    -- golden trace stays byte-identical.  The scalar `st.tlb` remains the
    -- pre-SMP single-view (all-cores-conflated) model; `perCoreTlb` is the
    -- per-core refinement.
    -- WS-ZA ZA5.4: the catch-up keeps the round's operand list as the state's
    -- operand spare, so the next commit's seam hands its operand over in
    -- this cell (`Architecture.stashShootdownOps`, the state itself).
    Platform.FFI.modifyGetKernelState (fun st =>
      ((), Architecture.stashShootdownOps
        (Architecture.shootdownCatchUpPerCoreInWindow st execCore collapsed
          windowFrom windowTo) ops))
    -- PR #854 review: the release is **after** the catch-up commit, so the
    -- lock brackets every access `shootdownRoundLock_release_acquire` names
    -- as `e_crit` — the operand publication, the posted queues, and the
    -- catch-up commit.  It previously released before the commit, which left
    -- that contract naming an access the bracket did not cover and the
    -- theorem un-instantiable at the catch-up.  Extending costs a bounded
    -- queue drain inside the critical section (`modifyGetKernelState` is a
    -- plain `IO.Ref` update, so there is no lock to invert against), well
    -- within `shootdownRoundLockAcquireFuel`.
    --
    -- What that bracket does NOT buy: `SHOOTDOWN_ROUND_LOCK` serialises
    -- *rounds* against each other, and nothing else.  An ordinary syscall
    -- commit on another core takes no round lock, so it can interleave with
    -- this read-modify-write and lose one of the two transitions entirely
    -- (`Platform.FFI.modifyGetKernelState`).  That would defeat
    -- `shootdownCatchUpPerCoreInWindow_preserves_foreign` at runtime — the
    -- theorem says the *pure function* preserves a concurrent round's
    -- descriptors, which is only worth having once kernel entry is
    -- serialised.  Owed by SM5.I; unreachable today (SMP off by default —
    -- enforced by `CmdlineConfig::default`, which returned `true` until
    -- v0.32.136 — and no bootable image before SM10.1).
    Concurrency.shootdownRoundLockRelease

-- **v0.36.39**: `completeIcacheMaintenance` and its three equations moved to
-- `Platform.FFI`, beside `completePhysicalWrites`, because every state-committing
-- entry drains the instruction-cache ledger now, and the timer, reschedule and
-- fault entries cannot reach this module.

-- **WS-BP BP7.8**: `completePhysicalWrites` and its two equations moved to
-- `Platform.FFI`, beside `physicalWriteApply`, because the fault entries drain the
-- same ledger now (a fault message's words past the fourth are user-word stores)
-- and `FaultEntry` cannot reach this module.

/-- **WS-SM SM7.B** (structural marker): a commit that posted no
shootdown round runs no round — no lock traffic, no reset, no
SGIs, no TLBIs, no wait.  This is the non-shootdown-syscall inertness
of the runtime bracket at the definition level (the state-diff half is
`shootdownPostedTargets_nil_of_eq`); the trace fixture's
byte-identity across the SM7.B landing rests on it. -/
theorem completeShootdownRounds_nil
    (ops : List Architecture.TlbInvalidation) (windowFrom windowTo : Nat)
    (execCore : Concurrency.CoreId) :
    completeShootdownRounds [] ops windowFrom windowTo execCore = pure () := rfl

/-- **WS-LS LS2.4: the syscall seam's bracket.**

The footprint is the entry's own decode (`declaredUnifiedLockSetForAbiEntry`,
resolved at the step's pre-state), the step is `syscallDispatchCrossCoreStep`
over the context the caller trapped with, and the proof field is
`syscallDispatchCrossCoreStep_coversWrites` (WS-LS LS2.3) under the seam's
pre-state invariant — so the record cannot be built for a footprint the step
writes outside of.  The entry runs `BracketSpec.run`, which is the step and
nothing else: no footprint is resolved, acquired, re-resolved or unwound on
the executed path.  The growing and shrinking phases exist on the ghost table
(`BracketSpec.runGhost`) alone, and `runGhost_kernel` says the executed path
is the kernel projection of the proven one.

The three arms of the word-level bracket this replaces (WS-RR RR7.12:
undeclared / committed / refused, with `syscallBracketRefusalResult` on the
third) are gone with the lock words they wrote.  The refusal arm has no
counterpart: under the entry lock the ghost table starts and ends all-free
(`BracketSpec.runGhost_locks_of_unheld`), so the guard a refusal answered
holds by construction (`BracketSpec.guard_of_unheld`), and a syscall whose
footprint is undeclared runs the same step as one whose footprint is — the
footprint is a proof obligation, not a runtime branch.

`execCore` is the core the syscall executes on.  `trapped` is the context the
caller trapped with, whole (`v0.36.47` audit): the step reads the syscall
number (`x7`, `InFlightContext.syscallId`; WS-ZA ZA6.27), the six message
registers, the reply register (`x6`) and the fault window (`pc`, `pstate`, `sp`,
`x30`) off it here, so no word the HAL passes beside the frame can disagree
with the frame the entry saves, so the closure the entry hands
`Platform.FFI.modifyGetKernelState` captures one object rather than eleven
boxed `UInt64`s.  It is the core's in-flight object (WS-CV CV3.1), read here
and never kept: the state receives its words through the save's copy.  Inlined, with `BracketSpec.run`, so the executed path is the
step's own application and the record is never built at runtime. -/
@[inline] def syscallDispatchBracket (ctx : LabelingContext) (execCore : CoreId)
    (trapped : Architecture.InFlightContext) :
    BracketSpec (Architecture.SyscallOutcome × PerCoreFlags × List CoreId ×
      List Architecture.TlbInvalidation × (Nat × Nat) ×
      List Architecture.ICacheInvalidation × Architecture.PhysicalWriteLedger ×
      Architecture.RestoreTarget × Option SeLe4n.ThreadId) where
  declared := declaredUnifiedLockSetForAbiEntry ctx execCore trapped.syscallId
    trapped.x0 trapped.x1 trapped.x2 trapped.x3 trapped.x4 trapped.x5 trapped.x6
  step := syscallDispatchCrossCoreStep ctx execCore trapped.syscallId
    trapped.x0 trapped.x1 trapped.x2 trapped.x3 trapped.x4 trapped.x5
    trapped.x6 trapped.pc trapped.pstate trapped.sp trapped.x30
  inv := fun st => st.objects.invExt ∧ queueHeadBlockedConsistent st
  covers := fun st S hInv hS =>
    syscallDispatchCrossCoreStep_coversWrites ctx execCore trapped.syscallId
      trapped.x0 trapped.x1 trapped.x2 trapped.x3 trapped.x4 trapped.x5
      trapped.x6 trapped.pc trapped.pstate trapped.sp trapped.x30 st S hInv hS

/-- The step the seam commits: the syscall bracket, run.  Kept under the name
the entry, its definitional marker and the suites call. -/
@[inline] def syscallDispatchCrossCoreBracketedStep (ctx : LabelingContext)
    (execCore : CoreId) (trapped : Architecture.InFlightContext)
    (st : SystemState) :
    (Architecture.SyscallOutcome × PerCoreFlags × List CoreId ×
      List Architecture.TlbInvalidation × (Nat × Nat) ×
      List Architecture.ICacheInvalidation × Architecture.PhysicalWriteLedger ×
      Architecture.RestoreTarget × Option SeLe4n.ThreadId) × SystemState :=
  (syscallDispatchBracket ctx execCore trapped).run st

/-- **WS-LS LS2.4**: what the syscall entry executes is the verified step —
`rfl`, because `BracketSpec.run` is the step.  This equation holding on every
pre-state, declared footprint or not, is what subsumes the old bracket's
`_undeclared` fallback and `_refused` negative: there is no arm on which the
seam commits anything but the step. -/
theorem syscallDispatchCrossCoreBracketedStep_run (ctx : LabelingContext)
    (execCore : CoreId) (trapped : Architecture.InFlightContext)
    (st : SystemState) :
    syscallDispatchCrossCoreBracketedStep ctx execCore trapped st
      = syscallDispatchCrossCoreStep ctx execCore trapped.syscallId
          trapped.x0 trapped.x1 trapped.x2 trapped.x3 trapped.x4 trapped.x5
          trapped.x6 trapped.pc trapped.pstate trapped.sp trapped.x30 st := rfl

/-- WS-ZA ZA4: **the bracketed step with its outcome as the boundary's words**
(`Architecture.SyscallOutcome.words`): the outcome's tag and mailbox frame in
its place, the rest of the result the step's.  It is the step by definition;
compiled, it is `syscallDispatchCrossCoreStepWords`, where no outcome is built
(`syscallDispatchCrossCoreBracketedStepWords_eq_impl`), so a value-returning
syscall hands the boundary its words without a frame or an outcome. -/
noncomputable def syscallDispatchCrossCoreBracketedStepWords (ctx : LabelingContext)
    (execCore : CoreId) (trapped : Architecture.InFlightContext)
    (st : SystemState) :
    (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
      PerCoreFlags × List CoreId ×
      List Architecture.TlbInvalidation × (Nat × Nat) ×
      List Architecture.ICacheInvalidation × Architecture.PhysicalWriteLedger ×
      Architecture.RestoreTarget × Nat) × SystemState :=
  let r := syscallDispatchCrossCoreBracketedStep ctx execCore trapped st
  ((r.1.1.words.1, r.1.1.words.2.1, r.1.1.words.2.2.1, r.1.1.words.2.2.2.1,
    r.1.1.words.2.2.2.2.1, r.1.1.words.2.2.2.2.2.1, r.1.1.words.2.2.2.2.2.2,
    currentAsCode r.1.2), r.2)

/-- WS-ZA ZA4: the compiled `syscallDispatchCrossCoreBracketedStepWords`. -/
@[inline] def syscallDispatchCrossCoreBracketedStepWordsImpl (ctx : LabelingContext)
    (execCore : CoreId) (trapped : Architecture.InFlightContext)
    (st : SystemState) :
    (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
      PerCoreFlags × List CoreId ×
      List Architecture.TlbInvalidation × (Nat × Nat) ×
      List Architecture.ICacheInvalidation × Architecture.PhysicalWriteLedger ×
      Architecture.RestoreTarget × Nat) × SystemState :=
  syscallDispatchCrossCoreStepWords ctx execCore trapped.syscallId
    trapped.x0 trapped.x1 trapped.x2 trapped.x3 trapped.x4 trapped.x5
    trapped.x6 trapped.pc trapped.pstate trapped.sp trapped.x30 st

@[csimp] theorem syscallDispatchCrossCoreBracketedStepWords_eq_impl :
    @syscallDispatchCrossCoreBracketedStepWords =
      @syscallDispatchCrossCoreBracketedStepWordsImpl := by
  funext ctx execCore trapped st
  unfold syscallDispatchCrossCoreBracketedStepWords syscallDispatchCrossCoreBracketedStepWordsImpl
  rw [syscallDispatchCrossCoreStepWords_eq, syscallDispatchCrossCoreBracketedStep_run]

/-- WS-ZA ZA5.2: `receiveRendezvousSender?` as a match on the endpoint, the
form the entry's capture reads in place (`rendezvousSenderCode`). -/
theorem receiveRendezvousSender?_eq_endpoint (st : SystemState) (endpointId : SeLe4n.ObjId) :
    receiveRendezvousSender? st endpointId =
      match st.getEndpoint? endpointId with
      | some ep => ep.sendQ.head
      | none => none := by
  unfold receiveRendezvousSender?
  cases st.getEndpoint? endpointId <;> rfl

/-- **WS-ZA ZA5.2: the sender a receive takes**, as a thread code (`0` for
none, `k + 1` for thread `k`).  A receive or reply-receive that meets a blocked
sender decodes that sender's saved frame at the rendezvous
(`blockedSenderDecode`), its overflow registers read from the sender's IPC
buffer, as seL4 reads them at the rendezvous.  The model's memory holds no
thread's writes, so those words must be read from RAM by this entry, beside the
caller's own: the sender at the head of the send queue of the endpoint the
caller's capability names (`receiveRendezvousSender?`, the thread the receive
dequeues and its lock footprint declares).  The resolution is the operand's
(`lookupSlotK`, as `dispatchOperandCheckedR` resolves it), on the
state the step runs on; a capability that does not resolve or names no
endpoint with a sender names none, and one the step then refuses only reads
words the step never uses.  A code, so the entry builds no `Option`. -/
@[inline] def rendezvousSenderCode (st : SystemState) (tid : SeLe4n.ThreadId)
    (opCode : UInt32) (capWord : UInt64) : Nat :=
  if opCode.toNat = SyscallId.receive.toNat ∨ opCode.toNat = SyscallId.replyRecv.toNat then
    match st.getTcb? tid with
    | some tcb =>
      lookupSlotK tcb (SeLe4n.CPtr.ofWord capWord) st
        (fun _ _ _ _ => 0)
        (fun cnode slot =>
          match SystemState.lookupSlotCap st { cnode := cnode, slot := slot } with
          | some cap =>
            match cap.target with
            | .object epId =>
              -- `receiveRendezvousSender?` read in place
              -- (`receiveRendezvousSender?_eq_endpoint`): its lookup's
              -- `some` is never built.
              match st.getEndpoint? epId with
              | some ep =>
                match ep.sendQ.head with
                | some sender => sender.toNat + 1
                | none => 0
              | none => 0
            | _ => 0
          | none => 0)
    | none => 0
  else 0

/-- **The thread whose receive path a capability transfer reads** (seL4's
`getReceiveSlots` on the receiver's IPC buffer), as a code (`tid + 1`, 0 for
none): the caller itself on a receive or a reply-receive, on a send or a call
the head of the receive queue of the endpoint the invoked capability names
(resolved as `rendezvousSenderCode` resolves it), and on a reply the caller the
invoked reply capability answers (`replyAnsweredCaller?`, the receiver of
seL4's `doReplyTransfer` capability transfer).  A thread the step then takes no
capability for only has three words read that the step never uses. -/
@[inline] def transferReceiverCode (st : SystemState) (tid : SeLe4n.ThreadId)
    (opCode : UInt32) (capWord : UInt64) : Nat :=
  if opCode.toNat = SyscallId.receive.toNat ∨ opCode.toNat = SyscallId.replyRecv.toNat then
    tid.toNat + 1
  else if opCode.toNat = SyscallId.send.toNat ∨ opCode.toNat = SyscallId.call.toNat then
    match st.getTcb? tid with
    | some tcb =>
      lookupSlotK tcb (SeLe4n.CPtr.ofWord capWord) st
        (fun _ _ _ _ => 0)
        (fun cnode slot =>
          match SystemState.lookupSlotCap st { cnode := cnode, slot := slot } with
          | some cap =>
            match cap.target with
            | .object epId =>
              match st.getEndpoint? epId with
              | some ep =>
                match ep.receiveQ.head with
                | some r => r.toNat + 1
                | none => 0
              | none => 0
            | _ => 0
          | none => 0)
    | none => 0
  else if opCode.toNat = SyscallId.reply.toNat then
    match st.getTcb? tid with
    | some tcb =>
      lookupSlotK tcb (SeLe4n.CPtr.ofWord capWord) st
        (fun _ _ _ _ => 0)
        (fun cnode slot =>
          match SystemState.lookupSlotCap st { cnode := cnode, slot := slot } with
          | some cap =>
            match cap.target with
            | .replyCap rid =>
              match replyAnsweredCaller? st rid with
              | some c => c.toNat + 1
              | none => 0
            | _ => 0
          | none => 0)
    | none => 0
  else 0

/-- **The second thread whose receive path a reply-receive's transfers read**:
on a reply-receive, the caller the reply capability in the reply register
(`x6`, seL4-MCS `replyRegister`; the decode's `replyCPtr`) answers (`replyAnsweredCaller?`, the
receiver of the reply leg's `doReplyTransfer` capability transfer), as a code
(`tid + 1`, 0 for none), resolved as `transferReceiverCode` resolves a reply's.
The reply-receive's other receive path, its receive leg's, is the caller's own
(`transferReceiverCode`).  A thread the step then takes no capability for only
has three words read that the step never uses. -/
@[inline] def replyRecvAnsweredCallerCode (st : SystemState) (tid : SeLe4n.ThreadId)
    (opCode : UInt32) (replyWord : UInt64) : Nat :=
  if opCode.toNat = SyscallId.replyRecv.toNat then
    match st.getTcb? tid with
    | some tcb =>
      lookupSlotK tcb (SeLe4n.CPtr.ofWord replyWord) st
        (fun _ _ _ _ => 0)
        (fun cnode slot =>
          match SystemState.lookupSlotCap st { cnode := cnode, slot := slot } with
          | some cap =>
            match cap.target with
            | .replyCap rid =>
              match replyAnsweredCaller? st rid with
              | some c => c.toNat + 1
              | none => 0
            | _ => 0
          | none => 0)
    | none => 0
  else 0

/-- **The receive-path words read from RAM** (`receiveSlot?` reads them): the
receiver's `receive_cnode`, `receive_index` and `receive_depth`, three adjacent
words of its IPC buffer, so one page (`ipcBufferWords_within_alignment`),
captured into the core's buffer from pair `idx` as one run; the next free pair
is answered.  A receiver whose buffer does not resolve has none read. -/
@[inline] def captureReceivePath (st : SystemState) (rtcb : TCB) (idx : Nat) : BaseIO Nat :=
  match Architecture.IpcBufferRead.ipcBufferWordPAddrIn?
      (Architecture.IpcBufferRead.lookupIPCBuffer true st rtcb)
      Architecture.IpcBufferRead.ipcBufferReceiveCNodeWord with
  | some pa => do
    Platform.FFI.ffiCaptureUserWords idx.toUInt64 pa.toNat.toUInt64 3
    pure (idx + 3)
  | none => pure idx

/-- **The extra-capability addresses read from RAM** (`senderExtraCapAddrs`
reads them): a sender's three `caps_or_badges` words, adjacent in its IPC
buffer, so one page, captured into the core's buffer from pair `idx` as one
run when its message-info word `msgInfo` names an extra capability; the next
free pair is answered.  A sender whose buffer does not resolve has none read. -/
@[inline] def captureSenderCapAddrs (st : SystemState) (stcb : TCB) (msgInfo : UInt64)
    (idx : Nat) : BaseIO Nat :=
  if (msgInfo >>> 7) &&& 0x3 == 0 then pure idx else
  match Architecture.IpcBufferRead.ipcBufferWordPAddrIn?
      (Architecture.IpcBufferRead.lookupIPCBuffer false st stcb)
      (Architecture.IpcBufferRead.ipcBufferCapsOrBadgesWord 0) with
  | some pa => do
    Platform.FFI.ffiCaptureUserWords idx.toUInt64 pa.toNat.toUInt64 SeLe4n.Model.maxExtraCaps.toUInt64
    pure (idx + SeLe4n.Model.maxExtraCaps)
  | none => pure idx

/-- **WS-ZA ZA5.2: the overflow words a receive reads from the sender it takes**
(`rendezvousSenderCode`): that sender's slots, cut to the length in its saved
message info.  The entry's capture reads exactly these (its second
`captureOverflowRuns`); this list states them for the host suites. -/
def rendezvousSenderOverflowAddrs (st : SystemState) (tid : SeLe4n.ThreadId)
    (opCode : UInt32) (capWord : UInt64) : List SeLe4n.PAddr :=
  match rendezvousSenderCode st tid opCode capWord with
  | 0 => []
  | k + 1 =>
    match st.getTcb? ⟨k⟩ with
    | some stcb =>
      Architecture.IpcBufferRead.callerOverflowAddrs st ⟨k⟩
        (readRegWord stcb.registerContext SeLe4n.arm64DefaultLayout.msgInfoReg)
    | none => []

/-- **WS-BP BP7.8 (batched at the `v0.36.47` audit; into the core's buffer at
WS-ZA ZA5.2): read a thread's overflow slots from RAM**, run by run, into the
executing core's entry-word buffer from pair `idx`, answering the next free
pair.  The recursion is `IpcBufferRead.overflowRunsFrom`'s, step for step —
the same `nextResolvedSlot` and `runExtent`, the same `fuel` — with each run
handed to the HAL (`ffiCaptureUserWords`) where that one conses it onto a list,
so the runs read are the runs `expandRuns_overflowRuns` proves are the slots
the decode reads, and `overflowRuns_within_page` proves the HAL never refuses.
Every argument and answer is a scalar, so nothing is allocated. -/
def captureOverflowRuns (st : SystemState) (tcb : TCB) (stop : Nat) :
    Nat → Nat → Nat → BaseIO Nat
  | 0, _, idx => pure idx
  | fuel + 1, i, idx =>
    let s := Architecture.IpcBufferRead.nextResolvedSlot st tcb i (stop - i)
    if s < stop then
      match Architecture.IpcBufferRead.ipcBufferSlotPAddr? st tcb s false with
      | some pa => do
        let len := Architecture.IpcBufferRead.runExtent st tcb pa.toNat (s + 1) 1 (stop - (s + 1))
        Platform.FFI.ffiCaptureUserWords idx.toUInt64 pa.toNat.toUInt64 len.toUInt64
        captureOverflowRuns st tcb stop fuel (s + len) (idx + len)
      | none => pure idx
    else pure idx

/-- **WS-BP BP7.8: the sender's message registers past the fourth, read from
RAM.**  The decode reads a syscall's overflow message registers out of the
caller's IPC buffer (`RegisterDecode.decodeSyscallArgsFromState` →
`IpcBufferRead.ipcBufferReadMr`), and it reads them from `machine.memory` —
the model's memory, which holds no thread's writes.  So before this seam the
kernel on hardware decoded a sender's `MR4` onward as whatever the model held
for that frame (zeroes from the carve), never what the thread wrote.

This reads each word the decode will read — the caller's slots
(`IpcBufferRead.callerOverflowAddrs`) and, on a receive that takes a blocked
sender, that sender's (`rendezvousSenderOverflowAddrs`) — the extra-capability
addresses of each (`captureSenderCapAddrs`), and the receive-path words a
capability transfer reads (`transferReceiverCode`, `captureReceivePath`; on a
reply-receive also the answered caller's, `replyRecvAnsweredCallerCode`, whose
reply leg transfers into it; `replyWord` is the reply register, `x6`) from
RAM into the
executing core's entry-word buffer, and answers how many pairs it read; the
atomic step hands the buffer to the state before the decode
(`IpcBufferRead.syncUserWords`) and the committed state drops it
(`IpcBufferRead.clearUserWords`).  The slots are resolved on the state read
here and read on the state the commit closure receives; those are one state,
because the kernel-entry lock serialises every committing entry and nothing
between the two reads writes an address space.  A syscall that asks for no
overflow reads nothing.

**WS-ZA ZA5.2**: the words land in the core's persistent buffer, run by run
(`captureOverflowRuns`), so no address list, run list, batch array or cell per
word is built: the entry allocates nothing for its overflow words. -/
@[inline] def captureEntryWords (execCore : CoreId) (syscallId : UInt32)
    (capWord msgInfo replyWord : UInt64) : BaseIO Nat := do
  let st ← Platform.FFI.getKernelState
  match st.scheduler.currentOnCore execCore with
  | none => pure 0
  | some tid =>
    match st.getTcb? tid with
    | none => pure 0
    | some tcb =>
      -- WS-SX SX7.2: the operation the trapped words select (seL4's
      -- `handleSyscall` then `decodeInvocation` / `handleRecv`), read from the
      -- frame before it is saved, on the state the step runs on; the captures
      -- below are keyed on it, as the step's decode is
      let opCode := (operationCodeOfWords st tcb (Syscall.wordOfNumber syscallId) capWord
        msgInfo).toUInt32
      let stop := Architecture.IpcBufferRead.overflowStop msgInfo
      let n0 ← captureOverflowRuns st tcb stop stop 0 0
      let n1 ← captureSenderCapAddrs st tcb msgInfo n0
      let n ← match rendezvousSenderCode st tid opCode capWord with
        | 0 => pure n1
        | k + 1 =>
          match st.getTcb? ⟨k⟩ with
          | some stcb =>
            let sInfo := readRegWord stcb.registerContext SeLe4n.arm64DefaultLayout.msgInfoReg
            let sstop := Architecture.IpcBufferRead.overflowStop sInfo
            let n2 ← captureOverflowRuns st stcb sstop sstop 0 n1
            captureSenderCapAddrs st stcb sInfo n2
          | none => pure n1
      let n3 ← match transferReceiverCode st tid opCode capWord with
        | 0 => pure n
        | k + 1 =>
          match st.getTcb? ⟨k⟩ with
          | some rtcb => captureReceivePath st rtcb n
          | none => pure n
      -- A reply-receive's reply leg transfers into the caller it answers: that
      -- caller's receive path, the entry's second.
      match replyRecvAnsweredCallerCode st tid opCode replyWord with
      | 0 => pure n3
      | k + 1 =>
        match st.getTcb? ⟨k⟩ with
        | some rtcb => captureReceivePath st rtcb n3
        | none => pure n3

/-- **The context the syscall entry dispatches on, or the outcome it answers
without one.**  An `SVC` handler always publishes its frame before it
dispatches (`rust/sele4n-hal/src/trap.rs`), so an entry the HAL hands no context
is a kernel defect, and the answer is to fail closed: `.faulted` with no state
read, no state committed and no restore staged, on which the trap layer halts
the PE (`halt_after_delivered_syscall_fault`).

The entry reads the syscall's number and arguments from this frame alone (WS-ZA
ZA6.27), so it admits only a frame the HAL can dispatch: one taken from EL0
(`InFlightContext.fromEl0`; the HAL halts every kernel-origin exception before
it routes one, `halt_if_kernel_origin`) whose `x7` is a `u32`
(`InFlightContext.syscallNumberFits`; the HAL routes every other word to the
unknown-syscall entry with the full word).  Any other frame is the same kernel
defect and fails closed the same way.  An admitted frame is then saved whole
into the caller's context, so the words the dispatch's argument spill writes
are the words already there (`syscallEntrySpill_getTcb?`).

Pure, so the host suite runs the arms no hardware path reaches
(`tests/SyscallDispatchSuite.lean`).  Inlined, so the entry's match on its
answer is a match on the HAL's `Option` and two field tests, and no `Except` is
built (WS-CV CV3.1: the HAL's `some` is persistent, so its cell cannot be
reused for one). -/
@[inline] def syscallEntryContextOrFaulted :
    Option Architecture.InFlightContext → Except UInt64 Architecture.InFlightContext
  | some trapped =>
    if trapped.fromEl0 && trapped.syscallNumberFits then .ok trapped
    else .error Architecture.SyscallOutcome.faulted.tagWord
  | none => .error Architecture.SyscallOutcome.faulted.tagWord

/-- **What the entry admits**: the HAL's frame, taken from EL0, with a `u32` in
`x7`. -/
theorem syscallEntryContextOrFaulted_ok {frame : Option Architecture.InFlightContext}
    {trapped : Architecture.InFlightContext}
    (h : syscallEntryContextOrFaulted frame = .ok trapped) :
    frame = some trapped ∧ trapped.fromEl0 = true ∧ trapped.syscallNumberFits = true := by
  cases frame with
  | none => cases h
  | some ic =>
    simp only [syscallEntryContextOrFaulted] at h
    by_cases hA : (ic.fromEl0 && ic.syscallNumberFits) = true
    · rw [if_pos hA] at h
      cases h
      simp only [Bool.and_eq_true] at hA
      exact ⟨rfl, hA.1, hA.2⟩
    · rw [if_neg hA] at h
      cases h

/-- **WS-SM SM6.A**: the cross-core-aware syscall dispatch entry — the live
SGI-dispatch seam.  Reads the deployment labeling context and the executing core
from the hardware (`currentCoreId`), runs the verified
`Platform.FFI.syscallDispatchFromAbi` atomically against the kernel state ref
(`modifyGetKernelState`, committing the post-state), then — *after* the commit —
fires the cross-core `.reschedule` SGIs recovered from the `(pre, post)` diff by
`PriorityInheritance.computeCrossCoreSgis`, then — WS-SM SM7.B — runs the TLB
shootdown round(s) the commit posted (`completeShootdownRounds`, recovered from
the `tlbShootdown` diff; inert for every non-shootdown syscall).

**WS-RA (the return convention)**: the committed outcome's return frame
(`x0`-`x5`, errors as the status label on `x1`) is published into this core's
return-frame mailbox (`ffiSyscallReturnFrame` — the `ShootdownOpMailbox`
pattern, since a scalar export return cannot carry six words), and the export's
scalar return is the **outcome tag**: `0` = the mailbox frame is the caller's
return, `1` = the caller blocked and no frame exists for it (RA.C.9; the
staged frame is delivered by the context restore (WS-BP BP7.6)).  The pure dispatch
never takes the `.error` arm (`syscallDispatchFromAbi_total`); the arm is
discharged inertly with an error frame.

**WS-SM SM8.B (PR #861 review round 17): the local half of the reschedule.**
`PriorityInheritance.scheduleLocalSuccessor` runs *inside* the atomic step,
before the diffs are taken, and dispatches a successor when the transition
vacated this core (`localSuccessorNeeded`).  It is the inline dual of
`currentSlotChangeSgis`, which pokes every *remote* core whose `current` slot
changed and excludes the executing core by construction — correctly, since a
core does not interrupt itself, it runs the handler inline.  That inline half
did not exist: every blocking IPC leg cleared the caller's slot and nothing
selected a successor, and the periodic tick provably cannot cover for it
(`timerTickOnCore_cannot_dispatch_vacated_core`).

**Live since WS-BP BP7.6.**  From round 20 until then the dispatch ran behind a
gate on the context-restore seam, because a successor the runtime could not
install into the trap frame would have been attributed the blocked caller's
next syscall, where `currentOnCore = none` fails it *closed*
(`vacatedCore_next_syscall_rejected` below).  The entry now hands the HAL the
context its core resumes (`Platform.FFI.restoreTrapFrame`), so the successor it
dispatches is the thread the hardware runs, and the gate is retired.

Two properties of the placement are load-bearing.  It is **inside** the
`modifyGetKernelState` closure, so the successor is dispatched in the same
atomic step that commits the transition — a second `modifyGetKernelState` would
be a separate read-modify-write another core could interleave with.  And the
SGI, shootdown and I-cache diffs are taken against the **final** state `st''`
rather than the pre-reschedule `st'`, so what the hardware is told to do
describes the state that was actually committed;
`handleRescheduleSgiOnCore` writes the executing core's register bank as well as
its scheduler slots.  Inert (`st'' = st'`) for every syscall that left a thread
running on this core — including every arm of a single-core build. -/
@[export lean_syscall_dispatch_cross_core]
def syscallDispatchCrossCoreEntry : BaseIO UInt64 := do
  let ctx ← Platform.FFI.getKernelLabelingContext
  let execCore ← Concurrency.currentCoreId
  -- **WS-LS LS2.4**: the atomic step is the seam's bracket, run
  -- (`syscallDispatchBracket`): the footprint this entry's own decode declares
  -- covers every write the step makes (`syscallDispatchCrossCoreStep_coversWrites`),
  -- and the executed path is the step and nothing else — the footprint lives on
  -- the ghost lock table, not in a lock word this seam acquires.
  -- **WS-BP BP7.3**: the whole context the caller trapped with is saved into
  -- this core's register bank and the caller's TCB before the step runs, so a
  -- context switch the syscall causes saves every register, not the window.
  -- PR #904 review (`v0.36.41`): on a core a remote deschedule vacated, the
  -- frame goes to the core's resident thread rewound to the `SVC`
  -- (`saveCapturedSyscallFrame`), so the interrupted syscall is re-issued.
  -- The frame is also where the syscall's number and arguments are read,
  -- once: the syscall number (`x7`, WS-ZA ZA6.27, as seL4's `handleSyscall`
  -- reads them from the registers the thread trapped with), the message info
  -- (`x1`), the six message registers, the reply register (`x6`) and the fault
  -- window (`ELR_EL1`, `SPSR_EL1`, `SP_EL0`, `x30`), so the HAL passes no word
  -- beside the frame that could disagree with it.  An `SVC` handler always
  -- publishes its frame before it dispatches, so an entry with none — or with
  -- one the HAL could not have dispatched (not from EL0, or an `x7` that is no
  -- `u32`) — is a kernel defect and fails closed
  -- (`syscallEntryContextOrFaulted`): `.faulted` with no restore staged, on
  -- which the trap layer halts the PE.
  let frame ← Platform.FFI.ffiTrapContext
  let trapped ← match syscallEntryContextOrFaulted frame with
    | .ok trapped => pure trapped
    | .error tag => return tag
  let msgInfo := trapped.x1
  -- **WS-BP BP7.8**: the sender's overflow message registers, read from RAM
  -- into this core's entry-word buffer and handed to the model in the atomic
  -- step, so the decode reads what the thread wrote; the committed state drops
  -- the buffer (WS-ZA ZA5.2).
  let wordCount ← captureEntryWords execCore trapped.syscallId trapped.x0 msgInfo trapped.x6
  let wordBytes ← Platform.FFI.ffiEntryWordBuffer
  -- The kernel heap's free bytes, read as a word before the atomic step and
  -- written into the state right after the words (`withKernelHeapFreeBytes`),
  -- so a retype refuses, before any write, a carve the heap could not hold
  -- (`CarveRequest.heapAdmitted`, seL4's `seL4_NotEnoughMemory`).
  let heapFree ← Platform.FFI.ffiKernelHeapFreeBytes
  -- **WS-ZA ZA3.1**: the restore target's parts are read off the committed
  -- state inside the atomic step (`syscallDispatchCrossCoreStep_restoreTarget`:
  -- the target the step reports is that state's), so what crosses the commit
  -- is words and the thread's own register file, never a target record.
  -- **WS-ZA ZA4**: the outcome crosses the same way, as its tag and its
  -- mailbox frame's words (`syscallDispatchCrossCoreBracketedStepWords`), so
  -- a value-returning syscall builds neither its outcome nor its frame.
  let ((tag, w0, w1, w2, w3, w4, w5, rest), restoreKind, restoreContext, restoreTableBase,
      restoreAsid, committedCodes) ←
    Platform.FFI.modifyGetKernelState fun st =>
      let r := syscallDispatchCrossCoreBracketedStepWords ctx execCore trapped
        (SeLe4n.Model.SystemState.withKernelHeapFreeBytes
          (Architecture.IpcBufferRead.syncUserWords
            (Architecture.saveCapturedSyscallFrame st execCore frame) wordBytes wordCount)
          heapFree.toNat)
      let post := Architecture.IpcBufferRead.clearUserWords r.2
      ((r.1, Architecture.restoreCommitKindOnCore post execCore,
          Architecture.restoreContextOnCore post execCore,
          Architecture.restoreTableBaseOnCore post execCore,
          Architecture.restoreAsidOnCore post execCore, post.scheduler.currentCode), post)
  -- WS-RA (plan §3.3): publish the return frame into this core's mailbox
  -- immediately after the commit — `dispatch_svc` reads it back inside the
  -- same `with_kernel_entry` critical section.  A `blocks` outcome publishes
  -- the zero frame, which the Rust side never reads (the tag below says no
  -- frame exists for the caller — RA.C.9).
  Platform.FFI.ffiSyscallReturnFrame w0 w1 w2 w3 w4 w5
  -- **WS-BP BP7.2**: make physical memory agree with the committed address
  -- spaces — the descriptor stores, page zeroings and ASID invalidations the
  -- transition recorded, read and cleared in the atomic step above.  First,
  -- before any core is poked and before the shootdown round: a remote core
  -- must not refill its TLB from a descriptor the model has already cleared,
  -- and a carved page must be zero before anything can name it.
  Platform.FFI.completePhysicalWrites rest.2.2.2.2.2.1
  Concurrency.fireRaisedReschedules rest.1
  -- The remote-core stall (seL4's `remoteTCBStall`): a core this commit took a
  -- thread off — a final delete's finalisation or a suspend of a thread it was
  -- running — has left that thread before the syscall returns, checked for
  -- every other core against the committed state's current threads; its save
  -- epoch is sampled here, and the exit gate waits for its save outside the
  -- lock (WS-ZA ZA6.11), so this entry stays one atomic transition.
  Concurrency.stallChangedCores committedCodes execCore
  -- WS-SM SM7.B: run the shootdown round(s) this commit posted (inert
  -- when the syscall touched no pending-shootdown queue).
  completeShootdownRounds rest.2.1 rest.2.2.1 rest.2.2.2.1.1
    rest.2.2.2.1.2 execCore
  -- WS-SM SM7.D.1: emit the instruction-cache maintenance this commit
  -- recorded.  Ordered *after* the shootdown round so the translations are
  -- already retired everywhere when the instruction lines fetched through them
  -- are dropped.  The operand is the model's own — the ledger was read and
  -- cleared in the atomic step above, so it is emitted exactly once and never
  -- stranded into the next syscall.  Inert when nothing was owed.
  Platform.FFI.completeIcacheMaintenance rest.2.2.2.2.1
  -- **WS-BP BP7.9**: a thread whose FP/SIMD values this core holds and which
  -- the committed state no longer runs here has them saved into its TCB first.
  Concurrency.releaseSwitchedFpOwnerOnCore execCore
  -- **WS-BP BP7.4**: install what the committed state runs on this core — the
  -- current thread's saved context and translation, or the idle wait loop —
  -- into the in-flight trap frame, last, after every memory and TLB effect the
  -- commit owed.
  Platform.FFI.restoreTrapFrameParts restoreKind restoreContext restoreTableBase restoreAsid
  -- **WS-RR RR7.26**: record on the HAL what this commit left running on the
  -- executing core, so `ffi::PER_CPU_CURRENT_THREAD` follows the verified
  -- scheduler rather than lagging it.  The value was read inside the atomic
  -- step above (after `scheduleLocalSuccessor`, so it is the successor
  -- when the syscall vacated the core), and a syscall that left the core
  -- vacated clears the mirror rather than leaving it naming a blocked caller.
  Concurrency.recordCommittedCurrentThreadHw
    (some (execCore, SeLe4n.ThreadId.ofOptCode rest.2.2.2.2.2.2.2))
  -- WS-RA: the export's scalar return is the outcome tag (0 = the mailbox
  -- frame is the caller's return; 1 = the caller blocked, no frame; 2 = the
  -- caller faulted at the seam, no frame — PR #887 review round 5; since WS-BP
  -- BP7.6 the trap layer resumes the context restore staged, and halts only
  -- when none was).
  pure tag

/-- **WS-SM SM6.A** structural marker: `syscallDispatchCrossCoreEntry` unfolds to
the read-context / read-core / commit-dispatch / fire-SGIs / record-current /
return-encoded driver.  Pins the body shape (atomic `modifyGetKernelState` over
`syscallDispatchFromAbi`, then `fireRaisedReschedules` of the flags the step raised,
then the remote-core stall against the committed current slots
(`Concurrency.stallChangedCores`), then — **WS-RR RR7.26** — the HAL current-thread record of the value the same
atomic step read off the committed post-state, and the kernel heap's free bytes
read before the step and written into the state the step is handed) so a
refactor that drops the SGI firing, the state commit, the record or the heap
capacity a retype is checked against breaks this marker at elaboration;
combined with `@[export]` (which the Rust extern resolves against) the seam
cannot regress silently. -/
theorem syscallDispatchCrossCoreEntry_def :
    syscallDispatchCrossCoreEntry =
      (do
        let ctx ← Platform.FFI.getKernelLabelingContext
        let execCore ← Concurrency.currentCoreId
        let frame ← Platform.FFI.ffiTrapContext
        let trapped ← match syscallEntryContextOrFaulted frame with
          | .ok trapped => pure trapped
          | .error tag => return tag
        let msgInfo := trapped.x1
        let wordCount ← captureEntryWords execCore trapped.syscallId trapped.x0 msgInfo trapped.x6
        let wordBytes ← Platform.FFI.ffiEntryWordBuffer
        let heapFree ← Platform.FFI.ffiKernelHeapFreeBytes
        let ((tag, w0, w1, w2, w3, w4, w5, rest), restoreKind, restoreContext,
            restoreTableBase, restoreAsid, committedCodes) ←
          Platform.FFI.modifyGetKernelState fun st =>
            let r := syscallDispatchCrossCoreBracketedStepWords ctx execCore trapped
              (SeLe4n.Model.SystemState.withKernelHeapFreeBytes
                (Architecture.IpcBufferRead.syncUserWords
                  (Architecture.saveCapturedSyscallFrame st execCore frame) wordBytes wordCount)
                heapFree.toNat)
            let post := Architecture.IpcBufferRead.clearUserWords r.2
            ((r.1, Architecture.restoreCommitKindOnCore post execCore,
                Architecture.restoreContextOnCore post execCore,
                Architecture.restoreTableBaseOnCore post execCore,
                Architecture.restoreAsidOnCore post execCore, post.scheduler.currentCode), post)
        Platform.FFI.ffiSyscallReturnFrame w0 w1 w2 w3 w4 w5
        Platform.FFI.completePhysicalWrites rest.2.2.2.2.2.1
        Concurrency.fireRaisedReschedules rest.1
        Concurrency.stallChangedCores committedCodes execCore
        completeShootdownRounds rest.2.1 rest.2.2.1 rest.2.2.2.1.1
          rest.2.2.2.1.2 execCore
        Platform.FFI.completeIcacheMaintenance rest.2.2.2.2.1
        Concurrency.releaseSwitchedFpOwnerOnCore execCore
        Platform.FFI.restoreTrapFrameParts restoreKind restoreContext restoreTableBase
          restoreAsid
        Concurrency.recordCommittedCurrentThreadHw
          (some (execCore, SeLe4n.ThreadId.ofOptCode rest.2.2.2.2.2.2.2))
        pure tag) := rfl

/-- **WS-SM SM8.B** (PR #861 review rounds 39/41): the gating argument's
"rejection, not misattribution" half, as a theorem rather than as prose.

The gate that stood above until WS-BP BP7.6 was justified by a claim about what
happens *next*: a transition that leaves `currentOnCore execCore = none` has the
caller's next syscall **rejected** rather than attributed to some other thread.
That claim was challenged twice on the review — both times asserting the
opposite, that the next syscall silently falls back to `bootCoreId` — so it is
stated here at the entry, over the state the entry commits.  With the dispatch
live it covers a core whose run queue held no successor.

The fallback the challenge describes belonged to a state-scanning
executing-core resolver that IPC-8 (`v0.36.46`) deleted: the core is now
threaded from this entry through the dispatcher, so no arm re-derives it and no
fallback exists anywhere.  Resolution happens first, in
`syscallDispatchFromAbi`, and it has no fallback: no current thread on the issuing core means `.illegalState` with the
state returned unmodified.  A change that gave the entry a fallback core — the
outcome the challenge fears — breaks this theorem. -/
theorem vacatedCore_next_syscall_rejected
    (ctx : LabelingContext) (execCore : CoreId)
    (pre post : SystemState)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (hVacated :
      (PriorityInheritance.scheduleLocalSuccessor pre post execCore).scheduler.currentOnCore
        execCore = none) :
    Platform.FFI.syscallDispatchFromAbi ctx execCore syscallId x0 x1 x2 x3 x4 x5
        x6 elr spsr spEl0 x30
        (PriorityInheritance.scheduleLocalSuccessor pre post execCore)
      = Except.ok (.returns (Architecture.errorFrame .illegalState false),
                   PriorityInheritance.scheduleLocalSuccessor pre post execCore) :=
  Platform.FFI.syscallDispatchFromAbi_illegalState_when_no_current ctx execCore syscallId
    x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 _ hVacated

-- ============================================================================
-- WS-ZA ZA6.27 — the syscall's number and arguments are the saved frame's
-- ============================================================================

/-- **The syscall entry's save puts the frame in its caller's context and its
core's bank**: on a core with a current thread, a frame taken from EL0 becomes
both that thread's saved context and the core's bank (the vacated-core path
writes nothing when a thread is current). -/
theorem saveCapturedSyscallFrame_current_saves (st : SystemState) (c : CoreId)
    (ic : Architecture.InFlightContext) (hEl0 : ic.fromEl0 = true)
    (hInv : st.objects.invExt) (tid : SeLe4n.ThreadId)
    (hCur : st.scheduler.currentOnCore c = some tid) (tcb : TCB)
    (hT : (Architecture.saveCapturedSyscallFrame st c (some ic)).getTcb? tid = some tcb) :
    tcb.registerContext = ic.snapshot ∧
      (Architecture.saveCapturedSyscallFrame st c (some ic)).machine.regsOnCore c =
        ic.snapshot := by
  have hEl0' : Architecture.trapFromEl0 ic.snapshot = true := by
    rw [Architecture.trapFromEl0_snapshot]; exact hEl0
  have hV : Architecture.saveCapturedSyscallFrame st c (some ic) =
      Architecture.saveTrapFrameOnCore st c ic.snapshot :=
    Architecture.saveVacatedFrameOnCore_of_current _ c _ _ tid
      (by rw [Architecture.saveTrapFrameOnCore_scheduler, hCur])
  rw [hV] at hT ⊢
  cases h0 : st.getTcb? tid with
  | none =>
    have hId : Architecture.saveTrapFrameOnCore st c ic.snapshot = st := by
      simp [Architecture.saveTrapFrameOnCore, hEl0', hCur, h0]
    rw [hId, h0] at hT
    cases hT
  | some tcb0 =>
    obtain ⟨hBank, hTcb⟩ :=
      Architecture.saveTrapFrameOnCore_saves st c ic.snapshot tid tcb0 hEl0' hCur h0 hInv
    rw [hTcb] at hT
    cases hT
    exact ⟨rfl, hBank⟩

/-- **The argument spill at the syscall entry writes what the save saved.**  The
dispatch (`Platform.FFI.syscallDispatchFromAbi`) spills the syscall number and
`x0`–`x6` into its caller's saved context (`writeFfiRegistersToTcb`); the entry
hands it the words of the frame it admitted and saved
(`syscallDispatchBracket`), so the spill rewrites the caller's context with the
words it already holds, and every TCB reads back as it did before the spill.
The premises are the entry's own admission and the store's well-formedness: no
word the HAL passes beside the frame is involved, so the saved context and the
bank cannot diverge.  This is seL4's `handleSyscall`, which reads a syscall's
arguments from the registers its thread trapped with. -/
theorem syscallEntrySpill_getTcb? {frame : Option Architecture.InFlightContext}
    {trapped : Architecture.InFlightContext}
    (hAdm : syscallEntryContextOrFaulted frame = .ok trapped)
    (st : SystemState) (e : CoreId) (bytes : ByteArray) (n : Nat)
    (hInv : st.objects.invExt) (tid : SeLe4n.ThreadId)
    (hCur : (Architecture.IpcBufferRead.syncUserWords
        (Architecture.saveCapturedSyscallFrame st e frame) bytes n).scheduler.currentOnCore e = some tid)
    (t : SeLe4n.ThreadId) :
    (Platform.FFI.writeFfiRegistersToTcb (Architecture.IpcBufferRead.syncUserWords
        (Architecture.saveCapturedSyscallFrame st e frame) bytes n) tid
        trapped.syscallId trapped.x0 trapped.x1 trapped.x2 trapped.x3 trapped.x4
        trapped.x5 trapped.x6).getTcb? t =
      (Architecture.IpcBufferRead.syncUserWords
        (Architecture.saveCapturedSyscallFrame st e frame) bytes n).getTcb? t := by
  obtain ⟨rfl, hEl0, hFits⟩ := syscallEntryContextOrFaulted_ok hAdm
  have hSched : (Architecture.saveCapturedSyscallFrame st e (some trapped)).scheduler =
      st.scheduler := by
    show (Architecture.saveVacatedFrameOnCore _ e _ _).scheduler = _
    rw [Architecture.saveVacatedFrameOnCore_scheduler,
      Architecture.saveTrapFrameOnCore_scheduler]
  have hCur' : st.scheduler.currentOnCore e = some tid := by
    simpa [hSched] using hCur
  have hInvS : (Architecture.IpcBufferRead.syncUserWords
        (Architecture.saveCapturedSyscallFrame st e (some trapped)) bytes n).objects.invExt := by
    rw [Architecture.IpcBufferRead.syncUserWords_objects,
      show Architecture.saveCapturedSyscallFrame st e (some trapped) =
          Architecture.saveTrapFrameOnCore st e trapped.snapshot from
        Architecture.saveVacatedFrameOnCore_of_current _ e _ _ tid
          (by rw [Architecture.saveTrapFrameOnCore_scheduler, hCur'])]
    exact Architecture.saveTrapFrameOnCore_preserves_objects_invExt st e _ hInv
  refine Platform.FFI.writeFfiRegistersToTcb_getTcb?_of_held _ tid _ _ _ _ _ _ _ _ hInvS
    (fun tcb hT => ?_) t
  have hT' : (Architecture.saveCapturedSyscallFrame st e (some trapped)).getTcb? tid =
      some tcb := by
    simpa [SystemState.getTcb?] using hT
  obtain ⟨hRf, -⟩ :=
    saveCapturedSyscallFrame_current_saves st e trapped hEl0 hInv tid hCur' tcb hT'
  rw [hRf]
  simp [Platform.FFI.ffiRegistersHeld, Architecture.InFlightContext.snapshot,
    Architecture.InFlightContext.syscallId_toUInt64 trapped hFits]

/-- **…so the spill keeps every core's bank match as it found it**: it writes no
bank and no scheduler state, and every TCB reads back unchanged. -/
theorem syscallEntrySpill_contextMatchesCurrentOnCore_iff
    {frame : Option Architecture.InFlightContext} {trapped : Architecture.InFlightContext}
    (hAdm : syscallEntryContextOrFaulted frame = .ok trapped)
    (st : SystemState) (e : CoreId) (bytes : ByteArray) (n : Nat)
    (hInv : st.objects.invExt) (tid : SeLe4n.ThreadId)
    (hCur : (Architecture.IpcBufferRead.syncUserWords
        (Architecture.saveCapturedSyscallFrame st e frame) bytes n).scheduler.currentOnCore e = some tid)
    (c : CoreId) :
    contextMatchesCurrentOnCore (Platform.FFI.writeFfiRegistersToTcb
        (Architecture.IpcBufferRead.syncUserWords
        (Architecture.saveCapturedSyscallFrame st e frame) bytes n) tid trapped.syscallId trapped.x0 trapped.x1
        trapped.x2 trapped.x3 trapped.x4 trapped.x5 trapped.x6) c ↔
      contextMatchesCurrentOnCore (Architecture.IpcBufferRead.syncUserWords
        (Architecture.saveCapturedSyscallFrame st e frame) bytes n) c := by
  unfold contextMatchesCurrentOnCore
  rw [Platform.FFI.writeFfiRegistersToTcb_scheduler, Platform.FFI.writeFfiRegistersToTcb_machine]
  split
  · rename_i u _
    rw [syscallEntrySpill_getTcb? hAdm st e bytes n hInv tid hCur u]
  · exact Iff.rfl

/-- **The syscall entry's save establishes the executing core's bank match**,
whatever the state held before: the admitted frame is the caller's context and
the core's bank alike. -/
theorem syscallEntrySaved_contextMatchesCurrentOnCore
    {frame : Option Architecture.InFlightContext} {trapped : Architecture.InFlightContext}
    (hAdm : syscallEntryContextOrFaulted frame = .ok trapped)
    (st : SystemState) (e : CoreId) (bytes : ByteArray) (n : Nat)
    (hInv : st.objects.invExt) :
    contextMatchesCurrentOnCore (Architecture.IpcBufferRead.syncUserWords
        (Architecture.saveCapturedSyscallFrame st e frame) bytes n) e := by
  obtain ⟨rfl, hEl0, -⟩ := syscallEntryContextOrFaulted_ok hAdm
  have hSched : (Architecture.saveCapturedSyscallFrame st e (some trapped)).scheduler =
      st.scheduler := by
    show (Architecture.saveVacatedFrameOnCore _ e _ _).scheduler = _
    rw [Architecture.saveVacatedFrameOnCore_scheduler,
      Architecture.saveTrapFrameOnCore_scheduler]
  unfold contextMatchesCurrentOnCore
  split
  · rename_i tid hCur
    have hCur' : st.scheduler.currentOnCore e = some tid := by
      simpa [hSched] using hCur
    split
    · rename_i tcb hT
      have hT' : (Architecture.saveCapturedSyscallFrame st e (some trapped)).getTcb? tid =
          some tcb := by
        simpa [SystemState.getTcb?] using hT
      obtain ⟨hRf, hBank⟩ :=
        saveCapturedSyscallFrame_current_saves st e trapped hEl0 hInv tid hCur' tcb hT'
      have hB : (Architecture.IpcBufferRead.syncUserWords
        (Architecture.saveCapturedSyscallFrame st e (some trapped)) bytes n).machine.regsOnCore e =
          (Architecture.saveCapturedSyscallFrame st e (some trapped)).machine.regsOnCore e := by
        unfold Architecture.IpcBufferRead.syncUserWords
        split <;> rfl
      rw [hB, hBank, hRf]
      exact beq_self_eq_true _
    · trivial
  · trivial

/-- **The bank match on the state the syscall's dispatch decodes**: after the
entry's save and the dispatch's argument spill, the executing core's bank is its
caller's saved context.  The statement the entry-level bank match composes
through the dispatch (WS-ZA ZA6.28); its premises are the entry's admission and
the store's well-formedness, none about a word the HAL passes. -/
theorem syscallEntrySpill_contextMatchesCurrentOnCore
    {frame : Option Architecture.InFlightContext} {trapped : Architecture.InFlightContext}
    (hAdm : syscallEntryContextOrFaulted frame = .ok trapped)
    (st : SystemState) (e : CoreId) (bytes : ByteArray) (n : Nat)
    (hInv : st.objects.invExt) (tid : SeLe4n.ThreadId)
    (hCur : (Architecture.IpcBufferRead.syncUserWords
        (Architecture.saveCapturedSyscallFrame st e frame) bytes n).scheduler.currentOnCore e = some tid) :
    contextMatchesCurrentOnCore (Platform.FFI.writeFfiRegistersToTcb
        (Architecture.IpcBufferRead.syncUserWords
        (Architecture.saveCapturedSyscallFrame st e frame) bytes n) tid trapped.syscallId trapped.x0 trapped.x1
        trapped.x2 trapped.x3 trapped.x4 trapped.x5 trapped.x6) e :=
  (syscallEntrySpill_contextMatchesCurrentOnCore_iff hAdm st e bytes n hInv tid hCur e).mpr
    (syscallEntrySaved_contextMatchesCurrentOnCore hAdm st e bytes n hInv)

-- ============================================================================
-- WS-SM SM9.B.9 — the refusal write does not disturb the runtime seam
-- ============================================================================

/-- WS-SM SM9.B.9: **the cross-core SGIs are unchanged by a refusal write.**

The runtime seam commits the dispatch's post-state and then fires an SGI at each
remote core whose reschedule flag the step raised (KSC-1).  SM9.B adds a field to
that post-state on the error path, and this is the statement that the addition is
invisible to the seam: the refusal write leaves the scheduler, flags included,
alone, so the pokes the runtime sends are exactly the pokes it sent before the
ledger existed.

Stated here rather than at the seam because this is where the two meet — "the
write only touches one field" is a property of `recordSyscallRefusal`, while
"the seam reads only the flags" is a property of the seam, and only their
conjunction says the runtime is unaffected. -/
theorem rescheduleSgisFromFlags_recordSyscallRefusal_eq
    (ctx : LabelingContext) (executingCore : CoreId) (syscallId : UInt32)
    (tid : SeLe4n.ThreadId) (ke : KernelError) (x0 : UInt64)
    (pending : PerCoreFlags) (post : SystemState) :
    rescheduleSgisFromFlags pending
        (Platform.FFI.recordSyscallRefusal ctx executingCore syscallId tid ke x0
          post).scheduler.reschedulePending
      = rescheduleSgisFromFlags pending post.scheduler.reschedulePending := by
  rw [Platform.FFI.recordSyscallRefusal_scheduler_eq]

/-! ### The retype readiness across the entry's register writes

The retype arm reads its carves' freshness off the store's retype readiness
(`SystemState.retypeReady`) on the state the dispatch runs from; an entry reads
it off the state it starts from and carries it across the trap-frame save, the
IPC-buffer words handed to the state, and the ABI argument spill, each of which
writes thread registers alone. -/

/-- The syscall trap-frame save writes thread registers and the core's
registers alone: the retype readiness holds after it. -/
theorem retypeReady_saveCapturedSyscallFrame {st : SystemState} (c : CoreId)
    (frame : Option Architecture.InFlightContext) (R : st.retypeReady) :
    (Architecture.saveCapturedSyscallFrame st c frame).retypeReady := by
  have hT : ∀ (s : SystemState) (rf : SeLe4n.RegisterFile), s.retypeReady →
      (Architecture.saveTrapFrameOnCore s c rf).retypeReady := fun s rf Q => by
    unfold Architecture.saveTrapFrameOnCore
    split
    · split
      next tid _ =>
        split
        · exact (Q.updateTcb tid _).of_tables_eq rfl rfl rfl
        · exact Q
      · exact Q
    · exact Q
  have hV : ∀ (s : SystemState) (rf saved : SeLe4n.RegisterFile), s.retypeReady →
      (Architecture.saveVacatedFrameOnCore s c rf saved).retypeReady := fun s rf saved Q => by
    unfold Architecture.saveVacatedFrameOnCore
    split
    · split
      · split
        · exact Q.updateTcb _ _
        · exact Q
      · exact Q
    · exact Q
  cases frame with
  | none => exact R
  | some ic => exact hV _ _ _ (hT _ _ R)

/-- The entry's IPC-buffer words handed to the state write no object. -/
theorem retypeReady_syncUserWords {st : SystemState} (bytes : ByteArray) (n : Nat)
    (R : st.retypeReady) : (Architecture.IpcBufferRead.syncUserWords st bytes n).retypeReady :=
  R.of_tables_eq (Architecture.IpcBufferRead.syncUserWords_objects _ _ _)
    (by unfold Architecture.IpcBufferRead.syncUserWords; split <;> rfl)
    (by unfold Architecture.IpcBufferRead.syncUserWords; split <;> rfl)
    (by unfold Architecture.IpcBufferRead.syncUserWords; split <;> ghosts_kept)

/-- The ABI argument spill writes one thread's registers alone. -/
theorem retypeReady_writeFfiRegistersToTcb {st : SystemState} (tid : SeLe4n.ThreadId)
    (syscallId : UInt32) (x0 x1 x2 x3 x4 x5 x6 : UInt64) (R : st.retypeReady) :
    (Platform.FFI.writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6).retypeReady := by
  unfold Platform.FFI.writeFfiRegistersToTcb
  exact R.updateTcb _ _

/-- The state the syscall entry's dispatch runs from: the trap-frame save, then
the IPC-buffer words. -/
theorem retypeReady_syscallEntrySynced {st : SystemState} (c : CoreId)
    (frame : Option Architecture.InFlightContext) (bytes : ByteArray) (n : Nat)
    (R : st.retypeReady) :
    (Architecture.IpcBufferRead.syncUserWords
      (Architecture.saveCapturedSyscallFrame st c frame) bytes n).retypeReady :=
  retypeReady_syncUserWords bytes n (retypeReady_saveCapturedSyscallFrame c frame R)

end SeLe4n.Kernel
