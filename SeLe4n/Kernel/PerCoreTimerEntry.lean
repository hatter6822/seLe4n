-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Concurrency.Types
import SeLe4n.Kernel.Concurrency.Runtime
import SeLe4n.Kernel.Scheduler.Operations.PerCoreRunLoop
import SeLe4n.Platform.FFI
import SeLe4n.Kernel.Scheduler.PriorityInheritance.PerCore
import SeLe4n.Kernel.Scheduler.ActivateThread
import SeLe4n.Kernel.SchedLockBracket

/-!
# WS-SM SM5.D.1 / SM5.I — Per-core timer-tick kernel entry

This module provides the Lean-side entry point that the Rust HAL's per-core CNTP
timer ISR (`timer::per_core_timer_tick_isr`, see `rust/sele4n-hal/src/timer.rs`)
calls into on each per-core timer interrupt, after recording the per-core tick and
re-arming the per-core comparator.

## SM5.I — the live per-core scheduler-tick driver

At SM5.D this entry was a `pure ()` placeholder; **SM5.I replaces it with the real
driver**.  On each per-core timer interrupt the entry now:

1. reads the live kernel `SystemState` and, **atomically** (one
   `modifyGetKernelState`), runs the verified
   `Kernel.perCoreTimerTickStepWithClockAdvance` **through the bracket this
   core declares** (WS-RR RR7.39 / WS-LS LS2.2 — `timerTickBracket`, whose
   proof field is the footprint's coverage) — the run-loop step
   (`perCoreTimerTickStep`: fail-closed `coreId` decode composing the
   boot-core-only shared-clock advance `tickClockedState` — the
   single-authority `machine.timer` tick the CBS/timeout due-checks read —
   the `Kernel.timerTickOnCore` transition (SM5.D.4 CBS replenishment,
   SM5.D.5 budget-tick preemption), and the SM5.D.6 `scheduleDomainOnCore`
   domain transition) plus the clock-advance flag, definitionally the
   committed state's `machine.timer` delta — commits the new state, and
   recovers the reschedule flags the step raised (`PerCoreFlags.raised`),
   paired with the clock flag;
2. **advances the HAL's `TICK_COUNT` shadow** (`ffiTimerAdvanceTickCount`)
   iff the bracket committed *and* the flag is set — the commit-coupled shadow clock (PR #880
   follow-up): the shadow moves exactly when the model clock moved, so
   pre-readiness ticks, non-boot cores and out-of-range ids advance neither;
3. **fires** a `.reschedule` SGI at every core whose flag the step raised via
   `Concurrency.fireRaisedReschedules` — the SM5.F dispatch that actually pokes
   the cores' GIC (after the state write is visible, per the SM1.F.8 ordering),
   read off the flags as every other entry's SGIs are (WS-ZA ZA6.2).

The pure decision core is fully verified in
`SeLe4n/Kernel/Scheduler/Operations/PerCoreRunLoop.lean`
(`perCoreTimerTickStep_preserves_objects_invExt`,
`perCoreTimerTickStep_currentThreadValidOnCore`, the out-of-range reduction); this
entry is the thin `BaseIO` shell over it (the SM5.F pattern: verified pure core +
side-effecting shell that is inert on the no-SGI path — a word with no flag
raised fires nothing, `Concurrency.fireRaisedReschedules_eq`).

The read-tick-commit issues as a single `IO.Ref.modifyGet`, which keeps the
recovered SGIs paired with the state they came from without a second read — but
`modifyGet` is a read then a write, not a cross-core atomic, so this is *not* on
its own safe against a concurrent commit on another core (see
`Platform.FFI.modifyGetKernelState`).  **The kernel-entry lock supplies that
exclusion as of SM5.I (v0.32.142)**: `timer::per_core_timer_tick_isr` (reached
from `trap.rs::handle_irq_per_core`'s timer branch) runs this entry inside
`kernel_entry::with_kernel_entry`, so the read-tick-commit is one critical
section against every other kernel entry — the syscall dispatch, the
`.reschedule` SGI receiver and the secondary bring-up reschedule included.  The lock is the SM2 verified `TicketLock` (FIFO,
so a tick cannot be starved by a neighbour's syscall loop), it is acquired
outside `SHOOTDOWN_ROUND_LOCK`, and its spin self-services this core's pending
shootdown obligation so a holder blocked on our acknowledgment cannot deadlock
against us.  Until v0.32.142 this paragraph said the lock was owed, and SMP was
off by default for that reason; with the lock live the default returns to
decision #7's `smp_enabled: true`.

## WS-RR RR7.39 / WS-LS LS2.2 — the declared footprint, as a bracket record

The `LockKey`-level bracket this paragraph used to owe as "the SM3.C
combinator's cross-domain extension (tracked SM5.I closure target)" is
`SeLe4n/Kernel/SchedLockBracket.lean`, and this entry runs it: `timerTickBracket`
declares `timerTickOnCoreCompleteLockSet` at the core the argument decodes to —
resolved from that same decode, so a footprint is declared exactly when there is
a step to bracket — and carries, as its proof field,
`perCoreTimerTickStepWithClockAdvance_coversWrites`: the record cannot be built
for a footprint the step writes outside of.  (RR7.39 also corrected the
footprint itself: its run-queue segment named the boot core where the tick's
target-aware wakes can enqueue on any core.  See
`timerTickOnCoreTimeoutDynamicLockSet`.)

What the entry executes is `BracketSpec.run`, which is the step and nothing
else (`timerTickBracket_run`, `rfl`): since LS2.2 no lock word exists on the
executed path, the growing and shrinking phases live on the ghost lock table
(`BracketSpec.runGhost`), and `runGhost_kernel` says the executed path is the
kernel projection of the proven one.  The refusal arm RR7.39's word-level
bracket carried — a tick that did not run poked nobody — is gone with the
words: under the kernel-entry lock every bracket runs its step held
(`BracketSpec.guard_of_unheld`), so there is no refusal to report and the
`Option` the body used to thread is gone.

## Lean → Rust ABI contract

`@[export lean_per_core_timer_tick]` instructs the Lean compiler to emit a
C-callable wrapper named `lean_per_core_timer_tick` against which the Rust side
resolves `extern "C" { fn lean_per_core_timer_tick(core_id: u64); }` (gated on the
HAL's `hw_target` feature).  The attribute is required so the symbol is linkable.

## Build reachability and FFI-link isolation

Staged via `SeLe4n/Platform/Staged.lean` (added to the staged-module allowlist per
the WS-RC R12.B partition gate).

This driver references the `ffiSendSgi` extern transitively (via
`Concurrency.fireRaisedReschedules`) and the `ffiTimerAdvanceTickCount` extern
directly (the commit-coupled shadow advance), and `@[export]` keeps the symbol
live — so an executable that *linked* this module would demand `ffi_send_sgi`
and `ffi_timer_advance_tick_count` at link time.
The guarantee that no test executable hits that is **link-isolation by
non-import**: no `lake exe` root imports this module.  `Main.lean` reaches only
`SeLe4n` + `MainTraceHarness`; the test suites that exercise the per-core tick
(`SmpTimerSuite`) deliberately import the FFI-free `PerCoreRunLoop` (the verified
`perCoreTimerTickStep`) and **not** this entry.  The only importers are
`Platform/Staged.lean` (a library build anchor, not an exe root, so no link step)
and `PerCoreTimerInventory.lean` (likewise).  The entry's signature +
`perCoreTimerTickEntry_def` body-shape marker are surfaced as tier-3 elaboration
anchors (no exe link).  The real kernel image (a future `[[bin]]` target) *will*
link the HAL, so `ffi_send_sgi` resolves there.
-/

namespace SeLe4n.Kernel

/-- **WS-SM SM5.I**: the per-core timer-tick kernel entry — the live driver.  The
C-callable seam (`@[export lean_per_core_timer_tick]`) the Rust per-core CNTP ISR
(`timer::per_core_timer_tick_isr`) invokes on each per-core timer interrupt.

Atomically runs the verified `perCoreTimerTickStepWithClockAdvance` against the
live kernel state **through the bracket this core declares** (WS-RR RR7.39 /
WS-LS LS2.2: `timerTickBracket`, run as `BracketSpec.run`, which is the step),
advances the HAL's `TICK_COUNT` shadow **iff the step advanced the model
clock** (the flag is definitionally the `machine.timer` delta —
`perCoreTimerTickStepWithClockAdvance_flag_def` — so the shadow cannot drift
from the model on any arm; PR #880 follow-up closing the invocation-coupled
residual), then fires a `.reschedule` SGI at every core whose flag the step
raised, or the residency settle raised (WS-ZA ZA6.10: a resident this core's
entry released, queued on another core, wakes that core —
`PriorityInheritance.pokeReleasedResident`).  See the module docstring. -/
@[export lean_per_core_timer_tick]
def perCoreTimerTickEntry (coreId : UInt64) : BaseIO Unit :=
  -- **WS-ZA ZA6.1**: the raw id is decoded once, here; an id naming no core
  -- enters nothing, as the step commits nothing for it.  Inside the atomic
  -- step the restore target's parts and the core's current thread are read
  -- off the committed state as words (ZA3.1's form), so no target, no
  -- decoded core and no record of the current thread crosses the commit.
  match Concurrency.coreIdOfUInt64? coreId with
  | none => pure ()
  | some c => do
    let frame ← Platform.FFI.ffiTrapContext
    let (raised, advanced, kind, context, tableBase, asid, code, writes, icache) ←
      Platform.FFI.modifyGetKernelState (fun st =>
        let (raisedAndFlag, post) := (timerTickBracket coreId).run
          (Architecture.saveCapturedTrapFrame st c frame)
        let pending := post.scheduler.reschedulePending
        let post := activateThreadOnCore (PriorityInheritance.settleResidencyOnCore post c) c
        ((raisedAndFlag.1.union (pending.raised post.scheduler.reschedulePending),
          raisedAndFlag.2,
          Architecture.restoreCommitKindOnCore post c, Architecture.restoreContextOnCore post c,
          Architecture.restoreTableBaseOnCore post c, Architecture.restoreAsidOnCore post c,
          post.scheduler.currentCode.get c, post.drainedPhysicalWrites,
          post.pendingIcacheMaintenance),
          Architecture.clearIcacheMaintenance (Architecture.clearPhysicalWrites post)))
    Platform.FFI.completePhysicalWrites writes
    if advanced then Platform.FFI.ffiTimerAdvanceTickCount
    Concurrency.fireRaisedReschedules raised
    Platform.FFI.completeIcacheMaintenance icache
    Concurrency.releaseSwitchedFpOwnerOnCore c
    Platform.FFI.restoreTrapFrameParts kind context tableBase asid
    Concurrency.recordCommittedCurrentThreadHw (some (c, SeLe4n.ThreadId.ofOptCode code))

/-- **WS-SM SM5.I** structural marker: `perCoreTimerTickEntry` unfolds to the
bracketed-step-then-shadow-advance-then-fire-SGIs driver.  Pins the entry's body
shape (atomic `modifyGetKernelState` over `(timerTickBracket coreId).run`, the
commit-coupled `ffiTimerAdvanceTickCount` on the step's clock-advance flag,
then `fireRaisedReschedules`) so a refactor that drops the SGI firing, the state
commit, the shadow advance — or, since WS-RR RR7.39, the declared-footprint
bracket — breaks this marker at elaboration; combined with the
`@[export]` attribute (which the Rust `lean_per_core_timer_tick` extern resolves
against) and the `build.rs` Check-5 scanner, the seam cannot regress silently.

**`v0.36.39`**: the step also reads and clears both hardware ledgers — the
physical-write ledger, performed before any SGI fires, and the
instruction-cache ledger, emitted after the SGIs and before the restore.
Every state-committing entry drains both, so no transition the tick reaches
can record work that is skipped or performed late by another core's entry.

**WS-ZA ZA6.1**: the raw id is decoded once, before anything is read, and the
step's result crosses the commit as words: the restore target's parts
(`Platform.FFI.restoreTrapFrameParts_onCore`) and the core's current-thread
code. -/
theorem perCoreTimerTickEntry_def (coreId : UInt64) :
    perCoreTimerTickEntry coreId =
      (match Concurrency.coreIdOfUInt64? coreId with
      | none => pure ()
      | some c => do
        let frame ← Platform.FFI.ffiTrapContext
        let (raised, advanced, kind, context, tableBase, asid, code, writes, icache) ←
          Platform.FFI.modifyGetKernelState (fun st =>
            let (raisedAndFlag, post) := (timerTickBracket coreId).run
              (Architecture.saveCapturedTrapFrame st c frame)
            let pending := post.scheduler.reschedulePending
            let post := activateThreadOnCore (PriorityInheritance.settleResidencyOnCore post c) c
            ((raisedAndFlag.1.union (pending.raised post.scheduler.reschedulePending),
              raisedAndFlag.2,
              Architecture.restoreCommitKindOnCore post c, Architecture.restoreContextOnCore post c,
              Architecture.restoreTableBaseOnCore post c, Architecture.restoreAsidOnCore post c,
              post.scheduler.currentCode.get c, post.drainedPhysicalWrites,
              post.pendingIcacheMaintenance),
              Architecture.clearIcacheMaintenance (Architecture.clearPhysicalWrites post)))
        Platform.FFI.completePhysicalWrites writes
        if advanced then Platform.FFI.ffiTimerAdvanceTickCount
        Concurrency.fireRaisedReschedules raised
        Platform.FFI.completeIcacheMaintenance icache
        Concurrency.releaseSwitchedFpOwnerOnCore c
        Platform.FFI.restoreTrapFrameParts kind context tableBase asid
        Concurrency.recordCommittedCurrentThreadHw (some (c, SeLe4n.ThreadId.ofOptCode code))) :=
  rfl

end SeLe4n.Kernel
