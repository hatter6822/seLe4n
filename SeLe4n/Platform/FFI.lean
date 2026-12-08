-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.API
import SeLe4n.Kernel.RefusalCarryingEntry
import SeLe4n.Kernel.RoutedArms
import SeLe4n.Kernel.Architecture.SyscallReturn
import SeLe4n.Kernel.Lifecycle.Suspend
import SeLe4n.Platform.Boot
import SeLe4n.Platform.Boot.InitialThreads
import SeLe4n.Platform.Boot.RegionMapReservation
import SeLe4n.Platform.RPi5.Contract
import SeLe4n.Kernel.Architecture.TrapFrameSave
import SeLe4n.Kernel.Architecture.ContextRestore
import SeLe4n.Kernel.IPC.CrossCore.FaultInPlace

/-!
# FFI Bridge: Lean Kernel ↔ Rust HAL

WS-RC R2 (closes DEEP-FFI-01/02/03 + DEEP-TEST-03).  After this phase
the Lean kernel's verified syscall entry (`syscallEntryChecked`) and
thread-suspend handler (`suspendThread`) are reachable from the
hardware SVC path.  The module also retains its prior role as the
holder of the `@[extern]` C-bridge declarations consumed by the Rust
HAL.

## Direction of the bridge

Two directions cross the FFI boundary:

1. **Lean → Rust** (most declarations in this file): Lean calls into
   the Rust HAL via `@[extern "ffi_*"]` `opaque` declarations.  Each
   such declaration corresponds to a `#[no_mangle] pub extern "C"`
   function in `rust/sele4n-hal/src/ffi.rs`.  On a hardware build the
   Lean compiler resolves these symbols against `libsele4n_hal.a`; on a
   simulation build (running via `lake env lean --run` or the
   `MainTraceHarness`) these symbols are never invoked because the
   pure-model paths replace them entirely.
2. **Rust → Lean** (the `@[export]` declarations): the Rust HAL needs
   to call back into the verified kernel after handling an exception
   bracket.  Lean emits a C-callable wrapper for each `@[export]`
   declaration; the Rust side declares a matching
   `extern "C" { fn ... }` block.

## Conditional compilation (DEEP-FFI-03)

The two directions are gated identically — by Lean 4's standard
attribute semantics rather than by an in-source preprocessor switch.
Lean does not have a `#ifdef`-style mechanism for excluding
declarations from compilation, so the "gating" is **link-time**:

- On a hardware build the Rust HAL is linked into the Lean output, so
  the `@[extern]` symbols resolve to the corresponding
  `#[no_mangle] pub extern "C"` functions in
  `rust/sele4n-hal/src/{ffi,svc_dispatch}.rs`, and the `@[export]`
  symbols (the syscall entry is `lean_syscall_dispatch_cross_core` in
  `Kernel/SyscallDispatchEntry.lean` — WS-RA removed the vestigial
  `syscall_dispatch_inner`, and WS-RR RR5.17 the `suspend_thread_inner`
  export) are
  reachable from the Rust caller via `extern "C" { fn ... }` blocks.
- On a simulation build (host development, CI smoke/full test runs)
  the Rust HAL is **not** linked.  Test paths consume the pure-model
  Lean kernel directly via `Testing/MainTraceHarness.lean` and the
  per-suite executables; the `@[extern]` bodies are never invoked
  because the simulation path never crosses the FFI boundary, and the
  `@[export]` symbols are emitted into the C output but reachable
  only from a future hardware build (not from the Lean test
  binaries, which never `dlsym` them).

Per WS-RC R12.B the gating is uniformly fail-closed: any path that
reaches an `@[extern]` symbol without the Rust HAL linked would
surface as a missing-symbol link error at build time — the desired
behaviour (no silent stub that pretends to do hardware work).
Symmetrically, an `@[export]` symbol is never invoked from a
simulation build because no Rust HAL is linked to make the upcall.

## Function groups

- **Timer**: Counter read, tick count, reprogram
- **GIC**: IRQ acknowledge, end-of-interrupt, spurious check
- **TLB**: Full flush, per-ASID flush, per-VAddr flush
- **MMIO**: 32/64-bit volatile read/write
- **UART**: Debug character output
- **Interrupts**: Enable/disable interrupt delivery
- **suspendThread reference path** (AN9-D / WS-RC R2.B): the boot-pinned
  `suspendThreadInner`, exported to no C symbol; the live suspend is the
  syscall `.tcbSuspend` arm.
- **Syscall dispatch bridge** (AN9-F / WS-RC R2.B): Rust → Lean SVC
  dispatch routing into the verified `syscallEntryChecked`.

## Kernel-state IO.Ref (WS-RC R2.A)

The hardware SVC path is C-callable and therefore cannot thread
`SystemState` through its argument list the way the Lean simulation
path does.  Instead we keep the live kernel state in an `IO.Ref` that
the boot wrapper initialises and that every `@[export]` body reads on
entry / writes on exit.  Three alternatives were considered and
rejected:

1. **IO.Ref (chosen)** — single mutable cell, sequential SVC semantics
   on hardware (the Rust HAL serialises every SVC entry through
   `with_interrupts_disabled`), no per-syscall FFI overhead.
2. **Thread-local register-decoded snapshot** — rejected because it
   would multiply FFI symbols per syscall (one per register class) and
   force the Rust side to encode a typed-arg struct at every entry.
3. **Pure functional re-construction at every SVC entry** — rejected
   because it would force the Rust side to serialise the entire
   `SystemState` (object store, scheduler, CDT, …) at every SVC entry,
   making syscall cost unbounded in the object-store size.
-/

namespace SeLe4n.Platform.FFI

open SeLe4n
open SeLe4n.Kernel.Concurrency (bootCoreId)
open SeLe4n.Model
open SeLe4n.Kernel
open SeLe4n.Kernel.Lifecycle.Suspend
open SeLe4n.Platform.Boot

/-- WS-RC R2.A: Provide a `Nonempty` witness for `LabelingContext` so an
    `IO.Ref LabelingContext` may be created at module load time via
    `initialize`.  We use `Nonempty` (not `Inhabited`) so the witness
    does NOT propagate as `(default : LabelingContext)` to downstream
    code that imports this module — preventing accidental use of a
    non-deployment labeling context as a "default" in contexts that
    should fail closed instead.

    **WS-RR RR5.3**: the witness is `Kernel.defaultLabelingContext`, a context
    `isInsecureDefaultContext` *rejects*.  It used to be
    `Kernel.testLabelingContext`, chosen because it passed that gate — which is
    the fail-open this phase closes: the witness is the value the labeling
    reference holds before a boot installs one, so choosing an admitted context
    for it meant every checked syscall entry was served under an all-public
    policy until (and unless) a boot overrode it. -/
instance : Nonempty LabelingContext := ⟨Kernel.defaultLabelingContext⟩

-- ============================================================================
-- AG7-A-iii: Timer FFI declarations
-- ============================================================================

/-- Read the ARM Generic Timer physical counter (CNTPCT_EL0).
    Returns the current 64-bit counter value (54 MHz on RPi5).
    Rust: `ffi_timer_read_counter` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_timer_read_counter"]
opaque ffiTimerReadCounter : BaseIO UInt64

/-- Reprogram the timer comparator for the next tick interval — re-arm
    only.  Global tick accounting is single-path and its one site is
    `ffiTimerAdvanceTickCount` (below), driven by the committed run-loop
    step; this seam deliberately cannot increment, so a second
    incrementer cannot reappear (AI1-C / M-26).
    Rust: `ffi_timer_reprogram` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_timer_reprogram"]
opaque ffiTimerReprogram : BaseIO Unit

/-- Get the current tick count (committed model-clock advances since
    boot — see `ffiTimerAdvanceTickCount`).
    Rust: `ffi_timer_get_tick_count` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_timer_get_tick_count"]
opaque ffiTimerGetTickCount : BaseIO UInt64

/-- WS-SM SM5.I (commit-coupled shadow clock — PR #880 follow-up): advance
    the HAL's global tick counter (`TICK_COUNT`) by one.  Called by
    `perCoreTimerTickEntry` **iff** the just-committed run-loop step
    advanced the model clock (`machine.timer` — the boot core's committed
    success arm, `tickClockedState`; the flag is definitionally the clock
    delta, `perCoreTimerTickStepWithClockAdvance_flag_def`), so the HAL
    shadow tracks the model clock exactly on every arm: pre-readiness
    ticks, non-boot cores and fail-closed entries advance neither clock.
    The sole live-path incrementer of `TICK_COUNT` (AI1-C / M-26 single
    path, owner relocated from the boot-core ISR invocation, which counted
    invocations rather than commits); `ffiTimerReprogram` stays
    re-arm-only.  Lock-free on the Rust side (one atomic fetch-add), so
    calling it under the kernel-entry lock violates no ordering rule.
    Rust: `ffi_timer_advance_tick_count` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_timer_advance_tick_count"]
opaque ffiTimerAdvanceTickCount : BaseIO Unit

-- ============================================================================
-- AG7-A-iii: GIC FFI declarations
-- ============================================================================

/-- Acknowledge a pending GIC interrupt (read GICC_IAR).
    Returns the INTID (bits [9:0]).
    Rust: `ffi_gic_acknowledge` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_gic_acknowledge"]
opaque ffiGicAcknowledge : BaseIO UInt32

/-- Signal end-of-interrupt to the GIC (write GICC_EOIR).
    Rust: `ffi_gic_eoi` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_gic_eoi"]
opaque ffiGicEoi : UInt32 → BaseIO Unit

/-- Check if an interrupt ID is spurious (INTID >= 1020).
    Rust: `ffi_gic_is_spurious` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_gic_is_spurious"]
opaque ffiGicIsSpurious : UInt32 → BaseIO Bool

-- ============================================================================
-- AG7-A-iii: TLB FFI declarations
-- ============================================================================

/-- Flush TLB entries by ASID at EL1 (TLBI ASIDE1 + DSB ISH + ISB).
    Rust: `ffi_tlbi_by_asid` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_tlbi_by_asid"]
opaque ffiTlbiByAsid : UInt16 → BaseIO Unit

/-- Flush TLB entries by virtual address + ASID (TLBI VAE1 + DSB ISH + ISB).
    Rust: `ffi_tlbi_by_vaddr` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_tlbi_by_vaddr"]
opaque ffiTlbiByVaddr : UInt16 → UInt64 → BaseIO Unit

-- ============================================================================
-- WS-SM SM1.E.4 — Sharing-domain-routed TLBI dispatcher FFI binding
-- ============================================================================
--
-- The Lean-side typed `Architecture.tlbiForSharing` wrapper encodes
-- a `(SharingDomain, TlbInvalidation)` pair into the (domainTag,
-- opTag, asid, vaddr) tuple expected by the Rust-side
-- `ffi_tlbi_for_sharing` dispatcher.
--
-- **Discriminant encoding** (mirrors `rust/sele4n-hal/src/ffi.rs`):
--
--   domainTag : UInt32   0 = Inner, 1 = Outer
--   opTag     : UInt32   0 = Vmalle1, 1 = Vae1, 2 = Aside1, 3 = Vale1
--   asid      : UInt16   16-bit ASID (RES0 for Vmalle1)
--   vaddr     : UInt64   page-aligned VA (RES0 for Vmalle1, Aside1)
--
-- The encoding is fixed: a future change requires the Rust dispatcher
-- and this declaration to be updated in lockstep, plus the
-- corresponding FFI ABI test in `tests/SmpFoundationsSuite.lean`.

/-- **WS-SM SM1.E.4**: Sharing-domain-routed TLBI dispatcher.
    Routes the (domainTag, opTag, asid, vaddr) tuple to one of the
    eight underlying IS/OS TLBI variants.

    Production callers should use the typed Lean-side wrapper in
    `SeLe4n.Kernel.Architecture` rather than calling this raw FFI
    directly — the typed wrapper exhaustively covers the
    `(SharingDomain, TlbInvalidation)` enumeration and prevents
    encoding errors at the call site.

    Rust: `ffi_tlbi_for_sharing` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_tlbi_for_sharing"]
opaque ffiTlbiForSharing :
    (domainTag : UInt32) → (opTag : UInt32) →
    (asid : UInt16) → (vaddr : UInt64) → BaseIO Unit

-- ============================================================================
-- WS-SM SM1.F.6 — SGI primitive FFI bindings
-- ============================================================================
--
-- The SGI primitives are inter-processor interrupt sends in the GIC's
-- INTID range [0, 16).  The kernel reserves the lowest five slots
-- (per `SeLe4n.Kernel.Concurrency.SgiKind`) for SMP coordination.
--
-- All three send variants emit `dsb ish` BEFORE writing GICD_SGIR per
-- SM1.F.8 / ARM ARM B2.7.5: prior kernel-state writes must be visible
-- on every IS-domain PE before the SGI fires on the receiver.
--
-- Lean callers should use the typed wrappers in a future
-- `SeLe4n.Kernel.Concurrency.Sgi` companion module (post-SM1.F that
-- builds on the `SgiKind` enum at SM0.H); the FFI declarations here
-- are the link-time bridge.

/-- **WS-SM SM1.F.6**: Send an SGI to one or more target CPU
    interfaces by explicit bitmask.

    `targetMask` — 8-bit bitmask of target CPU interfaces (bit i = CPU i).
    On RPi5 only bits 0..3 are meaningful.
    `intid` — SGI INTID (`0..15`).

    Panics on the Rust side if `intid >= 16`.  The Lean caller MUST
    constrain the intid to the SGI range (typically by passing
    `SgiKind.toIntid k |>.val |>.toUInt8` for a kernel-reserved
    SGI, which is structurally `< 16`).

    Rust: `ffi_send_sgi` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_send_sgi"]
opaque ffiSendSgi : (targetMask : UInt8) → (intid : UInt8) → BaseIO Unit

/-- **WS-SM SM1.F.6**: Send an SGI to the calling core only.

    `intid` — SGI INTID (`0..15`).  Useful for deferring work via an
    SGI without disturbing other cores.

    Rust: `ffi_send_sgi_to_self` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_send_sgi_to_self"]
opaque ffiSendSgiToSelf : (intid : UInt8) → BaseIO Unit

/-- **WS-SM SM1.F.6**: Send an SGI to all cores except the caller.

    `intid` — SGI INTID (`0..15`).  Most common SMP-coordination
    pattern: the caller has performed an action whose result every
    other core must observe (TLB shootdown, kernel-state quiesce,
    reschedule trigger).

    Rust: `ffi_send_sgi_to_all_but_self` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_send_sgi_to_all_but_self"]
opaque ffiSendSgiToAllButSelf : (intid : UInt8) → BaseIO Unit

/-- **The remote-core stall's check of one core** (seL4's `remoteTCBStall`).
`committedCode` is the thread code (`0` none, `tid + 1`) the committed state
runs on `core`.  When that is not what `core` last decided to run, the commit
took a thread off it: `core` is asked to reschedule before it next returns to
EL0 and, if it is at EL0 now, poked with the `.reschedule` SGI and waited on
until it has entered the kernel; either way its save epoch is sampled here,
under the lock, and the executing core's exit gate waits outside the lock until
`core` has completed a locked entry since, the entry whose save stage writes
the thread into its TCB (WS-ZA ZA6.11).  The executing core is skipped; a core
that never enters halts the system fail-closed.  Called after a commit, under
the kernel-entry lock, by `Concurrency.stallChangedCores`.

    Rust: `ffi_stall_if_changed` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_stall_if_changed"]
opaque ffiStallIfChanged : (core : UInt64) → (committedCode : UInt64) → BaseIO Unit

-- ============================================================================
-- WS-SM SM7.A.3 — TLB-shootdown acknowledgment-flag FFI bindings
-- ============================================================================
--
-- The link-time bridge to the per-core `SHOOTDOWN_ACK` array
-- (`rust/sele4n-hal/src/shootdown.rs`) — the runtime realisation of the
-- Lean `TlbShootdownState.shootdownAck` vector.  Since SM7.F.3 each
-- slot holds a monotone *acknowledged round generation* rather than a
-- Boolean, so the Lean `ackOnCore c = true` for a round of generation
-- `g` corresponds to the runtime `acked_gen[c] >= g`; an acknowledgment
-- therefore names the round it discharged and a stale one can never
-- satisfy a later round.  Lean callers use the typed `CoreId` wrappers
-- in `SeLe4n/Kernel/Concurrency/Runtime.lean` (`shootdownAckRound` /
-- `shootdownSelfServiceRound`), whose `Fin numCores` typing makes the
-- Rust fail-closed panic arms structurally unreachable
-- (`shootdownAck_ffi_core_in_range`).
-- Release/acquire ordering rationale: shootdown.rs module docs; the
-- SM2.A-level formalisation is SM7.B.4 (`shootdownAck_release_acquire`).

/-- **WS-SM SM7.F.3**: acknowledge round generation `gen` for the given
    core (the target handler's plan §3.2 step 4c, AFTER the round's
    TLBIs retired locally).  Monotone (`fetch_max`) on the Rust side, so
    a stale handler can never lower a core's recorded generation.
    Panics on the Rust side if `coreId ≥ 4`.

    Rust: `ffi_shootdown_ack_round` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_shootdown_ack_round"]
opaque ffiShootdownAckRound : (coreId : UInt64) → (gen : UInt64) → BaseIO Unit

/-- **WS-SM SM7.B.7 + SM7.F.3**: the cooperative round-lock acquire's
    self-service arm — if this core has not yet acknowledged the
    currently published round, flush its own TLB (`TLBI VMALLE1`, local)
    and acknowledge that round.  `1` = it serviced a round.  Combining
    the generation read, the flush and the acknowledgment in one Rust
    call keeps the "latch the generation BEFORE any TLB work" discipline
    in one place; splitting it across the FFI would let a newer round
    publish in between and make the acknowledgment name a round this
    core had not serviced.  Panics on the Rust side if `coreId ≥ 4`.

    Rust: `ffi_shootdown_self_service_round` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_shootdown_self_service_round"]
opaque ffiShootdownSelfServiceRound : (coreId : UInt64) → BaseIO UInt64

@[extern "ffi_shootdown_round_lock_try_acquire"]
opaque ffiShootdownRoundLockTryAcquire : BaseIO UInt64

/-- **WS-SM SM7.F.3** (PR #854 review P1): allocate the next runtime
    shootdown round generation (a `fetch_add` on the Rust counter; fails
    closed on wrap).

    The caller must already hold the round lock — that is what makes the
    allocation order the hardware execution order, which the monotone
    `acked_gen >= gen` wait depends on.

    Rust: `ffi_shootdown_allocate_round_generation` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_shootdown_allocate_round_generation"]
opaque ffiShootdownAllocateRoundGeneration : BaseIO UInt64

/-- **WS-SM SM7.B.7**: release the global shootdown-round lock —
    **only** after the initiator observed `allAcked`.

    There is no other legitimate caller.  On the timeout path the lock
    is deliberately retained **permanently**: a target never certified
    its invalidation, so every other core's round must block rather
    than proceed against a TLB this one could not clean, and holding
    the lock is what quarantines the subsystem.  Releasing it there —
    which this contract permitted until the PR #854 review, and which
    the runtime did until v0.32.130 — reopens the mailbox for the next
    round while the stale translation the barrier exists to prevent is
    still live.

    A caller written to this contract must therefore treat a timeout as
    terminal (`haltFailClosed`), never as a path that unwinds.

    Rust: `ffi_shootdown_round_lock_release` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_shootdown_round_lock_release"]
opaque ffiShootdownRoundLockRelease : BaseIO Unit

/-- **WS-SM SM0.H + SM7.B.6/B.7 (PR #854 review)**: broadcast the
    `haltAll` SGI (INTID 4) to every other PE, then park this one.
    **Never returns.**

    This is the form the fail-closed barriers use.  Parking only the
    calling PE would not be a barrier: the other cores would keep
    running against a TLB this core has just declared it could not
    clean, and the target that never acknowledged can resume with the
    stale translation.  `SgiKind.haltAll` had been reserved since SM0.H
    and documented as "halt all cores" with no handler behind it; the
    Rust side now registers one at boot.

    Rust: `ffi_fatal_halt_all` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_fatal_halt_all"]
opaque ffiFatalHaltAll : BaseIO Unit

/-- **WS-BP BP4.6**: extend the boot identity map over `[base, base + size)` as
    Normal RAM — writable, never executable — and widen the HAL's cacheable
    window to the same extent.  The HAL writes only descriptors its boot tables
    leave invalid, so no break-before-make and no TLB invalidation is needed;
    a range it cannot map (unaligned, inside the kernel's reserved extent, over an
    already-valid entry, or after the boot map is sealed) **halts the system**
    rather than returning, since a kernel that went on would hold memory it
    cannot address.  Called only by `extendBootRamMap`, on the extensions the
    verified map derives (`SeLe4n.Platform.RPi5.bootRamExtensionsOf`).

    Rust: `ffi_extend_boot_ram_map` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_extend_boot_ram_map"]
opaque ffiExtendBootRamMap (base size : UInt64) : BaseIO Unit

/-- **WS-UC UC5**: put the RAM `[coveredBase, coveredBase + coveredSize)` under
    the HAL's region map, the map kept at `mapBase`: one byte per 512-byte
    granule, in RAM the boot map already covers and no untyped covers
    (`Platform.untypedExtentsOf`, `Platform.regionMapBaseOf`).  The HAL checks
    the reservation: whole pages, inside the mapped RAM, clear of the covered
    RAM and of every earlier reservation and covered range.  A reservation it
    refuses **halts the system**, as an extension it cannot map does.  Called
    only by `extendBootRamMap`.

    Rust: `ffi_reserve_region_map` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_reserve_region_map"]
opaque ffiReserveRegionMap (coveredBase coveredSize mapBase : UInt64) : BaseIO Unit

/-- **WS-SM SM7.B.5 + B.6 + SM7.F.3**: bounded acquire-poll for round
    generation `gen` acknowledged — spins up to `timeoutTicks`
    generic-timer ticks; returns `1` on observed all-acked-for-`gen`,
    `0` on timeout (the caller's fail-closed panic trigger; the poll's
    verdict semantics are `Architecture.shootdown_timeout_handling`).
    Panics on the Rust side if `initiator ≥ 4`.

    Rust: `ffi_shootdown_wait_all_acked` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_shootdown_wait_all_acked"]
opaque ffiShootdownWaitAllAcked :
    (gen : UInt64) → (initiator : UInt64) → (onlineMask : UInt64) →
      (timeoutTicks : UInt64) → BaseIO UInt64

/-- **WS-SM SM7.B.2 (runtime target masking)**: the online-core bitmask
    (bit `c` set ⇔ core `c` is IRQ-serviceable; the boot core is always
    set) — the SM7.A PR #838 P1 obligation's "target-set computation
    must enumerate online cores only" at the SGI-fire site.  Reads the
    Rust `smp::CORE_IRQ_READY` flags (Acquire) — the flag a secondary
    publishes itself after `enable_irq`, not the primary's `CORE_READY`
    release handshake (PR #839 review P1), so a core that cannot yet
    take an SGI is never a target.

    Rust: `ffi_shootdown_online_mask` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_shootdown_online_mask"]
opaque ffiShootdownOnlineMask : BaseIO UInt64

/-- **WS-SM SM7.B (debt (1))**: begin publishing the round's operand set
    into the per-descriptor mailbox (bumps the seqlock to
    writers-in-progress).  The initiator calls this under the global
    round lock, BEFORE it fires the `.tlbShootdownReq` SGIs.

    Rust: `ffi_shootdown_publish_begin` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_shootdown_publish_begin"]
opaque ffiShootdownPublishBegin : BaseIO Unit

/-- **WS-SM SM7.B (debt (1))**: write one operand at slot `index` into the
    mailbox.  `opTag` matches `Architecture.TlbInvalidation.toOpTag`
    (0=vmalle1, 1=vae1, 2=aside1, 3=vale1); the initiator loops over the
    round's collapsed operands supplying the index.

    Rust: `ffi_shootdown_publish_slot` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_shootdown_publish_slot"]
opaque ffiShootdownPublishSlot :
    (index : UInt64) → (opTag : UInt32) → (asid : UInt16) → (vaddr : UInt64) → BaseIO Unit

/-- **WS-SM SM7.B (debt (1)) + SM7.F.3**: commit the publish of `len`
    operands belonging to round generation `gen` (bumps the seqlock to
    stable, then publishes the generation).  `len` above capacity
    collapses to a single `vmalle1`; `len == 0` leaves the mailbox empty
    so the handler falls back to the conservative local `vmalle1`.

    Rust: `ffi_shootdown_publish_commit` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_shootdown_publish_commit"]
opaque ffiShootdownPublishCommit : (len : UInt64) → (gen : UInt64) → BaseIO Unit

-- ============================================================================
-- WS-RA RA.C.1: the per-core syscall return-frame mailbox
-- ============================================================================

/-- WS-RA (plan §3.3): publish the syscall return frame (`x0`-`x5`) into the
    executing core's return-frame mailbox, read back by `dispatch_svc`
    inside the same `with_kernel_entry` critical section — the
    `ShootdownOpMailbox` publish pattern, for the same reason (a scalar
    export return cannot carry six words, and the FFI deliberately carries
    no `lean_object*`).

    **Link-gating**: called ONLY from `syscallDispatchCrossCoreEntry`
    (`Kernel/SyscallDispatchEntry.lean`), never from the pure
    `syscallDispatchFromAbi` — host executables link this module's object
    and the suites drive the pure function, which must stay extern-free.

    Rust: `ffi_syscall_return_frame` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_syscall_return_frame"]
opaque ffiSyscallReturnFrame :
    (x0 x1 x2 x3 x4 x5 : UInt64) → BaseIO Unit

-- ============================================================================
-- AG7-A-iii: MMIO FFI declarations
-- ============================================================================

/-- Read a 32-bit value from an MMIO address (volatile).
    Rust: `ffi_mmio_read32` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_mmio_read32"]
opaque ffiMmioRead32 : UInt64 → BaseIO UInt32

/-- Write a 32-bit value to an MMIO address (volatile).
    Rust: `ffi_mmio_write32` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_mmio_write32"]
opaque ffiMmioWrite32 : UInt64 → UInt32 → BaseIO Unit

/-- Read a 64-bit value from an MMIO address (volatile).
    Rust: `ffi_mmio_read64` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_mmio_read64"]
opaque ffiMmioRead64 : UInt64 → BaseIO UInt64

/-- Write a 64-bit value to an MMIO address (volatile).
    Rust: `ffi_mmio_write64` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_mmio_write64"]
opaque ffiMmioWrite64 : UInt64 → UInt64 → BaseIO Unit

-- ============================================================================
-- AG7-A-iii: UART FFI declarations
-- ============================================================================

/-- Transmit a single character on the debug UART (PL011).
    Rust: `ffi_uart_putc` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_uart_putc"]
opaque ffiUartPutc : UInt8 → BaseIO Unit

-- ============================================================================
-- AG7-A-iii: Interrupt FFI declarations
-- ============================================================================

/-- Disable all maskable interrupts. Returns saved DAIF for restoration.
    Rust: `ffi_disable_interrupts` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_disable_interrupts"]
opaque ffiDisableInterrupts : BaseIO UInt64

/-- Restore interrupt state from a previously saved DAIF value.
    Rust: `ffi_restore_interrupts` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_restore_interrupts"]
opaque ffiRestoreInterrupts : UInt64 → BaseIO Unit

/-- Enable IRQ delivery (clear PSTATE.I).
    Rust: `ffi_enable_interrupts` in `sele4n-hal/src/ffi.rs` -/
@[extern "ffi_enable_interrupts"]
opaque ffiEnableInterrupts : BaseIO Unit

-- ============================================================================
-- WS-SM SM1.B.5 (closes SMP-M4): per-CPU core-id FFI declaration
-- ============================================================================

/-- **WS-SM SM1.B.5**: return the calling core's id, read from
    `TPIDR_EL1` on aarch64.

    On hardware the Rust side reads
    `per_cpu::current_core_id_from_tpidr()`, which dereferences the
    pointer stored in TPIDR_EL1 (set by `boot.rs::rust_boot_main` for
    the boot core and `boot.S::secondary_entry` for secondaries) and
    returns the `core_id` field of the resulting `PerCpuData` slot.

    **Range contract** (mirrors the Rust comment):
    `result.toNat < PlatformBinding.coreCount`.  The Lean-side
    `Concurrency.currentCoreId` wrapper re-checks this to recover a
    typed `Fin numCores`.

    Rust: `ffi_current_core_id` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_current_core_id"]
opaque ffiCurrentCoreId : BaseIO UInt64

-- ============================================================================
-- WS-BP BP7.3 — the in-flight trap frame
-- ============================================================================

/-- **WS-BP BP7.3: the whole context the executing PE trapped with**, handed
over in one call — `some` the in-flight trap frame's thirty-five context words
(`Kernel.Architecture.InFlightContext`, whose fields are the `TrapFrame`
layout: `x0`–`x30`, `SP_EL0`, `ELR_EL1`, `SPSR_EL1`, `TPIDR_EL0`) when a trap
handler published its frame (`trap::InFlightFrame`), `none` otherwise (an
entry called outside a trap handler).  Read once, before the atomic step, so
the save and the transition see one frame.

**WS-CV CV3.1: nothing is allocated.**  The HAL writes the words into the
executing core's persistent object and answers the core's persistent `some`
around it (`trap::InFlightContextObjects`); both live outside the heap with a
reference count of `0`, so the compiled Lean's `lean_inc` / `lean_dec` leave
them alone and no update reuses them in place.  The core's next trap rewrites
the object, so the type keeps it out of the state: the save copies its words
(`InFlightContext.snapshotInto`).

Rust: `ffi_trap_context` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_trap_context"]
opaque ffiTrapContext : BaseIO (Option Kernel.Architecture.InFlightContext)

-- ============================================================================
-- WS-SM SM1.I.3 — Per-core IDLE thread FFI declarations
-- ============================================================================

/-- **WS-SM SM1.I.3**: park the calling core on `wfe` waiting for an
    event or interrupt.

    On hardware the Rust side issues `wfe` (ARM ARM C6.2.353), which
    places the PE in a low-power state until any of: another core
    issues `sev`, an IRQ arrives, a debug exception fires, or a
    power-management event wakes the PE.  On host the stub returns
    immediately.

    **Production reachability**: at SM1.I.3 the Lean kernel does not
    yet emit calls to this primitive (per-core idle TCB state is SM5+
    work).  SM5 will wire the idle TCB body to this FFI symbol.

    Rust: `ffi_idle_wait` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_idle_wait"]
opaque ffiIdleWait : BaseIO Unit

/-- **WS-SM SM1.I.3**: bounded variant of `ffiIdleWait`.

    `maxTicks` — informational budget in `CNTPCT_EL0` counter ticks
    (54 MHz on RPi5, so 540 000 ticks = 10 ms; see
    `crate::cpu::WFE_DEFAULT_TIMEOUT_TICKS`).  Returns elapsed ticks
    since the call began so the caller can detect "did we time out
    without seeing an event" via `elapsed >= maxTicks`.

    On host the stub returns 0 deterministically.

    Rust: `ffi_idle_wait_bounded` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_idle_wait_bounded"]
opaque ffiIdleWaitBounded : UInt64 → BaseIO UInt64

-- ============================================================================
-- WS-SM SM1.I.4 — Per-core stats FFI declarations
-- ============================================================================
--
-- Read accessors for the per-core `PerCpuStats` block.  All accessors
-- return 0 for out-of-range `coreId`.  The `record_*` writers are
-- not exposed via FFI because the production write path is the
-- Rust-side `handle_irq_per_core` / `handle_synchronous_exception`.

/-- **WS-SM SM1.I.4**: read a specific core's total IRQ count.

    Returns a `Relaxed` snapshot of `PerCpuStats.irq_count` for the
    named core.  Out-of-range `coreId` returns 0 (defensive — the
    production callers always pass `coreId < PlatformBinding.coreCount`).

    Rust: `ffi_per_core_irq_count` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_per_core_irq_count"]
opaque ffiPerCoreIrqCount : UInt64 → BaseIO UInt64

/-- **WS-SM SM1.I.4**: read a specific core's timer-tick count.

    Subset of `irq_count` covering only timer PPI (INTID 30).

    Rust: `ffi_per_core_timer_tick_count` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_per_core_timer_tick_count"]
opaque ffiPerCoreTimerTickCount : UInt64 → BaseIO UInt64

/-- **WS-SM SM1.I.4**: read a specific core's SGI count.

    Subset of `irq_count` covering only SGI INTIDs 0..15.

    Rust: `ffi_per_core_sgi_count` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_per_core_sgi_count"]
opaque ffiPerCoreSgiCount : UInt64 → BaseIO UInt64

/-- **WS-SM SM1.I.4**: read a specific core's syscall (SVC) count.

    Rust: `ffi_per_core_syscall_count` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_per_core_syscall_count"]
opaque ffiPerCoreSyscallCount : UInt64 → BaseIO UInt64

-- ============================================================================
-- WS-SM SM5.B.7 — Per-core context-switch FFI declarations
-- ============================================================================

/-- **WS-SM SM5.B.7**: record that core `coreId` is now running thread `tid`.

    The verified Lean kernel calls this after `switchToThreadOnCore`
    (`Scheduler/Operations/Selection.lean`) has computed the new per-core
    scheduler state, so the HAL's trap-return / dispatch path knows which
    thread to resume on this core.  Returns `0` on success, `1` on an
    out-of-range `coreId` (fail-closed — nothing is recorded).  A well-typed
    Lean caller passes `coreId < numCores`, so the `1` status is unreachable
    from the typed `Concurrency.switchToThreadHw` wrapper.

    Rust: `ffi_switch_to_thread` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_switch_to_thread"]
opaque ffiSwitchToThread : (tid : UInt64) → (coreId : UInt64) → BaseIO UInt64

/-- **WS-SM SM5.B.7**: read the per-core current-thread id recorded for
    `coreId` by the most recent `ffiSwitchToThread`.

    Returns the HAL sentinel (`u64::MAX`) for an out-of-range `coreId` or a
    core that has not had a switch recorded yet.

    Rust: `ffi_per_core_current_thread` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_per_core_current_thread"]
opaque ffiPerCoreCurrentThread : UInt64 → BaseIO UInt64

-- ============================================================================
-- WS-SM SM2.D — Verified-lock FFI declarations
-- ============================================================================
--
-- The Lean kernel reaches the verified TicketLock (`SeLe4n.Kernel.
-- Concurrency.Locks.TicketLock`) and RwLock (`SeLe4n.Kernel.Concurrency.
-- Locks.RwLock`) implementations through these `@[extern]` declarations.
-- Each resolves at link time to a corresponding `#[no_mangle] pub
-- extern "C"` function in `rust/sele4n-hal/src/ffi.rs`.
--
-- Handle encoding (SM2.D version):
--
--   handle : UInt64 — opaque pointer into a static lock pool.
--   At SM2.D, `handle = idx` for `idx ∈ [0, 4)` in each pool.
--   SM5 will extend the encoding for per-object locks via a high-bit
--   discriminator tag; the SM2.D-reserved low values remain
--   source-compatible.
--
-- Fail-closed contract: every helper panics on a malformed handle.
-- Well-formed Lean callers using the typed
-- `Kernel.Concurrency.LockBridge` wrappers cannot construct an invalid
-- handle because the smart constructors verify the bound at
-- elaboration time.

/-- **WS-SM SM2.D.1**: get a handle to a static TicketLock by pool
    index.  Panics on out-of-range index.

    Rust: `ffi_ticket_lock_static_handle` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_ticket_lock_static_handle"]
opaque ffiTicketLockStaticHandle : (idx : UInt64) → BaseIO UInt64

/-- **WS-SM SM2.D.1**: acquire the TicketLock identified by `handle`.

    Returns the captured ticket as `UInt64`.  Panics on malformed
    `handle`.

    The captured ticket is informational (for diagnostics / logging);
    the matching `ffiTicketLockRelease` does not require it.

    Rust: `ffi_ticket_lock_acquire` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_ticket_lock_acquire"]
opaque ffiTicketLockAcquire : (handle : UInt64) → BaseIO UInt64

/-- **WS-SM SM2.D.1**: release the TicketLock identified by `handle`.

    The caller MUST be the current holder.  Misuse (release without
    prior acquire, or double-release) triggers a `debug_assert!` in
    the underlying `TicketLock::release` on debug builds and is
    undefined behavior at the abstract level.

    Rust: `ffi_ticket_lock_release` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_ticket_lock_release"]
opaque ffiTicketLockRelease : (handle : UInt64) → BaseIO Unit

/-- **WS-SM SM2.D.1**: peek at the TicketLock's holder state.

    Returns a packed `UInt64`:
    - bits 63..32 = `next_ticket` (truncated to u32)
    - bits 31..0  = `serving`     (truncated to u32)

    Under the abstract wf invariant, `serving ≤ next_ticket` always.
    If the lock is unheld, `serving = next_ticket`.

    **NOT atomic with respect to other ops**: the snapshot may not
    correspond to any single point in time under concurrent acquires
    / releases.  Acceptable for diagnostic use; callers that need
    atomic state observation must hold the lock around the read.

    Rust: `ffi_ticket_lock_peek_holder` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_ticket_lock_peek_holder"]
opaque ffiTicketLockPeekHolder : (handle : UInt64) → BaseIO UInt64

/-- **WS-SM SM2.D.4**: read the per-slot TicketLock acquire counter.

    Returns a Relaxed snapshot of the total number of FFI
    `ffi_ticket_lock_acquire` calls for the slot identified by
    `handle`.  Used by the cross-core test (SM2.D.8) to verify FFI
    calls actually serialise.

    Rust: `ffi_ticket_lock_acquire_count` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_ticket_lock_acquire_count"]
opaque ffiTicketLockAcquireCount : (handle : UInt64) → BaseIO UInt64

/-- **WS-SM SM2.D.4**: read the per-slot TicketLock release counter.

    Rust: `ffi_ticket_lock_release_count` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_ticket_lock_release_count"]
opaque ffiTicketLockReleaseCount : (handle : UInt64) → BaseIO UInt64

/-- **WS-SM SM2.D.2**: get a handle to a static RwLock by pool index.
    Panics on out-of-range index.

    Rust: `ffi_rw_lock_static_handle` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_rw_lock_static_handle"]
opaque ffiRwLockStaticHandle : (idx : UInt64) → BaseIO UInt64

/-- **WS-SM SM2.D.2**: acquire a read lock on the RwLock identified by
    `handle`.  Panics on malformed `handle`.

    Rust: `ffi_rw_lock_acquire_read` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_rw_lock_acquire_read"]
opaque ffiRwLockAcquireRead : (handle : UInt64) → BaseIO Unit

/-- **WS-SM SM2.D.2**: release a read lock on the RwLock identified by
    `handle`.

    Rust: `ffi_rw_lock_release_read` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_rw_lock_release_read"]
opaque ffiRwLockReleaseRead : (handle : UInt64) → BaseIO Unit

/-- **WS-LC LC3.7**: begin a *cancellable* acquisition on `handle` —
    take a ticket without waiting for it — in `mode` (`0` a read request,
    `1` a write request; PR #890 review round 5).  The lock records the
    mode at the issue, because whether the spec has already admitted the
    request — which `ffiRwLockCancel` decides — depends on it.

    The caller must follow with exactly one of `ffiRwLockCompleteRead`,
    `ffiRwLockCompleteWrite` or `ffiRwLockCancel` for the ticket
    returned: the ticket protocol owes one advance of `now_serving` per
    issue, and those three are what deliver it.  A completion in the
    other mode is refused on the lock's record.

    Rust: `ffi_rw_lock_enqueue` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_rw_lock_enqueue"]
opaque ffiRwLockEnqueue : (handle : UInt64) → (mode : UInt64) → BaseIO UInt64

/-- **WS-LC LC3.7**: whether `ticket` is the one `handle` is serving, so
    a caller polling rather than parking can tell when to complete.

    Rust: `ffi_rw_lock_is_served` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_rw_lock_is_served"]
opaque ffiRwLockIsServed : (handle : UInt64) → (ticket : UInt64) → BaseIO UInt64

/-- **WS-LC LC3.7**: complete a read acquisition begun with
    `ffiRwLockEnqueue`.

    Rust: `ffi_rw_lock_complete_read` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_rw_lock_complete_read"]
opaque ffiRwLockCompleteRead : (handle : UInt64) → (ticket : UInt64) → BaseIO Unit

/-- **WS-LC LC3.7**: complete a write acquisition begun with
    `ffiRwLockEnqueue`.

    Rust: `ffi_rw_lock_complete_write` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_rw_lock_complete_write"]
opaque ffiRwLockCompleteWrite : (handle : UInt64) → (ticket : UInt64) → BaseIO Unit

/-- **WS-LC LC3.7**: withdraw a request begun with `ffiRwLockEnqueue` —
    or, when the spec has already admitted it, realise that admission
    (PR #890 review round 5).

    The deployed counterpart of `RwLockOp.cancel`: it releases nothing
    and never installs a writer; it admits only the reader run behind a
    withdrawn head, exactly as the spec's `cancel` does
    (`rwLock_cancel_not_effective_release`,
    `rwLock_cancel_admits_only_the_head_reader_run`).  Returns `0` when
    the request was withdrawn and `1` when the core holds and owes a
    release — the deployed `CancelOutcome`.

    Rust: `ffi_rw_lock_cancel` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_rw_lock_cancel"]
opaque ffiRwLockCancel : (handle : UInt64) → (ticket : UInt64) → BaseIO UInt64

/-- **WS-LC LC3.7**: how many withdrawals `handle` has seen.

    Rust: `ffi_rw_lock_cancel_count` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_rw_lock_cancel_count"]
opaque ffiRwLockCancelCount : (handle : UInt64) → BaseIO UInt64


/-- **WS-SM SM2.D.2**: acquire a write lock on the RwLock identified
    by `handle`.

    Rust: `ffi_rw_lock_acquire_write` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_rw_lock_acquire_write"]
opaque ffiRwLockAcquireWrite : (handle : UInt64) → BaseIO Unit

/-- **WS-SM SM2.D.2**: release a write lock on the RwLock identified
    by `handle`.

    Rust: `ffi_rw_lock_release_write` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_rw_lock_release_write"]
opaque ffiRwLockReleaseWrite : (handle : UInt64) → BaseIO Unit

/-- **WS-SM SM2.D.2**: snapshot of the RwLock state.

    Returns a packed `UInt64` matching the abstract spec's
    `encodeRwLock` / `RwLockEncoded` shape:
    - bit 63 = writer-held flag
    - bits 0..62 = reader count

    See `SeLe4n.Kernel.Concurrency.RwLockEncoded` (SM2.C.16) for the
    abstract refinement target.  **NOT atomic with respect to other
    ops**; same caveat as `ffiTicketLockPeekHolder`.

    Rust: `ffi_rw_lock_snapshot` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_rw_lock_snapshot"]
opaque ffiRwLockSnapshot : (handle : UInt64) → BaseIO UInt64

/-- **WS-SM SM2.D.4**: read the per-slot RwLock acquire-read counter.

    Rust: `ffi_rw_lock_acquire_read_count` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_rw_lock_acquire_read_count"]
opaque ffiRwLockAcquireReadCount : (handle : UInt64) → BaseIO UInt64

/-- **WS-SM SM2.D.4**: read the per-slot RwLock release-read counter.

    Rust: `ffi_rw_lock_release_read_count` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_rw_lock_release_read_count"]
opaque ffiRwLockReleaseReadCount : (handle : UInt64) → BaseIO UInt64

/-- **WS-SM SM2.D.4**: read the per-slot RwLock acquire-write counter.

    Rust: `ffi_rw_lock_acquire_write_count` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_rw_lock_acquire_write_count"]
opaque ffiRwLockAcquireWriteCount : (handle : UInt64) → BaseIO UInt64

/-- **WS-SM SM2.D.4**: read the per-slot RwLock release-write counter.

    Rust: `ffi_rw_lock_release_write_count` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_rw_lock_release_write_count"]
opaque ffiRwLockReleaseWriteCount : (handle : UInt64) → BaseIO UInt64

-- ============================================================================
-- WS-RC R2 — Hardware-mode kernel state + SVC bridge infrastructure
-- ============================================================================
--
-- This section provides the substantive routing the AN9-D / AN9-F stubs
-- below use to reach the verified `suspendThread` and `syscallEntryChecked`
-- entry points.  See the file header for the design rationale.
--
-- Subsections:
--   R2.B.0  — KernelError → UInt32 mapping (mirrors `rust/sele4n-types/src/error.rs`;
--              the bit-63 encodeError / encodeOk pair is RETIRED — WS-RA)
--   R2.A.1  — `kernelStateRef`, `kernelLabelingContextRef` (IO.Refs)
--   R2.A.2  — `initialiseKernelState`, `getKernelState`, `updateKernelState`
--   R2.A.3  — `bootAndInitialiseFromPlatform` (boot wrapper)
--   R2.B.1  — `writeFfiRegistersToTcb`, `readReturnValue` (helpers)
--   R2.B.1  — `syscallDispatchFromAbi` (typed-ABI entry point)

/-- WS-RC R2.B: Map a `KernelError` to its `u32` FFI discriminant.

The discriminants 0..54 mirror `rust/sele4n-types/src/error.rs` exactly.
A regression that adds a Lean variant without updating the Rust enum (or
vice versa) is caught by `tests/SyscallDispatchSuite.lean`'s round-trip
check (`KernelError.toUInt32` ∘ `SyscallId.toNat` matches the documented
table in `rust/sele4n-types/src/error.rs`).

Discriminant 17 (`notImplemented`) is the historical "stub" return; per
WS-RC R2 the FFI no longer emits it from the dispatch path — every error
now corresponds to a substantive kernel rejection.

WS-RA RA.A.5: the 55-arm table moved to the canonical
`SeLe4n.Model.KernelError.toDiscriminant`
(`Kernel/Architecture/SyscallReturn.lean`), which also carries the inverse
`ofDiscriminant?` and the round-trip proofs; this function is its `UInt32`
instance so the discriminant table exists exactly once. -/
def KernelError.toUInt32 (e : KernelError) : UInt32 :=
  (SeLe4n.Model.KernelError.toDiscriminant e).toUInt32

/-- WS-RA RA.A.5: the instance relationship, pinned — this `UInt32` map
and the canonical `Nat` table agree on every variant. -/
theorem KernelError.toUInt32_eq_toDiscriminant (e : KernelError) :
    (KernelError.toUInt32 e).toNat = SeLe4n.Model.KernelError.toDiscriminant e := by
  unfold KernelError.toUInt32
  have := SeLe4n.Model.KernelError.toDiscriminant_lt e
  unfold SeLe4n.Model.KernelError.kernelErrorEncodingBound at this
  rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

-- ============================================================================
-- WS-RA: the bit-63 protocol is RETIRED
-- ============================================================================
--
-- `encodeError` / `encodeOk` and their theorems (`encodeError_high_bit_set`,
-- `encodeOk_high_bit_clear`) are deleted with the WS-RA flip.  Bit 63 was a
-- workaround for multiplexing status into the value register: with the
-- channels separated — `x0` the full-width value, the status label (ABI v3) on
-- `x1` (`Architecture.errorFrame`) — there is nothing to multiplex, and a
-- badge may use all 64 bits.  The hazard the protocol carried is retained as
-- the negative `Architecture.bit63Encoding_not_injective_on_badges`
-- (`Kernel/Architecture/SyscallReturn.lean`), stated over the retired mask
-- literal so it survives the functions' deletion, and Tier-3 negative
-- anchors keep `encodeOk` / `encodeError` from returning.

/-- WS-RC R2.A.1: The kernel-state holder used by the `@[export]`
    bodies on hardware.

We use a top-level `IO.Ref` rather than passing state through the FFI
argument list because (a) the SVC entry is C-callable and ABI-fixed,
(b) the Rust HAL serialises every entry through `with_interrupts_disabled`
so the IO.Ref needs no atomicity, and (c) the alternative — re-encoding
the entire `SystemState` per syscall — would cost O(object-store) at
every entry.

The initial value is `default : SystemState`; the boot wrapper
(`bootAndInitialiseFromPlatform`) overwrites it with the post-boot
state before the first syscall.  Tests exercising this path
(`tests/SyscallDispatchSuite.lean`) initialise it explicitly via
`initialiseKernelState`. -/
initialize kernelStateRef : IO.Ref SystemState ← IO.mkRef (default : SystemState)

/-- WS-RC R2.A.1: The deployment's labeling context.

The labeling context is a deployment-time configuration that
`syscallEntryChecked` consults to reject a labeling that provides no
domain separation (`isInsecureDefaultContext`).

**WS-RR RR5.3**: initialised to `Kernel.defaultLabelingContext`, which that
gate **rejects** — so every checked entry fails closed with `.policyDenied`
until `bootAndInitialiseFromPlatform` installs a real deployment context.
Before RR5.3 the initial value was `Kernel.testLabelingContext`, chosen
precisely because it passed the gate; combined with the boot wrapper's
`Option`-defaulting-to-`none` labeling argument, a boot that supplied no
context left an all-public policy live and every checked entry served under
it.  Both halves are closed: the argument is mandatory and the pre-boot value
is refused.

Simulation and test paths install `Kernel.harnessLabelingContext` explicitly
(via `initialiseKernelLabelingContext` or the boot wrapper), which is a real
two-domain deployment labeling rather than a guard-evading one.  The hardware
boot installs the platform binding's own labeling through
`bootAndInitialisePlatform` — for `RPi5Platform`,
`Kernel.confinedLabelingContext rpi5UpperDomainBase rpi5LowerWitnessIndex …`
(`Platform.RPi5.rpi5_deploymentLabeling`). -/
initialize kernelLabelingContextRef : IO.Ref LabelingContext ←
  IO.mkRef Kernel.defaultLabelingContext

/-- WS-RC R2.A.2: Install a fresh `SystemState` into `kernelStateRef`.

Called once by the boot wrapper after `bootFromPlatformChecked`
returns `.ok`.  Tests call this directly to seed a known initial
state for negative checks (e.g., empty scheduler, unmapped IPC
buffer).  The state installed carries seeded shootdown spares
(`Architecture.withShootdownSparesSeeded`, the state itself), so the first page
unmap after boot allocates nothing, and an audit ring with its own slot array
(`SystemState.withFreshAuditRing`, the state itself), so the first
declassification record after boot writes its slot in place instead of copying
the shared initial ring, and a refusal ledger with a slot cell of its own per
slot (`SystemState.withFreshRefusalLedger`, the state itself), so the first
refused declassification recorded after boot writes its slot in place, and
per-core slots of its own
(`SystemState.withFreshPerCoreSlots`, the state itself), so the first entry on
each core writes its register bank and scheduler slots in place, and a
physical-write ledger of its own (`SystemState.withFreshPhysicalWrites`, the
state itself), so the first physical write recorded after boot is stored in
place instead of copying the shared initial buffer, and an issued-line set of
its own (`SystemState.withFreshIrqLines`, the state itself), so the first
interrupt line issued after boot is recorded in place, and per-core TLB and
instruction-cache views of its own, each TLB given its entry cells
(`SystemState.withFreshCoreCaches`, the state itself), so the first fill and
the first maintenance after boot write in place. -/
def initialiseKernelState (st : SystemState) : BaseIO Unit :=
  kernelStateRef.set
    ((Architecture.withShootdownSparesSeeded
      st).withFreshAuditRing.withFreshRefusalLedger.withFreshPerCoreSlots.withFreshPhysicalWrites
      |>.withFreshIrqLines).withFreshCoreCaches

/-- WS-RC R2.A.2: Read the current kernel state.

Used by every `@[export]` body on entry to obtain the live
`SystemState` before invoking the verified Lean handler. -/
def getKernelState : BaseIO SystemState :=
  kernelStateRef.get

/-- WS-RC R2.A.2: Apply a state-transforming function to the current
    kernel state. -/
def updateKernelState (f : SystemState → SystemState) : BaseIO Unit :=
  kernelStateRef.modify f

/-- The word `retypedObjectIdWord` answers when there is no carved object to
name. -/
def retypedObjectIdRefused : UInt64 := 0xFFFF_FFFF_FFFF_FFFF

/-- **The object a window's carve put into the slot `offset` of its
destination**, as a word: on core `core`, the destination its current thread
names (`resolveRetypeSlotsK` at the untyped capability `untyped`, the root
`root`, depth `0` and one object, as the retype resolves it), and the id of the
object the capability there names, an ASID pool's capability (the one an
`ASIDControl_MakePool` from that untyped writes, WS-SX SX53.2 part 6) included,
which (part 9) names its pool object; `retypedObjectIdRefused` where any step finds
nothing.  Every step answers through a continuation or an inlined match,
and the answer is a plain word, so the read builds no option, pair, slot
reference or error, and allocates nothing.  Read, never written. -/
def retypedObjectIdWord (st : SystemState) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (untyped root : SeLe4n.CPtr) (offset : Nat) : UInt64 :=
  match st.scheduler.currentOnCore core with
  | none => retypedObjectIdRefused
  | some tid =>
    resolveRetypeSlotsK tid untyped root (SeLe4n.CPtr.ofNat 0) 0 offset 1 st
      (fun _ => retypedObjectIdRefused)
      (fun _ _ cnode slot =>
        match SystemState.lookupSlotCap st { cnode := cnode, slot := slot } with
        | some cap =>
          match cap.target with
          | .object id => id.toNat.toUInt64
          | .asidPool p => p.toNat.toUInt64
          | _ => retypedObjectIdRefused
        | none => retypedObjectIdRefused)

/-- **WS-SX SX53.1 (D87): the id the kernel gave a carved object**, read on the
booted machine (`retypedObjectIdWord` at the core the raw id names), or
`retypedObjectIdRefused`.  The ids are the kernel's own draws from the
untyped's id range, so the caller of a retype cannot name them; the heap
exerciser reads them through this seam to log the id each carve took, which
the carve-retirement gate compares across its runs
(`scripts/qemu_exerciser_lib.sh`).  It touches no kernel state and allocates
nothing; the HAL calls it behind the readiness gate and inside the
kernel-entry bracket (`smp_exercisers::lean_retyped_object_id_word`, a
`LEAN_READY_GATED_SEAMS` entry in `build.rs`). -/
@[export lean_retyped_object_id]
def retypedObjectIdExport (coreId untyped root offset : UInt64) : BaseIO UInt64 := do
  if h : wordLtNat coreId SeLe4n.Kernel.Concurrency.numCores = true then
    let st ← getKernelState
    -- The addresses stay words (`CPtr.ofWord`): one at or above `2^63` through
    -- a `Nat` would be a heap number.  The core id is tested on its word, and
    -- the offset is read as the retype reads its window offset
    -- (`windowWordOf`): one at or past `2 ^ 52` names no slot of any CNode.
    pure (retypedObjectIdWord st ⟨coreId.toNat, (wordLtNat_iff _ _).mp h⟩
      (SeLe4n.CPtr.ofWord untyped) (SeLe4n.CPtr.ofWord root)
      (SeLe4n.Kernel.Architecture.SyscallArgDecode.windowWordOf offset))
  else pure retypedObjectIdRefused

/-- WS-SM SM5.I: read-modify-write of the kernel state, returning a
    by-product computed alongside the new state.  `f st = (a, st')` installs `st'`
    and returns `a` in one call, so no *further* read of the ref is needed to
    recover the by-product (the per-core timer-tick driver uses this to commit
    `timerTickOnCore`'s new state and recover its cross-core SGIs in one step).

    **This combinator is not itself a cross-core atomic.**  `IO.Ref.modifyGet`
    is a read followed by a write, not a hardware read-modify-write, so two
    cores calling it concurrently would lose one commit entirely: both read
    `st`, both compute from it, and the second write installs a post-state
    derived from a pre-state that no longer holds — silently discarding the
    first core's whole transition and returning success for it.  Every verified
    transition is a *pure function*, so the theorems say what `f` computes, not
    that `f` is applied to the state the caller last observed; that gap is
    closed by serialising kernel entry, not by this combinator.

    **Serialisation is present (SM5.I, v0.32.142).**  Every kernel entry that
    commits state runs inside
    `rust/sele4n-hal/src/kernel_entry.rs`'s `with_kernel_entry` bracket, so the
    read and the write are one critical section against every other kernel
    entry.  The committing entries are bracketed —
    `lean_syscall_dispatch_cross_core` (`svc_dispatch::dispatch_svc`),
    `lean_per_core_timer_tick` (`timer::per_core_timer_tick_isr`, from
    `trap.rs::handle_irq_per_core`'s timer branch),
    `lean_per_core_reschedule` (`trap.rs::reschedule_sgi_handler`, the
    `.reschedule` SGI receiver),
    `lean_secondary_kernel_main` (`smp.rs::rust_secondary_main`, the bring-up
    reschedule — bracketed *and* invoked before `enable_irq` on its core, so a
    tick cannot re-enter the non-reentrant lock on the same core).  The primary
    bring-up entry (`lean_kernel_main`, `SeLe4n.Platform.RPi5.kernelMain`, WS-BP
    BP4.1) is the one committing path outside the bracket, and it needs none: an
    unbracketed install racing a bracketed tick could be overwritten by a commit
    derived from the pre-install state (the lost-commit shape above), so the HAL
    runs the install before it releases any secondary — and makes that a type,
    since releasing a secondary consumes the permit the install returns
    (`rust/sele4n-hal/src/lean_entry.rs`, WS-BP BP4.2).

    The lock is the SM2 verified `TicketLock`, so entry is FIFO and no core
    starves; it is acquired strictly **outside** `SHOOTDOWN_ROUND_LOCK`; and its
    spin **discharges the waiter's own pending shootdown obligation** on every
    poll (`shootdown::self_service_round`).  That last part is load-bearing
    rather than an optimisation: IRQs are masked on the kernel-entry paths, so a
    waiter cannot take the `.tlbShootdownReq` SGI, and a holder blocked on that
    waiter's acknowledgment would otherwise deadlock against it.  It is the same
    mechanism SM7.B.7 already uses for the round lock.

    Until v0.32.142 this said the serialisation was *owed*, and five sites
    across Lean and Rust described three mutually exclusive mechanisms, none of
    them live.  With the lock in place, SMP returns to the default decision #7
    states (`CmdlineConfig::default` has `smp_enabled: true`), which was gated on
    exactly this phase.  See WS-SM SM7
    §"Kernel-entry serialisation".

    Inlined (WS-ZA ZA1.5), so each entry's step runs on the taken state
    directly: as a call it took the step as a closure, which boxed every
    scalar argument the entry captured. -/
@[inline] def modifyGetKernelState {α : Type} (f : SystemState → α × SystemState) : BaseIO α :=
  kernelStateRef.modifyGet f

/-- WS-RC R2.A.2: Install a fresh `LabelingContext` into the
    deployment policy slot.  The boot wrapper accepts a labeling
    context as an optional argument; tests use the same entry point
    to install the test or production policy explicitly. -/
def initialiseKernelLabelingContext (ctx : LabelingContext) : BaseIO Unit :=
  kernelLabelingContextRef.set ctx

/-- WS-RC R2.A.2: Read the deployment's labeling context. -/
def getKernelLabelingContext : BaseIO LabelingContext :=
  kernelLabelingContextRef.get

/-- WS-RR RR5.3: the boot error a deployment labeling context that declares no
    verified domain separation is refused with.

Kept as a named definition rather than an inline literal so the fail-closed
arm has an identity a test can match on and a caller can recognise without
string-matching on prose. -/
def insecureLabelingContextBootError : String :=
  "boot refused: the deployment labeling context declares no verified domain \
   separation (LabelingContext.separatedThreads); build one with \
   Kernel.deploymentLabelingContext"

/-- PR #889 review round 3: the refusal for a labeling whose declared separation
witnesses are not installed threads of the boot state. -/
def uninstalledSeparationWitnessBootError : String :=
  "boot: the labeling's declared separation witnesses are not installed threads of the boot state (PR #889 review round 3)"

/-- The refusal for a boot state a notification of which has a queued waiter or
a bound thread its label differs from (`notificationLabelsCoherent`).  The live
Wait and bind admit a thread only at its notification's label; a configuration
installs its objects as given, so the boot refuses one that does not. -/
def incoherentNotificationLabelsBootError : String :=
  "boot: a notification's queued waiter or bound thread has a label other than the notification's"

/-- **WS-SX SX5.3 (D15)**: the refusal for a boot that owes physical writes on
a machine that performs none — the host and simulation entries, which no HAL
backs.  Every binding of those reserves no root server, so they owe none. -/
def unperformedBootPhysicalWritesBootError : String :=
  "boot: the boot owes physical writes and this entry's machine performs none (WS-SX SX5.3)"

/-- **WS-BP BP7.2: perform one physical write a committed transition
    recorded.**  `(tag, addr, value)` is `PhysicalWrite`'s encoding (tag 0 zeroes
    the page at `addr`, tag 1 stores the descriptor `value` at `addr`, tag 2
    invalidates every translation tagged with the ASID `addr`, tag 3 stores the
    user word `value` at `addr` in a thread's RAM frame — WS-BP BP7.8).

    Rust: `ffi::mmu_apply_physical_write` in `sele4n-hal/src/ffi.rs`, which
    validates the operands against the pages the kernel may write for a thread
    (`user_translation::decode_physical_write`) and halts the system on a
    refusal. -/
@[extern "mmu_apply_physical_write"]
opaque ffiApplyPhysicalWrite : UInt64 → UInt64 → UInt64 → BaseIO Unit

/-- The `k` ledger entries of `b` from entry `i`, each handed to the HAL. -/
def applyLedgerFrom (b : ByteArray) : Nat → Nat → BaseIO Unit
  | _, 0 => pure ()
  | i, k + 1 => do
    let e := Architecture.ledgerEntryAt b i
    ffiApplyPhysicalWrite e.1 e.2.1 e.2.2
    applyLedgerFrom b (i + 1) k

/-- **WS-ZA ZA5.4: the seam's writes, read off the ledger's buffer** — each
entry's three words handed to the HAL in record order, with no list built;
`performPhysicalWrites` of the ledger's list (`completePhysicalWrites_eq`). -/
def completePhysicalWrites (owed : Architecture.PhysicalWriteLedger) : BaseIO Unit :=
  applyLedgerFrom owed.bytes 0 owed.count

/-- PR #889 review round 3: the boot wrapper over a **declared core list** and a
labeling — the shared body of `bootAndInitialiseFromPlatform` (every model
core) and `bootAndInitialisePlatform` (the binding's cores).

Four refusals, in order, and none commits anything: the labeling guard
(`insecureLabelingContextBootError`), the checked boot's own rejection
(forwarded verbatim), and — new in this round — a boot whose labeling's
declared separation witnesses are not installed threads of the boot state
(`uninstalledSeparationWitnessBootError`, `declaredWitnessesInstalled`).  The
guard decides that the labeling separates two admissible *ids*; only the boot
state can say whether those ids are threads the deployment creates, and a
partition that separates no running thread is exactly the vacuous deployment
the guard exists to refuse.

Then a boot state a notification of which has a queued waiter or a bound thread
of another label (`incoherentNotificationLabelsBootError`,
`notificationLabelsCoherent`): the live Wait and bind admit a thread only
through the two-way `notificationFlowGate`, so this refusal is the base case of
that coherence, and a configuration cannot install what no syscall could
produce.

WS-SX SX5.3 (D15): an accepted boot owes physical writes — the root task's IPC
buffer page and its three tables zeroed and their descriptors stored
(`installRootServer`, seL4's `create_rootserver_objects` and
`create_ipcbuf_frame_cap`).  The entry performs them on the machine it boots
(`machine`: the hardware entries pass `completePhysicalWrites`) and installs
the state with its ledger drained (`drainBootPhysicalWrites`), so the root
task's first instruction finds its buffer mapped and the first syscall's
commit starts from an empty ledger.  A fifth refusal: a boot that owes writes
on a machine that performs none (`machine = none`, the host and simulation
entries) is refused (`unperformedBootPhysicalWritesBootError`), never
installed with its writes dropped.  Inlined, with `bootAndInitialisePlatform`,
so each caller's `machine` is a constructor the match reduces at compile time:
a hardware entry calls the HAL's performer directly, and a host or simulation
entry links no HAL symbol. -/
@[inline] def bootAndInitialiseFromPlatformOn
    (machine : Option (Architecture.PhysicalWriteLedger → BaseIO Unit))
    (cores : List SeLe4n.Kernel.Concurrency.CoreId)
    (config : PlatformConfig)
    (ctx : LabelingContext) :
    BaseIO (Except String SystemState) := do
  if isInsecureDefaultContext ctx then
    pure (Except.error insecureLabelingContextBootError)
  else
    match bootFromPlatformCheckedStartedFor cores config with
    | Except.error e => pure (Except.error e)
    | Except.ok ist =>
      if declaredWitnessesInstalled ist.state ctx then
        if notificationLabelsCoherent ist.state ctx then
          match machine with
          | some perform =>
            perform ist.state.drainedPhysicalWrites
            let st := (drainBootPhysicalWrites ist).state
            initialiseKernelState st
            initialiseKernelLabelingContext ctx
            pure (Except.ok st)
          | none =>
            if ist.state.drainedPhysicalWrites.count == 0 then
              let st := (drainBootPhysicalWrites ist).state
              initialiseKernelState st
              initialiseKernelLabelingContext ctx
              pure (Except.ok st)
            else
              pure (Except.error unperformedBootPhysicalWritesBootError)
        else
          pure (Except.error incoherentNotificationLabelsBootError)
      else
        pure (Except.error uninstalledSeparationWitnessBootError)

/-- **An accepted boot installs a coherent state.**  The wrapper installs
`(drainBootPhysicalWrites ist).state` only on the arm where
`notificationLabelsCoherent ist.state ctx` held, and draining the ledger writes
no object, so the state the first syscall runs on has every notification's
queued waiters and bound thread at the notification's label. -/
theorem drainBootPhysicalWrites_notificationLabelsCoherent (ist : IntermediateState)
    (ctx : LabelingContext) (h : notificationLabelsCoherent ist.state ctx = true) :
    notificationLabelsCoherent (drainBootPhysicalWrites ist).state ctx = true := h

/-- WS-SX SX21 (D46): **an accepted boot installs the labels every entry
carries** — the coherence the boot checks implies the label agreement
(`notificationLabelsCoherent_agree`), the notification half of
`QueueLabelsStage`'s domain, so the first entry starts inside it. -/
theorem drainBootPhysicalWrites_notificationLabelsAgree (ist : IntermediateState)
    (ctx : LabelingContext) (h : notificationLabelsCoherent ist.state ctx = true) :
    notificationLabelsAgree ctx (drainBootPhysicalWrites ist).state :=
  notificationLabelsCoherent_agree (drainBootPhysicalWrites_notificationLabelsCoherent ist ctx h)

/-- **A boot state that is not coherent is refused before any install**: when
the checked boot accepts the configuration and its witnesses are installed, but
some notification queues or binds a thread of another label, the wrapper is the
coherence refusal and nothing else — no physical write is performed and neither
the kernel state nor the labeling context is installed. -/
theorem bootAndInitialiseFromPlatformOn_incoherent
    (machine : Option (Architecture.PhysicalWriteLedger → BaseIO Unit))
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ctx : LabelingContext) (ist : IntermediateState)
    (hSecure : isInsecureDefaultContext ctx = false)
    (hBoot : bootFromPlatformCheckedStartedFor cores config = Except.ok ist)
    (hWitness : declaredWitnessesInstalled ist.state ctx = true)
    (hIncoherent : notificationLabelsCoherent ist.state ctx = false) :
    bootAndInitialiseFromPlatformOn machine cores config ctx =
      pure (Except.error incoherentNotificationLabelsBootError) := by
  unfold bootAndInitialiseFromPlatformOn
  simp only [hSecure, hBoot, hWitness, hIncoherent, Bool.false_eq_true, ↓reduceIte]

/-- **PR #889 review round 22**: the cores a configuration declares.

`bootAndInitialiseFromPlatform` used `allCores` unconditionally while
`applyMachineConfig` installed `config.machineConfig.declaredCoreCount` into the
machine — two answers to one question, and on a narrow configuration they
disagreed: a TCB pinned to core 3 passed `bootAffinitiesDeclared allCores`, the
boot succeeded, and the installed machine said only core 0 existed, so the
thread's first resume or wake queued it on a PE the configuration does not have.
That is the round-20 relation (the boot's core set and the machine's PE count are
one fact) at the one entry that had no binding to tie them together.

So the wrapper derives its list from the configuration instead of naming one.
A count above the model's width is clamped, which is the fail-closed direction:
`allCores.take n` with `n > numCores` is `allCores`, so a nonsense count widens
to the model rather than producing a list with members the `Vector`-shaped
per-core state has no slots for. -/
def declaredCoresOfConfig (config : PlatformConfig) :
    List SeLe4n.Kernel.Concurrency.CoreId :=
  SeLe4n.Kernel.Concurrency.allCores.take config.machineConfig.declaredCoreCount

/-- The derivation is the identity on a full-width configuration, so every
existing caller, fixture and theorem about the all-cores boot is unchanged. -/
theorem declaredCoresOfConfig_allCores (config : PlatformConfig)
    (h : config.machineConfig.declaredCoreCount = SeLe4n.Kernel.Concurrency.numCores) :
    declaredCoresOfConfig config = SeLe4n.Kernel.Concurrency.allCores := by
  unfold declaredCoresOfConfig
  rw [h, ← SeLe4n.Kernel.Concurrency.allCores_length, List.take_length]

/-- ...and it never names a core the model does not have. -/
theorem declaredCoresOfConfig_length_le (config : PlatformConfig) :
    (declaredCoresOfConfig config).length ≤ SeLe4n.Kernel.Concurrency.numCores := by
  unfold declaredCoresOfConfig
  rw [List.length_take, SeLe4n.Kernel.Concurrency.allCores_length]
  exact Nat.min_le_right _ _

/-- WS-RC R2.A.3 / **WS-RR RR5.2, RR5.3**: Boot wrapper that validates the
    deployment labeling context, runs `bootFromPlatformChecked`, installs the
    resulting `SystemState` into `kernelStateRef` and the context into
    `kernelLabelingContextRef`.

On a hardware build the Rust HAL's kernel-init path calls this
function exactly once after low-level (assembly + Rust) init; the
returned `SystemState` is then live in `kernelStateRef` for every
subsequent SVC entry.  On a simulation build the function is a no-op
beyond what the boot entry already does — `MainTraceHarness`
keeps using `bootFromPlatformChecked` directly because every test path
threads state explicitly.

**WS-RR RR5.14 — the boot entry is now `bootFromPlatformCheckedWithIdleThreads`.**
It used to be `bootFromPlatformChecked`, which installs no idle threads at all:
`currentOnCore c = none` on every core and `getTcb? (idleThreadId c) = none`, so
`idleDispatchableOnCore` was `false` everywhere and `idleFallbackOnCore` took its
`setCurrentOnCore c none` arm — every core would stall with nothing to run at its
first scheduling point.  Meanwhile SM5.J's `schedulerNoStall_smp` and the
`no_starvation_under_smp` capstone both take `hIdle : ∀ c,
idleDispatchableOnCore st c = true` **by hypothesis**, which no state without
idle TCBs satisfies.

The new entry is a thin composition over `bootFromPlatformChecked` — same
validation, same rejections, the seven results characterizing it unchanged — that
folds a per-core idle store over `allCores`.  The idle threads are on no run
queue (seL4's posture): each core runs its idle thread from the selection
fallback when its queue is empty.  The hypothesis is discharged from the state
the kernel actually comes up in
(`bootFromPlatformCheckedWithIdleThreads_idleDispatchableOnCore`).

**WS-BP BP7.11 — and then starts the configuration's initial threads.**  The idle
stage installs every configured thread `.Inactive`, so until BP7.11 no deployment
thread ever ran.  The wrapper now runs `bootFromPlatformCheckedStartedFor`: the
idle-storing boot, then each thread `PlatformConfig.initialThreads` names
started through the kernel model's own start (`Kernel.startInitialThreadOnCore`)
— `.Ready`, on its home core's run queue, no current slot set — refusing the boot
for a named thread it cannot start.  With no named thread the stage is the idle
boot verbatim (`bootFromPlatformCheckedStartedFor_of_nil`); a platform binding
names its labeling's two separation witnesses (`bindPlatformConfig`).

**RR5.2 — the labeling context is mandatory.**  It used to be
`ctx : Option LabelingContext := none`, and on the `none` path the wrapper
installed the boot state and left whatever the labeling reference already held
— which was `testLabelingContext`, an all-public-except-the-sentinel policy the
pre-RR5 guard admitted.  A hardware boot that simply did not pass a context
therefore came up with information-flow enforcement vacuous, silently.  The
argument now has no default, so "no context" is not expressible.

**RR5.3 — an inadmissible context fails the boot closed.**  Making the argument
mandatory removes *absence*; it does not remove a caller passing
`defaultLabelingContext` or any other labeling with no real separation.  The
wrapper therefore runs the same guard `syscallEntryChecked` runs
(`isInsecureDefaultContext`) **before** committing anything, and refuses with
`insecureLabelingContextBootError`.  Ordering is load-bearing: the check
precedes `initialiseKernelState`, so a refused boot leaves *both* references
untouched — the kernel-state reference at `default : SystemState` and the
labeling reference at its fail-closed pre-boot value — rather than leaving a
live post-boot state paired with a policy that enforces nothing.

Returns the post-boot state on success, or an error string on failure: the boot
error from `bootFromPlatformChecked` (which the started entry forwards verbatim —
`bootFromPlatformCheckedStartedFor_rejects_invalid`),
`unstartableInitialThreadBootError`, or `insecureLabelingContextBootError`.
Neither IO.Ref is updated on either failure path — callers can detect the
failure explicitly without seeing partial state. -/
def bootAndInitialiseFromPlatform
    (config : PlatformConfig)
    (ctx : LabelingContext) :
    BaseIO (Except String SystemState) :=
  bootAndInitialiseFromPlatformOn none (declaredCoresOfConfig config) config ctx

/-- PR #889 review round 7: the binding's own boot configuration — the caller's
initial objects under the **binding's** machine configuration and
boot VSpace root.

A `PlatformConfig`'s fields split in two.  The initial objects describe what
the boot image creates and only the caller can know (`initialObjects`); the
machine configuration and the boot VSpace root describe the hardware (`machineConfig`) and the platform-reserved
boot VSpace root (`bootVSpaceRoot`), which the binding already states
(`PlatformBinding.bindMachineConfig`, `PlatformBinding.bootVSpaceRoot`).  The
platform entry used to take the caller's word for the latter two, so a caller
could boot the RPi5 binding without its canonical root or under another
machine's address widths.  Applying the binding's values is the fail-safe
direction — a caller cannot make the hardware boot describe hardware it is not
running on — and it is what makes the checked boot's canonical-root theorems
theorems of the hardware boot rather than of a config a caller happened to
pass.  The projections below are definitional.

**PR #892 review round 2**: the machine configuration is the binding's, *bound
for the caller's account*: `bindMachineConfig config.machineConfig`.  The
caller's `machineConfig` does not become the hardware description — it selects
among the configurations the binding declares, which on the RPi5 are its RAM
variants (`rpi5BoundMachineConfig`), so a device tree's account of a 2 GiB
board boots the 2 GiB configuration and a caller that describes nothing boots
the smallest.  Round 7's guarantee is kept in the form that survives a family:
the bound configuration is a member of the binding's family whatever the caller
said (`rpi5BoundMachineConfig_mem_family`), and it declares the binding's PE
count (`bindPlatformConfig_declaredCoreCount`).

**WS-BP BP7.11**: the binding also names the threads its boot starts
(`PlatformBinding.initialThreads` — its labeling's two separation witnesses),
for the reason it names the root: which threads run first is a property of the
deployment the binding states, not of a caller's configuration, and deriving it
from the labeling makes the witnesses the guard is decided on the threads that
run (`bindPlatformConfig_initialThreads`).

**WS-SX SX5.1**: and the root server's reservation
(`PlatformBinding.rootServerFor` of the caller's account), for the same reason:
which pages, ids and slots the root task's IPC buffer is built from is the
deployment's, cut from the RAM the binding maps for that account. -/
def bindPlatformConfig (platform : Type) [PlatformBinding platform]
    (config : PlatformConfig) : PlatformConfig :=
  { config with
    machineConfig := PlatformBinding.bindMachineConfig (platform := platform) config.machineConfig
    bootVSpaceRoot := PlatformBinding.bootVSpaceRoot (platform := platform)
    initialThreads := PlatformBinding.initialThreads (platform := platform)
    initialInterfaces := PlatformBinding.serviceInterfaces (platform := platform)
    rootServer := PlatformBinding.rootServerFor (platform := platform) config.machineConfig
    objIdRanges := PlatformBinding.objIdRanges (platform := platform)
    memoryPartitions := PlatformBinding.memoryPartitionsFor (platform := platform)
      config.machineConfig }

theorem bindPlatformConfig_machineConfig (platform : Type) [PlatformBinding platform]
    (config : PlatformConfig) :
    (bindPlatformConfig platform config).machineConfig =
      PlatformBinding.bindMachineConfig (platform := platform) config.machineConfig := rfl

/-- **PR #892 review round 2**: the bound configuration declares the binding's
PE count — the class obligation `bindMachineConfig_declaredCoreCount` at the
configuration the boot actually installs. -/
theorem bindPlatformConfig_declaredCoreCount (platform : Type) [PlatformBinding platform]
    (config : PlatformConfig) :
    (bindPlatformConfig platform config).machineConfig.declaredCoreCount =
      PlatformBinding.coreCount (platform := platform) :=
  PlatformBinding.bindMachineConfig_declaredCoreCount (platform := platform) config.machineConfig

/-- **PR #892 review round 2**: the live PE count of a state the platform boot
produces is the binding's `coreCount` — the theorem PR #889 review round 20
described in prose ("with the obligation discharged by every binding, the two
are the same number on any state this entry produces") and no statement
carried.  Read off the checked boot's `declaredCoreCount` link and the bound
configuration's obligation; `bootAndInitialisePlatform_eq_checked_boot` is what
says the platform entry runs exactly this checked boot. -/
theorem bootAndInitialisePlatform_checked_declaredCoreCount (platform : Type)
    [PlatformBinding platform] (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor
        (PlatformBinding.declaredCores (platform := platform))
        (bindPlatformConfig platform config) = .ok ist) :
    ist.state.machine.declaredCoreCount = PlatformBinding.coreCount (platform := platform) := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok _ _ ist h
  rw [linkBootCapabilities_machine, installRootServer_machine, installIrqNodes_machine, startInitialThreads_machine _ _ _ hStart,
    bootFromPlatformCheckedWithIdleThreadsFor_declaredCoreCount _ _ _ hBase]
  exact bindPlatformConfig_declaredCoreCount platform config

/-- WS-ZA ZA6.32: **the live interrupt-line count of a state the platform boot
produces is the bound configuration's**, so the interrupt entry and the
acknowledge refuse exactly the lines the board's configuration does not
have. -/
theorem bootAndInitialisePlatform_checked_interruptLineCount (platform : Type)
    [PlatformBinding platform] (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor
        (PlatformBinding.declaredCores (platform := platform))
        (bindPlatformConfig platform config) = .ok ist) :
    ist.state.machine.interruptLineCount =
      (bindPlatformConfig platform config).machineConfig.interruptLineCount := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok _ _ ist h
  rw [linkBootCapabilities_machine, installRootServer_machine, installIrqNodes_machine, startInitialThreads_machine _ _ _ hStart,
    bootFromPlatformCheckedWithIdleThreadsFor_interruptLineCount _ _ _ hBase]

/-- **WS-ZA ZA5.5**: the bound configuration installs the binding's service
    interfaces. -/
theorem bindPlatformConfig_initialInterfaces (platform : Type) [PlatformBinding platform]
    (config : PlatformConfig) :
    (bindPlatformConfig platform config).initialInterfaces =
      PlatformBinding.serviceInterfaces (platform := platform) := rfl

/-- **WS-BP BP7.11**: the bound configuration starts the binding's labeling's
two separation witnesses. -/
theorem bindPlatformConfig_initialThreads (platform : Type) [PlatformBinding platform]
    (config : PlatformConfig) :
    (bindPlatformConfig platform config).initialThreads =
      PlatformBinding.initialThreads (platform := platform) := rfl

theorem bindPlatformConfig_bootVSpaceRoot (platform : Type) [PlatformBinding platform]
    (config : PlatformConfig) :
    (bindPlatformConfig platform config).bootVSpaceRoot =
      PlatformBinding.bootVSpaceRoot (platform := platform) := rfl

theorem bindPlatformConfig_initialObjects (platform : Type) [PlatformBinding platform]
    (config : PlatformConfig) :
    (bindPlatformConfig platform config).initialObjects = config.initialObjects := rfl

/-- WS-RR RR5.2: boot under the **platform binding's own** labeling.

`bootAndInitialiseFromPlatform` takes the labeling as an argument, which is the
right shape for a caller that has one — the SD suite installs a dozen — and the
wrong shape for the hardware boot, where *which* labeling is a deployment
decision that should be made once, where the platform is described, and not
re-made by whoever writes the boot call.  `PlatformBinding.deploymentLabeling`
(`Platform/Contract.lean`) is that decision — the `DeploymentLabeling` *source*,
not a context — and this entry boots under `PlatformBinding.labeling`, the
constructor's output on it: the RPi5 binding's source is
`Kernel.confinedDeploymentLabeling rpi5UpperDomainBase rpi5LowerWitnessIndex …`, so its labeling is
`Kernel.confinedLabelingContext rpi5UpperDomainBase rpi5LowerWitnessIndex …`
(`Platform.RPi5.rpi5_deploymentLabeling`, by `rfl`); the simulation bindings'
source is `Kernel.harnessDeploymentLabeling`.

Because the binding stores the source, the guard's admission
(`PlatformBinding.labeling_admitted`) and the whole of `LabelingContextValid`
(`PlatformBinding.labeling_valid`) are theorems of every binding rather than
proofs each one carries, so the refusal arm of `bootAndInitialiseFromPlatform`
is unreachable from here — machine-checked as
`bootAndInitialisePlatform_eq_checked_boot`: this entry accepts and rejects
exactly what the started boot `bootFromPlatformCheckedStartedFor` does over the
binding's cores.

**The binding supplies the machine configuration and the boot VSpace root too**
(PR #889 review round 7).  This entry used to take the binding's cores and
labeling and pass the caller's `machineConfig` and `bootVSpaceRoot` through, so
an `RPi5Platform` boot with `bootVSpaceRoot := none`, or with a machine
configuration other than the BCM2712's, succeeded and left the live state
without the canonical ASID root, modelling a memory map and address widths the
hardware adapters do not have.  Those two fields are the binding's decisions in
exactly the sense the labeling and the cores are — made once, where the platform
is described — so the entry boots `bindPlatformConfig platform config`: the
caller's IRQ table and initial objects under the binding's boot VSpace root and
the machine configuration the binding binds for the caller's account
(`PlatformBinding.bindMachineConfig`, PR #892 review round 2 — on the RPi5, the
RAM variant the account covers).  The hardware entry `lean_kernel_main`
(`SeLe4n.Platform.RPi5.kernelMain`) calls `bootAndInitialiseRPi5`, the instance
of this entry fixed at `RPi5Platform`, through `bootAndInitialiseRPi5OrHalt`. -/
@[inline] def bootAndInitialisePlatform (platform : Type) [PlatformBinding platform]
    (machine : Option (Architecture.PhysicalWriteLedger → BaseIO Unit))
    (config : PlatformConfig) : BaseIO (Except String SystemState) :=
  bootAndInitialiseFromPlatformOn machine (PlatformBinding.declaredCores (platform := platform))
    (bindPlatformConfig platform config) (PlatformBinding.labeling (platform := platform))

/-- PR #889 review round 7: **the hardware boot entry** — `bootAndInitialisePlatform`
fixed at `RPi5Platform`, so the platform is a definition rather than an argument
the exported entry could vary.

The boot-entry contract (`SeLe4n/Testing/BootEntryContract.lean`, since PR #889
review round 17; `scripts/check_kernel_entry_exports.py` before it) holds
whichever declaration carries `@[export lean_kernel_main]` to executing *this*
function, through its halting wrapper, and no other kernel-state installer.  With the generic entry as the callee the
gate never inspected the platform argument, so an entry executing
`bootAndInitialisePlatform SimSingleCorePlatform config` — the harness labeling
and a single idle thread, on an image whose Rust boot releases four PEs —
satisfied it.  Here the platform cannot be chosen at all. -/
def bootAndInitialiseRPi5 (config : PlatformConfig) : BaseIO (Except String SystemState) :=
  bootAndInitialisePlatform SeLe4n.Platform.RPi5.RPi5Platform (some completePhysicalWrites) config

/-- PR #889 review round 7: the hardware entry is the generic one at the RPi5
binding — definitional, so every theorem about `bootAndInitialisePlatform` at
`RPi5Platform` is a theorem about the hardware entry. -/
theorem bootAndInitialiseRPi5_eq (config : PlatformConfig) :
    bootAndInitialiseRPi5 config =
      bootAndInitialisePlatform SeLe4n.Platform.RPi5.RPi5Platform (some completePhysicalWrites) config := rfl

/-- **PR #889 review round 17: the hardware boot entry's only correct call.**

`bootAndInitialiseRPi5` returns `Except String SystemState`: on `.error` it has
installed *nothing*, so a caller that ignores the result returns to the Rust
boot path with no kernel state and the image idles as though it had booted —
the fail-open direction on the one call that decides whether the kernel exists.
The handling is the same on every failure and there is exactly one right answer
to it, so it belongs here rather than in the caller.

This is what `lean_kernel_main` reaches (`SeLe4n.Platform.RPi5.kernelMain`, WS-BP
BP4.1), through the device-tree wrapper below since BP4.4, on the deployment's
configuration for the board the device tree describes.  Making the failure handling a
*definition* is what lets the contract on that entry be decided by the
elaborator (`SeLe4n/Testing/BootEntryContract.lean`): "the entry calls this
constant, and no path from it installs kernel state except through it" is a
question about resolved constants, where "the entry's `.error` arm ends in a
halt" was a question about Lean syntax that eight review rounds of regular
expressions failed to answer. -/
def bootAndInitialiseRPi5OrHalt (config : PlatformConfig) : BaseIO Unit := do
  match ← bootAndInitialiseRPi5 config with
  | .ok _ => pure ()
  | .error _ => ffiFatalHaltAll

/-- **A boot that commits and returns `.ok` never halts**: the halting boot is
    its commit.  Stated over the commit's three steps as variables, so a
    deployment instantiates it without the kernel evaluating its boot state. -/
theorem bootAndInitialiseRPi5OrHalt_of_ok {config : PlatformConfig} {a b c : BaseIO Unit}
    {z : SystemState} (h : bootAndInitialiseRPi5 config = (do a; b; c; pure (Except.ok z))) :
    bootAndInitialiseRPi5OrHalt config = (do a; b; c) := by
  unfold bootAndInitialiseRPi5OrHalt
  rw [h]
  rfl

-- ============================================================================
-- WS-RR RR7.27 — the DTB-driven hardware boot
--
-- Register §6 finding 46's consumer: the path from a bootloader's flattened
-- device tree to the checked RPi5 boot.  `DeviceTree.fromDtbFull` had no
-- caller at all; this is its production one.
--
-- Everything here is a function of *data*.  The blob arrives as a `ByteArray`
-- rather than as the raw `dtb_ptr` `rust_boot_main` holds: the HAL copies it
-- onto the kernel's Lean heap (WS-BP BP4.3, `lean_entry::enter_lean_kernel`),
-- and `lean_kernel_main` (`RPi5.kernelMain`) is this wrapper on that copy
-- (BP4.4).  Keeping the one read on the Rust side means the whole decision —
-- parse, check the board against the binding, boot or halt — is decidable here
-- and testable without a runtime.
-- ============================================================================

/-- **WS-RR RR7.27**: why a DTB-driven boot refused.

Distinct from the boot's own `String` errors because the two are refused at
different places for different reasons: these say the *board* is not the one
this image was built for, before any kernel state is considered. -/
inductive DeviceTreeBootRefusal where
  /-- The blob is not a well-formed flattened device tree, or carries no
      `/memory` node the parser accepts. -/
  | unparseableBlob (reason : SeLe4n.Platform.DeviceTreeParseError)
  /-- The blob parsed, but the board it describes does not have the RAM and
      MMIO the platform binding declares. -/
  | boardDoesNotMatchBinding
  deriving Repr

/-- **WS-RR RR7.27**: the pure half of the DTB-driven RPi5 boot — parse the
blob, check the board against the binding, and produce the configuration the
checked boot runs on.

The device tree does **not** get to describe the hardware the kernel programs:
`bindPlatformConfig` binds the binding's own machine configuration, and
`bootAndInitialisePlatform_eq_checked_boot` is what says so.  Its role is the
check — an image built for the BCM2712 that finds itself on a board whose
device tree does not cover the binding's RAM and MMIO refuses here, rather than
programming peripherals that are not there.  Both halves are checked: the RAM
against the `.ram` regions of the configuration the binding will install, the
MMIO against `RPi5.requiredMmioWindows` — the PL011, the GIC distributor and the GIC
CPU interface, which is the granularity a device tree discovers peripherals at.

**PR #892 review round 2**: the RAM is validated against the **detected
variant**, not the fixed 4 GiB map.  The RPi5 ships in 1, 2, 4, 8 and 16 GiB
(`rpi5Variants`), and checking every board against `rpi5MachineConfig` refused
the 1 and 2 GiB boards outright.  The configuration checked here is
`rpi5BoundMachineConfig dt.machineConfig` — the very function the binding's
`bindMachineConfig` installs for this account — so the variant validated and
the variant booted are one value (`rpi5PlatformConfigFromDtb_ok_binds_detected_variant`),
and by `rpi5BoundMachineConfig_covered_iff` the check passes exactly when the
board covers *some* variant: a board below the smallest, or with its RAM at a
foreign base, is refused (`rpi5PlatformConfigFromDtb_refuses_uncovered_family`),
and an accepted board boots on the largest variant it covers.

**WS-BP BP4.7**: the initial objects are a **function of the variant**
(`initialObjectsFor`), applied to the very `rpi5VariantFor dt.machineConfig`
whose map the check just read.  The objects a deployment hands out include
untypeds over the board's RAM, and which RAM a board has is exactly what the
parse decides, so a fixed object list either describes the smallest board on
every board — leaving the rest mapped and unowned — or describes RAM a smaller
board lacks.  A caller whose objects do not depend on the board passes a
constant function. -/
def rpi5PlatformConfigFromDtb (blob : ByteArray)
    (initialObjectsFor : SeLe4n.Platform.RPi5.BCM2712Config →
      List SeLe4n.Platform.Boot.ObjectEntry)
    (bootVSpaceRoot : Option SeLe4n.Platform.Boot.BootVSpaceRootEntry) :
    Except DeviceTreeBootRefusal SeLe4n.Platform.Boot.PlatformConfig :=
  match SeLe4n.Platform.DeviceTree.fromDtbFull blob
      SeLe4n.Platform.RPi5.rpi5MachineConfig.physicalAddressWidth with
  | .error e => .error (.unparseableBlob e)
  | .ok dt =>
      if SeLe4n.Platform.Boot.deviceTreeCoversMachineConfig dt
            (SeLe4n.Platform.RPi5.rpi5BoundMachineConfig dt.machineConfig)
          && SeLe4n.Platform.Boot.deviceTreeCoversMmioRegions dt
            SeLe4n.Platform.RPi5.requiredMmioWindows then
        .ok (SeLe4n.Platform.Boot.PlatformConfig.fromDeviceTree dt
          (initialObjectsFor (SeLe4n.Platform.RPi5.rpi5VariantFor dt.machineConfig))
          bootVSpaceRoot)
      else
        .error .boardDoesNotMatchBinding

/-- **WS-BP BP4.6**: map every extension of the verified board's RAM, in order.

The extensions are `rpi5BootRamExtensionsFor` of the accepted configuration's
board account: the RAM regions, outside the kernel's reserved extent (WS-BP
BP7.10), of the configuration the binding installs for that account — the same variant whose memory map the
boot state carries (`rpi5BootRamExtensionsFor_eq`), so the RAM the HAL maps and
the RAM the kernel's model declares are one map.  `mem_bootRamExtensionsOf`
proves every extension is RAM of that map and `bootRamExtensionsOf_covers`
that every RAM address of it outside the kernel's extent is in some extension;
`rpi5BootRamExtensions_admissible` that each is one the HAL accepts.

**WS-UC UC5**: each extension's top is then reserved for the region map
(`ffiReserveRegionMap`).  Its untyped covers the rest (`untypedExtentsOf`: the
last extension's untyped stops below the root server's reservation too, WS-SX
SX5.1), so the map lies in mapped RAM that no capability names, and the map
describes exactly the RAM the untypeds cover. -/
def extendBootRamMap (extensions : List (Nat × Nat)) : BaseIO Unit :=
  (extensions.zip (untypedExtentsOf extensions)).forM fun (e, u) => do
    ffiExtendBootRamMap (UInt64.ofNat e.1) (UInt64.ofNat e.2)
    ffiReserveRegionMap (UInt64.ofNat u.1) (UInt64.ofNat u.2)
      (UInt64.ofNat (regionMapBaseOf e))

/-- **WS-RR RR7.27**: the DTB-driven hardware boot, with its failure handled.

Composed so that every accepting path goes through
`bootAndInitialiseRPi5OrHalt` — the checked platform boot at the RPi5 binding
with its own failure handled — and every refusing path halts every PE
(`ffiFatalHaltAll`, the system barrier a boot-fatal refusal takes).  That is
the same disposition a refused boot already had, extended to the two ways a
device tree can refuse one: an unparseable blob and a board that is not this
image's.

This is the wrapper `SeLe4n/Testing/BootEntryContract.lean` anticipated by
name when it said the kernel supplies one rather than letting the boot entry
carry an effectful prologue, and since WS-BP BP4.4 it is that contract's
`approvedBootCall`: `lean_kernel_main` is this wrapper on the firmware's blob,
which the HAL copies into a `ByteArray` on the kernel's Lean heap (BP4.3).

**WS-BP BP4.6, BP7.10**: an accepted board's RAM outside the kernel's reserved
extent — the first gigabyte's part the firmware reports, and everything above
the gigabyte — is mapped first (`extendBootRamMap`), before the boot state is installed — the variant is
known from the verified parse and from nothing earlier, and every secondary is
still parked, so the boot tables have one writer.  The install then boots on the
same variant.

**WS-BP BP4.7**: and the objects it boots are that variant's
(`rpi5PlatformConfigFromDtb`'s `initialObjectsFor`), so the RAM the HAL maps
and the untypeds that describe it are read off one configuration. -/
def bootAndInitialiseRPi5FromDtbOrHalt (blob : ByteArray)
    (initialObjectsFor : SeLe4n.Platform.RPi5.BCM2712Config →
      List SeLe4n.Platform.Boot.ObjectEntry)
    (bootVSpaceRoot : Option SeLe4n.Platform.Boot.BootVSpaceRootEntry) : BaseIO Unit :=
  match rpi5PlatformConfigFromDtb blob initialObjectsFor bootVSpaceRoot with
  | .error _ => ffiFatalHaltAll
  | .ok config => do
      extendBootRamMap (SeLe4n.Platform.RPi5.rpi5BootRamExtensionsFor config.machineConfig)
      bootAndInitialiseRPi5OrHalt config

/-- **WS-RR RR7.27**: an unparseable blob boots nothing — it parks the PE
rather than falling through to a boot on a default configuration. -/
theorem bootAndInitialiseRPi5FromDtbOrHalt_unparseable (blob : ByteArray)
    (initialObjectsFor : SeLe4n.Platform.RPi5.BCM2712Config →
      List SeLe4n.Platform.Boot.ObjectEntry)
    (bootVSpaceRoot : Option SeLe4n.Platform.Boot.BootVSpaceRootEntry)
    (e : DeviceTreeBootRefusal)
    (h : rpi5PlatformConfigFromDtb blob initialObjectsFor bootVSpaceRoot = .error e) :
    bootAndInitialiseRPi5FromDtbOrHalt blob initialObjectsFor bootVSpaceRoot
      = ffiFatalHaltAll := by
  unfold bootAndInitialiseRPi5FromDtbOrHalt
  rw [h]

/-- **WS-RR RR7.27**: an accepted board boots through the checked entry and
nothing else — the property that makes this wrapper safe to name from the boot
entry contract.  **WS-BP BP4.6**: preceded by mapping that board's RAM outside
the kernel's reserved extent (WS-BP BP7.10), and by nothing else. -/
theorem bootAndInitialiseRPi5FromDtbOrHalt_accepted (blob : ByteArray)
    (initialObjectsFor : SeLe4n.Platform.RPi5.BCM2712Config →
      List SeLe4n.Platform.Boot.ObjectEntry)
    (bootVSpaceRoot : Option SeLe4n.Platform.Boot.BootVSpaceRootEntry)
    (config : SeLe4n.Platform.Boot.PlatformConfig)
    (h : rpi5PlatformConfigFromDtb blob initialObjectsFor bootVSpaceRoot = .ok config) :
    bootAndInitialiseRPi5FromDtbOrHalt blob initialObjectsFor bootVSpaceRoot
      = (do
          extendBootRamMap (SeLe4n.Platform.RPi5.rpi5BootRamExtensionsFor config.machineConfig)
          bootAndInitialiseRPi5OrHalt config) := by
  unfold bootAndInitialiseRPi5FromDtbOrHalt
  rw [h]

/-- **WS-RR RR7.27**: a board the device tree does not describe as covering the
binding's declared RAM and MMIO is refused, whatever else the blob says. -/
theorem rpi5PlatformConfigFromDtb_refuses_foreign_board (blob : ByteArray)
    (initialObjectsFor : SeLe4n.Platform.RPi5.BCM2712Config →
      List SeLe4n.Platform.Boot.ObjectEntry)
    (bootVSpaceRoot : Option SeLe4n.Platform.Boot.BootVSpaceRootEntry)
    (dt : SeLe4n.Platform.DeviceTree)
    (hParse : SeLe4n.Platform.DeviceTree.fromDtbFull blob
      SeLe4n.Platform.RPi5.rpi5MachineConfig.physicalAddressWidth = .ok dt)
    (hCover : SeLe4n.Platform.Boot.deviceTreeCoversMachineConfig dt
      (SeLe4n.Platform.RPi5.rpi5BoundMachineConfig dt.machineConfig) = false) :
    rpi5PlatformConfigFromDtb blob initialObjectsFor bootVSpaceRoot
      = .error .boardDoesNotMatchBinding := by
  unfold rpi5PlatformConfigFromDtb
  rw [hParse]
  simp [hCover]

/-- **PR #892 review round 2**: a board whose account covers **no** variant of
the family — below the smallest, or with its RAM somewhere the BCM2712 does not
put it — is refused: the bound configuration is then a member the board does
not cover (`rpi5BoundMachineConfig_covered_iff`), and the check is that
member's.  This is the form the finding's negative takes now that a 1 GiB board
is accepted: what a short board is short *of* is the smallest variant. -/
theorem rpi5PlatformConfigFromDtb_refuses_uncovered_family (blob : ByteArray)
    (initialObjectsFor : SeLe4n.Platform.RPi5.BCM2712Config →
      List SeLe4n.Platform.Boot.ObjectEntry)
    (bootVSpaceRoot : Option SeLe4n.Platform.Boot.BootVSpaceRootEntry)
    (dt : SeLe4n.Platform.DeviceTree)
    (hParse : SeLe4n.Platform.DeviceTree.fromDtbFull blob
      SeLe4n.Platform.RPi5.rpi5MachineConfig.physicalAddressWidth = .ok dt)
    (hNone : ∀ v ∈ SeLe4n.Platform.RPi5.rpi5Variants,
      SeLe4n.Platform.Boot.machineConfigCovers dt.machineConfig
        (SeLe4n.Platform.RPi5.rpi5MachineConfigForVariant
          { v with lowRamTop := SeLe4n.Platform.RPi5.rpi5LowRamTopFor dt.machineConfig }) = false) :
    rpi5PlatformConfigFromDtb blob initialObjectsFor bootVSpaceRoot
      = .error .boardDoesNotMatchBinding := by
  apply rpi5PlatformConfigFromDtb_refuses_foreign_board blob initialObjectsFor
    bootVSpaceRoot dt hParse
  rw [SeLe4n.Platform.Boot.deviceTreeCoversMachineConfig_eq]
  cases hCov : SeLe4n.Platform.Boot.machineConfigCovers dt.machineConfig
      (SeLe4n.Platform.RPi5.rpi5BoundMachineConfig dt.machineConfig) with
  | false => rfl
  | true =>
      obtain ⟨v, hv, hc⟩ :=
        (SeLe4n.Platform.RPi5.rpi5BoundMachineConfig_covered_iff dt.machineConfig).mp hCov
      rw [hNone v hv] at hc
      exact absurd hc Bool.false_ne_true

/-- **WS-RR RR7.27**: and a board whose device tree discovered none of the MMIO
the binding programs is refused too — the half a RAM-only check would miss. -/
theorem rpi5PlatformConfigFromDtb_refuses_missing_mmio (blob : ByteArray)
    (initialObjectsFor : SeLe4n.Platform.RPi5.BCM2712Config →
      List SeLe4n.Platform.Boot.ObjectEntry)
    (bootVSpaceRoot : Option SeLe4n.Platform.Boot.BootVSpaceRootEntry)
    (dt : SeLe4n.Platform.DeviceTree)
    (hParse : SeLe4n.Platform.DeviceTree.fromDtbFull blob
      SeLe4n.Platform.RPi5.rpi5MachineConfig.physicalAddressWidth = .ok dt)
    (hMmio : SeLe4n.Platform.Boot.deviceTreeCoversMmioRegions dt
      SeLe4n.Platform.RPi5.requiredMmioWindows = false) :
    rpi5PlatformConfigFromDtb blob initialObjectsFor bootVSpaceRoot
      = .error .boardDoesNotMatchBinding := by
  unfold rpi5PlatformConfigFromDtb
  rw [hParse]
  simp [hMmio]

/-- **WS-BP BP4.4**: every configuration the bridge accepts *is* the device
tree's account wrapped around the caller's half — the IRQ table, the objects and
the boot root the caller passed, and the parsed tree's machine configuration.
The inverse of `rpi5PlatformConfigFromDtb_ok_machineConfig`: that one says what
an accepted blob produces, this one says an accepted result was produced that
way, which is what lets a theorem about the hardware entry name the
configuration it boots without re-running the parse. -/
theorem rpi5PlatformConfigFromDtb_ok_eq_fromDeviceTree (blob : ByteArray)
    (initialObjectsFor : SeLe4n.Platform.RPi5.BCM2712Config →
      List SeLe4n.Platform.Boot.ObjectEntry)
    (bootVSpaceRoot : Option SeLe4n.Platform.Boot.BootVSpaceRootEntry)
    (config : SeLe4n.Platform.Boot.PlatformConfig)
    (h : rpi5PlatformConfigFromDtb blob initialObjectsFor bootVSpaceRoot = .ok config) :
    ∃ dt, SeLe4n.Platform.DeviceTree.fromDtbFull blob
        SeLe4n.Platform.RPi5.rpi5MachineConfig.physicalAddressWidth = .ok dt ∧
      config = SeLe4n.Platform.Boot.PlatformConfig.fromDeviceTree dt
          (initialObjectsFor (SeLe4n.Platform.RPi5.rpi5VariantFor dt.machineConfig))
        bootVSpaceRoot := by
  unfold rpi5PlatformConfigFromDtb at h
  cases hParse : SeLe4n.Platform.DeviceTree.fromDtbFull blob
      SeLe4n.Platform.RPi5.rpi5MachineConfig.physicalAddressWidth with
  | error e =>
      rw [hParse] at h
      cases h
  | ok dt =>
      rw [hParse] at h
      dsimp only at h
      split at h
      · injection h with hConfig
        exact ⟨dt, rfl, hConfig.symm⟩
      · cases h

/-- **WS-RR RR7.27**: and an accepted one carries the device tree's own machine
configuration into the config — which `bindPlatformConfig` then replaces with
the binding's, so the board's account is a *check* and never the hardware
description the kernel programs. -/
theorem rpi5PlatformConfigFromDtb_ok_machineConfig (blob : ByteArray)
    (initialObjectsFor : SeLe4n.Platform.RPi5.BCM2712Config →
      List SeLe4n.Platform.Boot.ObjectEntry)
    (bootVSpaceRoot : Option SeLe4n.Platform.Boot.BootVSpaceRootEntry)
    (dt : SeLe4n.Platform.DeviceTree)
    (hParse : SeLe4n.Platform.DeviceTree.fromDtbFull blob
      SeLe4n.Platform.RPi5.rpi5MachineConfig.physicalAddressWidth = .ok dt)
    (hCover : SeLe4n.Platform.Boot.deviceTreeCoversMachineConfig dt
      (SeLe4n.Platform.RPi5.rpi5BoundMachineConfig dt.machineConfig) = true)
    (hMmio : SeLe4n.Platform.Boot.deviceTreeCoversMmioRegions dt
      SeLe4n.Platform.RPi5.requiredMmioWindows = true) :
    rpi5PlatformConfigFromDtb blob initialObjectsFor bootVSpaceRoot
      = .ok (SeLe4n.Platform.Boot.PlatformConfig.fromDeviceTree dt
          (initialObjectsFor (SeLe4n.Platform.RPi5.rpi5VariantFor dt.machineConfig))
          bootVSpaceRoot) := by
  unfold rpi5PlatformConfigFromDtb
  rw [hParse]
  simp [hCover, hMmio]

/-- **PR #892 review round 2 — the relation the round asks for**: on every
configuration the bridge accepts, the machine configuration the hardware boot
installs is the variant the board's account selected **and the board covers
it**.  The first half is `bindPlatformConfig` at the RPi5 binding on the
device tree's own account (`PlatformConfig.fromDeviceTree` carries it through
unchanged); the second is the check the bridge just passed, stated on the same
function.  Validation and installation cannot name different variants, because
there is one function and it is named twice. -/
theorem rpi5PlatformConfigFromDtb_ok_binds_detected_variant (blob : ByteArray)
    (initialObjectsFor : SeLe4n.Platform.RPi5.BCM2712Config →
      List SeLe4n.Platform.Boot.ObjectEntry)
    (bootVSpaceRoot : Option SeLe4n.Platform.Boot.BootVSpaceRootEntry)
    (config : SeLe4n.Platform.Boot.PlatformConfig)
    (h : rpi5PlatformConfigFromDtb blob initialObjectsFor bootVSpaceRoot = .ok config) :
    (bindPlatformConfig SeLe4n.Platform.RPi5.RPi5Platform config).machineConfig =
        SeLe4n.Platform.RPi5.rpi5BoundMachineConfig config.machineConfig ∧
    SeLe4n.Platform.Boot.machineConfigCovers config.machineConfig
        (SeLe4n.Platform.RPi5.rpi5BoundMachineConfig config.machineConfig) = true := by
  refine ⟨rfl, ?_⟩
  unfold rpi5PlatformConfigFromDtb at h
  cases hParse : SeLe4n.Platform.DeviceTree.fromDtbFull blob
      SeLe4n.Platform.RPi5.rpi5MachineConfig.physicalAddressWidth with
  | error e =>
      rw [hParse] at h
      dsimp only at h
      cases h
  | ok dt =>
      rw [hParse] at h
      dsimp only at h
      by_cases hGuard :
          (SeLe4n.Platform.Boot.deviceTreeCoversMachineConfig dt
              (SeLe4n.Platform.RPi5.rpi5BoundMachineConfig dt.machineConfig)
            && SeLe4n.Platform.Boot.deviceTreeCoversMmioRegions dt
              SeLe4n.Platform.RPi5.requiredMmioWindows) = true
      · rw [if_pos hGuard] at h
        injection h with hConfig
        rw [← hConfig, SeLe4n.Platform.Boot.PlatformConfig.fromDeviceTree_machineConfig]
        rw [Bool.and_eq_true, SeLe4n.Platform.Boot.deviceTreeCoversMachineConfig_eq] at hGuard
        exact hGuard.1
      · rw [if_neg hGuard] at h
        cases h

/-- WS-RR RR5.2: under a binding's labeling the boot entry **cannot** be refused
    on the labeling — it is the checked idle boot followed by the two installs,
    and nothing else.  The proof is the binding-level admission theorem
    (`PlatformBinding.labeling_admitted`) rewriting the guard to `false`; there
    is no case analysis, because there is no case. -/
theorem bootAndInitialisePlatform_eq_checked_boot (platform : Type) [PlatformBinding platform]
    (perform : Architecture.PhysicalWriteLedger → BaseIO Unit) (config : PlatformConfig) :
    bootAndInitialisePlatform platform (some perform) config =
      (match bootFromPlatformCheckedStartedFor
          (PlatformBinding.declaredCores (platform := platform))
          (bindPlatformConfig platform config) with
        | Except.error e => pure (Except.error e)
        | Except.ok ist =>
            if declaredWitnessesInstalled ist.state (PlatformBinding.labeling (platform := platform)) then
              if notificationLabelsCoherent ist.state (PlatformBinding.labeling (platform := platform)) then do
                perform ist.state.drainedPhysicalWrites
                initialiseKernelState (drainBootPhysicalWrites ist).state
                initialiseKernelLabelingContext (PlatformBinding.labeling (platform := platform))
                pure (Except.ok (drainBootPhysicalWrites ist).state)
              else
                pure (Except.error incoherentNotificationLabelsBootError)
            else
              pure (Except.error uninstalledSeparationWitnessBootError)) := by
  unfold bootAndInitialisePlatform bootAndInitialiseFromPlatformOn
  rw [PlatformBinding.labeling_admitted]
  rfl

/-- PR #889 review round 3: on the Raspberry Pi 5 the checked platform boot's
idle install is the **all-cores** one — the binding declares every model core
(`rpi5_cores_eq_allCores`) — so the all-cores boot theorems (the characterised
queues, `threadStateConsistent`, the reservation) are theorems of the hardware
boot and not of a form it never runs. -/
theorem bootAndInitialisePlatform_rpi5_all_cores (config : PlatformConfig) :
    bootFromPlatformCheckedWithIdleThreadsFor
        (PlatformBinding.declaredCores (platform := SeLe4n.Platform.RPi5.RPi5Platform)) config =
      bootFromPlatformCheckedWithIdleThreads config := by
  rw [SeLe4n.Platform.RPi5.rpi5_cores_eq_allCores]
  exact bootFromPlatformCheckedWithIdleThreadsFor_allCores config

/-- PR #889 review round 7: the hardware boot carries the **canonical** RPi5
boot VSpace root and the binding's machine configuration whatever the caller's
config said — the bound config's two hardware fields are the binding's, by
definition.  **PR #892 review round 2**: the machine configuration is the
binding's *for the caller's account* — the member of `rpi5Variants` the
account selects (`rpi5BoundMachineConfig`), which is what lets a 1 GiB or
2 GiB board boot at all. -/
theorem bootAndInitialiseRPi5_bound_config (config : PlatformConfig) :
    (bindPlatformConfig SeLe4n.Platform.RPi5.RPi5Platform config).bootVSpaceRoot =
        some SeLe4n.Platform.RPi5.rpi5BootVSpaceRootEntry ∧
    (bindPlatformConfig SeLe4n.Platform.RPi5.RPi5Platform config).machineConfig =
        SeLe4n.Platform.RPi5.rpi5BoundMachineConfig config.machineConfig := ⟨rfl, rfl⟩

/-- **PR #892 review round 2, WS-BP BP7.10**: round 7's guarantee in the form
that survives a family — whatever the caller's configuration describes, the
hardware boot's machine configuration is an admissible cut of one of the RPi5's
declared variants: a member's RAM above the first gigabyte, and at most its
first gigabyte below.  A caller selects among them; it cannot describe hardware
outside them, and the first-gigabyte top only ever declares less than the
member. -/
theorem bootAndInitialiseRPi5_bound_config_mem_family (config : PlatformConfig) :
    ∃ v, v.Admissible ∧
      (bindPlatformConfig SeLe4n.Platform.RPi5.RPi5Platform config).machineConfig =
        SeLe4n.Platform.RPi5.rpi5MachineConfigForVariant v :=
  SeLe4n.Platform.RPi5.rpi5BoundMachineConfig_mem_family config.machineConfig

/-- **PR #892 review round 2**: a caller describing the canonical 4 GiB board
boots the canonical configuration — the pre-round behaviour on the account
every existing caller passes, kept. -/
theorem bootAndInitialiseRPi5_bound_config_canonical (config : PlatformConfig)
    (h : config.machineConfig = SeLe4n.Platform.RPi5.rpi5MachineConfig) :
    (bindPlatformConfig SeLe4n.Platform.RPi5.RPi5Platform config).machineConfig =
        SeLe4n.Platform.RPi5.rpi5MachineConfig := by
  rw [bindPlatformConfig_machineConfig, SeLe4n.Platform.RPi5.rpi5_bindMachineConfig, h]
  exact SeLe4n.Platform.RPi5.rpi5BoundMachineConfig_rpi5MachineConfig

/-- **PR #892 review round 2**: the bound configuration's PE count is the
BCM2712's four on every account — `bindPlatformConfig_declaredCoreCount` at the
hardware binding, which is what makes the round-20 affinity refusal read the
right number on every RPi5 variant. -/
theorem bootAndInitialiseRPi5_bound_config_declaredCoreCount (config : PlatformConfig) :
    (bindPlatformConfig SeLe4n.Platform.RPi5.RPi5Platform config).machineConfig.declaredCoreCount
      = 4 := rfl

/-- WS-ZA ZA6.32: the bound configuration's interrupt-line count is the
GIC-400's, `gicSpiCount + 32`, on every account and every RPi5 variant. -/
theorem bootAndInitialiseRPi5_bound_config_interruptLineCount (config : PlatformConfig) :
    (bindPlatformConfig SeLe4n.Platform.RPi5.RPi5Platform config).machineConfig.interruptLineCount
      = SeLe4n.Platform.RPi5.gicSpiCount + 32 := rfl

/-- WS-RC R2.B.1 helper: Write the FFI-passed register values into the
    given thread's TCB register file.

Mirrors what the ARM64 trap handler does on hardware: at SVC entry the
user's x0..x5, x6 (the reply register) and x7 (syscall number) are spilled into the current
thread's saved register context.  The `decodeSyscallArgsFromState`
function (called downstream by `syscallEntryChecked`) reads from this
register file via `readReg layout.capPtrReg`, etc.

The message info is not a separate input: `x1` populates the
`layout.msgInfoReg = ⟨1⟩` slot that `decodeMsgInfo` reads, and the
`msgInfo` `syscallEntryChecked` decodes is extracted from `x1`'s bit
pattern via `MessageInfo.decode`.  `syscallDispatchFromAbi` once took a
second `msgInfo` argument beside `x1` and guarded their equality; the
syscall entry (`syscallDispatchCrossCoreEntry`) read both from the one
trapped `x1`, so the guard was reachable only from a host test, and the
`v0.36.47` audit retired the parameter with it.

If the target object is not a TCB (or the lookup fails) the state is
returned unchanged — `syscallEntryChecked` will surface the error
(`.illegalState` or `.objectNotFound`) on the very next step.

The write is the typed in-place rewrite `SystemState.updateTcb` (`v0.35.69`):
the witnessed lookup around `rewriteObject`, so the spill rewrites the one TCB
the seam resolved and touches no bookkeeping, and is the identity on a miss. -/
noncomputable def writeFfiRegistersToTcb
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 : UInt64) : SystemState :=
  st.updateTcb tid fun tcb =>
    let layout := SeLe4n.arm64DefaultLayout
    let rf := tcb.registerContext
    -- x0 → capPtrReg (= ⟨0⟩); x1 → msgInfoReg (= ⟨1⟩) — `decodeMsgInfo`
    -- decodes the msgInfo from this slot via `MessageInfo.decode`.
    let rf := writeReg rf layout.capPtrReg     x0
    let rf := writeReg rf layout.msgInfoReg    x1
    let rf := writeReg rf ⟨2⟩                  x2
    let rf := writeReg rf ⟨3⟩                  x3
    let rf := writeReg rf ⟨4⟩                  x4
    let rf := writeReg rf ⟨5⟩                  x5
    -- x6 → replyReg (= ⟨6⟩), seL4-MCS `replyRegister`.
    let rf := writeReg rf layout.replyReg      x6
    let rf := writeReg rf layout.syscallNumReg (Syscall.wordOfNumber syscallId)
    { tcb with registerContext := rf }

/-- WS-ZA: the argument spill as a TCB update — `writeFfiRegistersToTcb`'s
function, named so its compiled form can apply it without calling the
definition it replaces. -/
def ffiRegisterSpill (syscallId : UInt32) (x0 x1 x2 x3 x4 x5 x6 : UInt64) (tcb : TCB) : TCB :=
  let layout := SeLe4n.arm64DefaultLayout
  let rf := tcb.registerContext
  let rf := writeReg rf layout.capPtrReg     x0
  let rf := writeReg rf layout.msgInfoReg    x1
  let rf := writeReg rf ⟨2⟩                  x2
  let rf := writeReg rf ⟨3⟩                  x3
  let rf := writeReg rf ⟨4⟩                  x4
  let rf := writeReg rf ⟨5⟩                  x5
  let rf := writeReg rf layout.replyReg      x6
  let rf := writeReg rf layout.syscallNumReg (Syscall.wordOfNumber syscallId)
  { tcb with registerContext := rf }

theorem writeFfiRegistersToTcb_eq_updateTcb (st : SystemState) (tid : SeLe4n.ThreadId)
    (syscallId : UInt32) (x0 x1 x2 x3 x4 x5 x6 : UInt64) :
    writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6 =
      st.updateTcb tid (ffiRegisterSpill syscallId x0 x1 x2 x3 x4 x5 x6) := rfl

/-- WS-ZA: the register file already holds the spill — `x0`–`x5`, the reply
register `x6` and the syscall's word in `x7` (seL4's negated number, WS-SX
SX7.2), read by field. -/
@[inline] def ffiRegistersHeld (rf : SeLe4n.RegisterFile) (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 : UInt64) : Bool :=
  rf.x0 == x0 && rf.x1 == x1 && rf.x2 == x2 && rf.x3 == x3 && rf.x4 == x4 &&
    rf.x5 == x5 && rf.x6 == x6 && rf.x7 == Syscall.wordOfNumber syscallId

/-- A spill the context already holds leaves the TCB as it is. -/
theorem ffiRegisterSpill_of_held (syscallId : UInt32) (x0 x1 x2 x3 x4 x5 x6 : UInt64)
    (tcb : TCB) (h : ffiRegistersHeld tcb.registerContext syscallId x0 x1 x2 x3 x4 x5 x6 = true) :
    ffiRegisterSpill syscallId x0 x1 x2 x3 x4 x5 x6 tcb = tcb := by
  simp only [ffiRegistersHeld, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have hw : ∀ (rf : SeLe4n.RegisterFile) (r : RegName) (v : UInt64),
      rf.word r.val = v → writeReg rf r v = rf := writeReg_of_word_eq
  unfold ffiRegisterSpill
  dsimp only
  rw [hw _ SeLe4n.arm64DefaultLayout.capPtrReg _ (by exact h0),
    hw _ SeLe4n.arm64DefaultLayout.msgInfoReg _ (by exact h1), hw _ ⟨2⟩ _ (by exact h2),
    hw _ ⟨3⟩ _ (by exact h3), hw _ ⟨4⟩ _ (by exact h4), hw _ ⟨5⟩ _ (by exact h5),
    hw _ SeLe4n.arm64DefaultLayout.replyReg _ (by exact h6),
    hw _ SeLe4n.arm64DefaultLayout.syscallNumReg _ (by exact h7)]

/-- WS-ZA: the compiled `writeFfiRegistersToTcb`.  Since every entry saves
the whole trapped frame first, the thread's context already holds the words
the spill writes, and the spill is then the state itself (when the object
table is below its resize threshold, where the insert it specifies is the
identity): no register file is copied and no slot rewritten.  Otherwise the
spill runs as specified. -/
def writeFfiRegistersToTcbImpl (st : SystemState) (tid : SeLe4n.ThreadId)
    (syscallId : UInt32) (x0 x1 x2 x3 x4 x5 x6 : UInt64) : SystemState :=
  match st.getTcb? tid with
  | some t =>
    if !(st.objects.size * 4 ≥ st.objects.capacity * 3) &&
        ffiRegistersHeld t.registerContext syscallId x0 x1 x2 x3 x4 x5 x6 then st
    else st.updateTcb tid (ffiRegisterSpill syscallId x0 x1 x2 x3 x4 x5 x6)
  | none => st.updateTcb tid (ffiRegisterSpill syscallId x0 x1 x2 x3 x4 x5 x6)

@[csimp] theorem writeFfiRegistersToTcb_eq_impl :
    @writeFfiRegistersToTcb = @writeFfiRegistersToTcbImpl := by
  funext st tid syscallId x0 x1 x2 x3 x4 x5 x6
  rw [writeFfiRegistersToTcb_eq_updateTcb]
  unfold writeFfiRegistersToTcbImpl
  split
  · next t hx =>
    split
    · next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
      have hObj : st.objects.get? tid.toObjId = some (.tcb t) :=
        (SystemState.getTcb?_eq_some_iff st tid t).mp hx
      rw [SystemState.updateTcb_eq_of_some hx, ffiRegisterSpill_of_held _ _ _ _ _ _ _ _ t hc.2,
        SeLe4n.Kernel.RobinHood.RHTable.insert_eq_self_of_get? _ _ _ hc.1 hObj]
    · rfl
  · rfl

/-- **A spill of words the context already holds reads back nothing new**: when
the thread's saved context holds the words (`ffiRegistersHeld`), every TCB
lookup after the spill is the lookup before it, whatever the object table's
fill.  The syscall entry's save puts the trapped frame in the caller's context
and the entry hands the spill that frame's own words, so this is the spill at
the entry (`syscallEntrySpill_getTcb?`). -/
theorem writeFfiRegistersToTcb_getTcb?_of_held (st : SystemState) (tid : SeLe4n.ThreadId)
    (syscallId : UInt32) (x0 x1 x2 x3 x4 x5 x6 : UInt64) (hInv : st.objects.invExt)
    (hHeld : ∀ tcb, st.getTcb? tid = some tcb →
      ffiRegistersHeld tcb.registerContext syscallId x0 x1 x2 x3 x4 x5 x6 = true)
    (t : SeLe4n.ThreadId) :
    (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6).getTcb? t = st.getTcb? t := by
  rw [writeFfiRegistersToTcb_eq_updateTcb]
  by_cases hk : tid.toObjId = t.toObjId
  · have hSame : ∀ s : SystemState, s.getTcb? t = s.getTcb? tid := fun s => by
      unfold SystemState.getTcb?; rw [hk]
    rw [hSame, hSame st, SystemState.updateTcb_getTcb?_self _ _ _ hInv]
    cases hT : st.getTcb? tid with
    | none => rfl
    | some tcb =>
      exact congrArg some (ffiRegisterSpill_of_held _ _ _ _ _ _ _ _ tcb (hHeld tcb hT))
  · exact SystemState.updateTcb_getTcb?_ne _ _ _ hInv t hk

/-- The spill writes no machine state: the register banks are the input's. -/
theorem writeFfiRegistersToTcb_machine (st : SystemState) (tid : SeLe4n.ThreadId)
    (syscallId : UInt32) (x0 x1 x2 x3 x4 x5 x6 : UInt64) :
    (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6).machine = st.machine :=
  SystemState.updateTcb_machine st tid _

/-- WS-RC R2.B.1 helper: Read the syscall return value from a thread's
    `x0` register, per AAPCS64.

Reads `tcb.registerContext.gpr ⟨0⟩` (the AAPCS64 / seL4 return-value
slot) from the post-syscall TCB and converts to a `UInt64`.  The
conversion truncates to the low 64 bits (the abstract model uses
`Nat` but the hardware register is 64-bit).

**WS-RA**: since the flip this is `Architecture.readReturnFrame`'s `x0`
projection (`readReturnValue_eq_readReturnFrame_x0`), retained so the
existing theorem surface keeps meaning what it meant.  The slot it reads
is now genuinely written: value-returning dispatch arms stage their
results via `Architecture.writeReturnFrameToTcb` (RA.B.5-B.7), and the
boundary composes `.unit` frames rather than reading stale registers
(`syscallReturnOutcome`'s shape-driven read).  The pre-WS-RA note that
stood here — "x0 post-syscall equals the caller's own pre-syscall x0
… documented current behaviour" — described the missing return path and
is gone with it.

If the target object is not a TCB (or the lookup fails) the function
returns `0` — `syscallEntryChecked` should never produce a `.ok`
result with such a state, so the `0` arm is a totality witness, not
a behavioural shortcut. -/
def readReturnValue (st : SystemState) (tid : SeLe4n.ThreadId) : UInt64 :=
  match st.getTcb? tid with
  | some tcb =>
      -- The register's machine word (WS-SX SX1.3: a `RegValue` is a
      -- `UInt64`, the FFI contract's width).
      (tcb.registerContext.gpr ⟨0⟩).word
  | none => 0

-- ============================================================================
-- WS-RA — the FFI half of the return-frame seam (RA.B.2, RA.B.5a)
-- ============================================================================
--
-- The staging functions themselves (`writeReturnFrameToTcb`,
-- `readReturnFrame`, `TCB.withReturnFrame`, the frame lemmas and the
-- round trip) live in `Kernel/Architecture/SyscallReturn.lean` — they must
-- sit *below* `Kernel/API.lean` so the dispatch arms can stage, and this
-- module sits above it.  What belongs here is only what reads them at the
-- FFI boundary.

/-- `readReturnValue` is `Architecture.readReturnFrame`'s `x0` projection —
the retained-instance relationship RA.B.2 promises, so every existing
theorem over `readReturnValue` keeps meaning what it meant. -/
theorem readReturnValue_eq_readReturnFrame_x0
    (st : SystemState) (tid : SeLe4n.ThreadId) :
    readReturnValue st tid = (Architecture.readReturnFrame st tid).x0 := by
  unfold readReturnValue Architecture.readReturnFrame SystemState.getTcb?
  cases h : st.objects[tid.toObjId]? with
  | none => rfl
  | some obj => cases obj <;> rfl

/-- WS-RA RA.B.5a: the outcome a completed dispatch hands the boundary,
decided from the caller's **post-state** (plan §3.5 — outcome is
state-dependent, not id-dependent): a caller the syscall left with no reply has
no frame (`.blocks`); an answered caller's frame is composed per
`syscallReturnShape` — constructed for `.unit` shapes, read from the staged
registers for value shapes (§3.3's shape-driven read).

**Who is answered is seL4's `handleInvocation` test**: the reply is written
only to a caller still `Restart` after the invocation, which is a caller that
is runnable (`TCB.isRunnable`: IPC-`.ready` and not `Inactive`).  A caller
blocked in IPC, a caller the syscall suspended — a self-`.tcbSuspend`, a `Call`
that links no reply (a receiver with no reply object, a capability without
Grant or GrantReply), a fault suspend — and a caller whose TCB the syscall
destroyed (its own last capability deleted) are all answered nothing: there is
no frame, nothing is staged into their saved context, and the core resumes
whichever thread the committed state runs on it, or the idle loop
(`Architecture.restoreTargetOnCore`).  An unresolvable syscall id fails closed
to the unit frame. -/
def syscallReturnOutcome (syscallId : UInt32) (st : SystemState)
    (tid : SeLe4n.ThreadId) : Architecture.SyscallOutcome :=
  let withheld :=
    match st.getTcb? tid with
    | some tcb => !tcb.isRunnable
    | none => true
  if withheld then
    .blocks
  else
    let shape :=
      ((SyscallId.ofNat? syscallId.toNat).map Architecture.syscallReturnShape).getD .unit
    .returns (Architecture.frameForShape shape (Architecture.readReturnFrame st tid))

/-! ### WS-RA RA.B.5a — an unanswered caller gets no frame (plan §10)

`syscallReturnOutcome`'s body is one `if`, so each direction below is close to
definitional.  What the family asserts is not the `if` but the properties the
rest of the system reads off it, each of which a plausible alternative
definition would break:

* the decision is **state-dependent, not id-dependent** (§3.5): a `.send` that
  found a waiting receiver returns while a `.send` that parked does not, so
  the characterisation is stated `∀ syscallId`;
* it reads the caller's **whole run state**, not its IPC state alone: a caller
  left IPC-`.ready` but `Inactive` is answered nothing, as in seL4, so a frame
  never reaches a thread the model has taken off its core;
* an unanswered caller's outcome carries **no frame at all** — not a zero
  frame, not a stale one;
* the staged registers are **not read** on that arm, so an unanswered caller's
  own argument spill can never reach the boundary as a return value.

`.faulted` is deliberately outside this function's range: a seam fault is
raised by `syscallDispatchFromAbi`'s cap-fault arm, which never reaches the
outcome composition (PR #887 review round 5). -/

/-- The frame an *answered* caller gets: the shape `syscallReturnShape` assigns
the id, applied to the staged registers (`.unit` discards them, §3.3).  Named so
the reductions below and their callers read one expression rather than three
copies of it. -/
def syscallReturnOutcomeFrame (syscallId : UInt32) (st : SystemState)
    (tid : SeLe4n.ThreadId) : Architecture.SyscallReturnFrame :=
  Architecture.frameForShape
    (((SyscallId.ofNat? syscallId.toNat).map Architecture.syscallReturnShape).getD .unit)
    (Architecture.readReturnFrame st tid)

/-- The reduction at a resolvable caller — the shape every proof below rewrites
with, so none of them has to unfold the `let`-bound `match`. -/
theorem syscallReturnOutcome_of_getTcb?
    (syscallId : UInt32) (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hTcb : st.getTcb? tid = some tcb) :
    syscallReturnOutcome syscallId st tid =
      if tcb.isRunnable then .returns (syscallReturnOutcomeFrame syscallId st tid)
      else .blocks := by
  unfold syscallReturnOutcome syscallReturnOutcomeFrame
  rw [hTcb]
  dsimp only
  generalize tcb.isRunnable = b
  cases b <;> rfl

/-- …and at a caller whose TCB the dispatch destroyed (its own last capability
deleted): **no frame**.  There is no saved context left to take one, the thread
is current on no core, and the core resumes the successor or the idle loop. -/
theorem syscallReturnOutcome_of_getTcb?_none
    (syscallId : UInt32) (st : SystemState) (tid : SeLe4n.ThreadId)
    (hTcb : st.getTcb? tid = none) :
    syscallReturnOutcome syscallId st tid = .blocks := by
  unfold syscallReturnOutcome
  rw [hTcb]
  rfl

/-- **WS-RA RA.B.5a (`blockingArm_returns_no_frame`, plan §10) — the forward
direction.**  A caller the dispatch left not runnable — blocked in IPC or
suspended — gets `.blocks`, whatever syscall it issued. -/
theorem syscallReturnOutcome_blocks_of_not_runnable
    (syscallId : UInt32) (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hTcb : st.getTcb? tid = some tcb) (hStop : tcb.isRunnable = false) :
    syscallReturnOutcome syscallId st tid = .blocks := by
  rw [syscallReturnOutcome_of_getTcb? syscallId st tid tcb hTcb, hStop]
  rfl

/-- **…and the converse.**  A runnable caller is answered.  Stated as the
`.returns` witness rather than as `≠ .blocks`, so it cannot be satisfied by a
third outcome. -/
theorem syscallReturnOutcome_returns_of_runnable
    (syscallId : UInt32) (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hTcb : st.getTcb? tid = some tcb) (hRun : tcb.isRunnable = true) :
    syscallReturnOutcome syscallId st tid
      = .returns (syscallReturnOutcomeFrame syscallId st tid) := by
  rw [syscallReturnOutcome_of_getTcb? syscallId st tid tcb hTcb, hRun]
  rfl

/-- **The characterisation, both directions at once.**  `.blocks` happens
exactly when the caller's **post-state** leaves it unanswered — no TCB, or a
TCB that is not runnable — so neither the syscall id nor the staged registers
enter the decision. -/
theorem syscallReturnOutcome_blocks_iff
    (syscallId : UInt32) (st : SystemState) (tid : SeLe4n.ThreadId) :
    syscallReturnOutcome syscallId st tid = .blocks
      ↔ ∀ tcb : TCB, st.getTcb? tid = some tcb → tcb.isRunnable = false := by
  constructor
  · intro h tcb hTcb
    cases hR : tcb.isRunnable with
    | false => rfl
    | true =>
        rw [syscallReturnOutcome_returns_of_runnable syscallId st tid tcb hTcb hR] at h
        cases h
  · intro h
    cases hTcb : st.getTcb? tid with
    | none => exact syscallReturnOutcome_of_getTcb?_none syscallId st tid hTcb
    | some tcb =>
        exact syscallReturnOutcome_blocks_of_not_runnable syscallId st tid tcb hTcb (h tcb hTcb)

/-- **An answered caller is runnable**: a `.returns` outcome names a caller
with a TCB that is IPC-`.ready` and not `Inactive` (`TCB.Runnable`).  So a
frame never reaches a thread the syscall blocked, suspended or destroyed — the
caller seL4's `handleInvocation` leaves unanswered. -/
theorem syscallReturnOutcome_returns_runnable
    (syscallId : UInt32) (st : SystemState) (tid : SeLe4n.ThreadId)
    (f : Architecture.SyscallReturnFrame)
    (h : syscallReturnOutcome syscallId st tid = .returns f) :
    ∃ tcb : TCB, st.getTcb? tid = some tcb ∧
      tcb.ipcState = .ready ∧ tcb.threadState ≠ .Inactive := by
  cases hTcb : st.getTcb? tid with
  | none =>
      rw [syscallReturnOutcome_of_getTcb?_none syscallId st tid hTcb] at h; cases h
  | some tcb =>
      cases hR : tcb.isRunnable with
      | false =>
          rw [syscallReturnOutcome_blocks_of_not_runnable syscallId st tid tcb hTcb hR] at h
          cases h
      | true => exact ⟨tcb, rfl, (Architecture.isRunnable_eq_true_iff tcb).mp hR⟩

/-- **The plan's headline, stated as the negative it names**: an unanswered
caller is handed **no frame**.  Not a zero frame and not a stale one — there is
no `SyscallReturnFrame` the boundary hands back. -/
theorem blockingArm_returns_no_frame
    (syscallId : UInt32) (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hTcb : st.getTcb? tid = some tcb) (hStop : tcb.isRunnable = false) :
    ∀ frame : Architecture.SyscallReturnFrame,
      syscallReturnOutcome syscallId st tid ≠ .returns frame := by
  intro frame h
  rw [syscallReturnOutcome_blocks_of_not_runnable syscallId st tid tcb hTcb hStop] at h
  exact absurd h (by simp)

/-- **The id-independence half, stated on its own** (§3.5): two *different*
syscalls whose callers end unanswered get the same outcome. -/
theorem syscallReturnOutcome_blocked_independent_of_id
    (sid₁ sid₂ : UInt32) (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hTcb : st.getTcb? tid = some tcb) (hStop : tcb.isRunnable = false) :
    syscallReturnOutcome sid₁ st tid = syscallReturnOutcome sid₂ st tid := by
  rw [syscallReturnOutcome_blocks_of_not_runnable sid₁ st tid tcb hTcb hStop,
      syscallReturnOutcome_blocks_of_not_runnable sid₂ st tid tcb hTcb hStop]

/-- **The staged registers are not consulted on the unanswered arm.**  Whatever
the caller's saved `x0`-`x5` hold — its own argument spill — the outcome is the
same.  Stated by *varying the register context* and fixing everything else,
which is the token-preserving mutation: a definition that read the registers on
this arm keeps every identifier and fails this. -/
theorem syscallReturnOutcome_blocked_ignores_staged_registers
    (syscallId : UInt32) (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (frame : Architecture.SyscallReturnFrame)
    (hTcb : st.getTcb? tid = some tcb) (hStop : tcb.isRunnable = false)
    (hObjInv : st.objects.invExt) :
    syscallReturnOutcome syscallId (Architecture.writeReturnFrameToTcb st tid frame) tid
      = syscallReturnOutcome syscallId st tid := by
  have hTcb' : (Architecture.writeReturnFrameToTcb st tid frame).getTcb? tid
      = some (tcb.withReturnFrame frame) := by
    unfold Architecture.writeReturnFrameToTcb
    rw [SystemState.updateTcb_getTcb?_self st tid _ hObjInv, hTcb]
    rfl
  rw [syscallReturnOutcome_blocks_of_not_runnable syscallId _ tid _ hTcb' hStop,
      syscallReturnOutcome_blocks_of_not_runnable syscallId st tid tcb hTcb hStop]

/-- **`.faulted` is outside this function's range.**  A seam fault is raised by
`syscallDispatchFromAbi`'s cap-fault arm, which returns before the outcome is
composed; a reader that sees `.faulted` therefore knows it came from there and
not from an unanswered or returning caller. -/
theorem syscallReturnOutcome_ne_faulted
    (syscallId : UInt32) (st : SystemState) (tid : SeLe4n.ThreadId) :
    syscallReturnOutcome syscallId st tid ≠ .faulted := by
  cases hTcb : st.getTcb? tid with
  | none =>
      rw [syscallReturnOutcome_of_getTcb?_none syscallId st tid hTcb]; simp
  | some tcb =>
      rw [syscallReturnOutcome_of_getTcb? syscallId st tid tcb hTcb]
      split <;> simp

/-- **What a completed syscall writes into its caller's registers**, keyed on
seL4's syscall number as well as the operation (WS-SX SX7.2).  A `Send`,
`NBSend` or `Yield` that completes writes no register
(`numberReturnsNothing`: seL4's `handleInvocation` replies only `if (isCall)`,
an invocation's value is written only for a `Call`, and `handleYield` writes
none), so a caller it left runnable is handed back the registers its context
holds, unchanged (`readReturnFrame`; staging them writes nothing,
`writeReturnFrameToTcb_readReturnFrame`), and one it left blocked or suspended
has no frame (`.blocks`).  Every other syscall replies to a `Call` or receives, and its
outcome is the operation's shape (`syscallReturnOutcome`): a `Call` to an
invocation with no value writes `x0` and `x1` alone (`frameForShape_unit`,
seL4's `replyFromKernel_success_empty`), a receive what it staged. -/
def syscallSuccessOutcome (syscallNum opCode : UInt32) (st : SystemState)
    (tid : SeLe4n.ThreadId) : Architecture.SyscallOutcome :=
  if Syscall.numberReturnsNothing syscallNum then
    match syscallReturnOutcome opCode st tid with
    | .blocks => .blocks
    | _ => .returns (Architecture.readReturnFrame st tid)
  else syscallReturnOutcome opCode st tid

/-- A syscall that replies or receives answers the operation's outcome. -/
theorem syscallSuccessOutcome_of_replies (syscallNum opCode : UInt32) (st : SystemState)
    (tid : SeLe4n.ThreadId) (h : Syscall.numberReturnsNothing syscallNum = false) :
    syscallSuccessOutcome syscallNum opCode st tid = syscallReturnOutcome opCode st tid := by
  simp [syscallSuccessOutcome, h]

/-- **A completed `Send`, `NBSend` or `Yield` writes no register**: its caller
is handed back its own registers, or blocks. -/
theorem syscallSuccessOutcome_of_returnsNothing (syscallNum opCode : UInt32)
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (h : Syscall.numberReturnsNothing syscallNum = true) :
    syscallSuccessOutcome syscallNum opCode st tid =
        .returns (Architecture.readReturnFrame st tid) ∨
      syscallSuccessOutcome syscallNum opCode st tid = .blocks := by
  unfold syscallSuccessOutcome
  rw [if_pos h]
  split <;> simp

/-- **A caller the dispatch left runnable gets a frame**, whatever it issued —
its own registers, the empty reply or what the arm staged — never `.blocks`,
`.faulted` or `.resumes`. -/
theorem syscallSuccessOutcome_returns_of_runnable
    (syscallNum opCode : UInt32) (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hTcb : st.getTcb? tid = some tcb) (hRun : tcb.isRunnable = true) :
    ∃ f, syscallSuccessOutcome syscallNum opCode st tid = .returns f := by
  have hR := syscallReturnOutcome_returns_of_runnable opCode st tid tcb hTcb hRun
  unfold syscallSuccessOutcome
  rw [hR]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The unanswered direction holds of every syscall: a caller the dispatch left
blocked or suspended gets `.blocks`, whatever it issued. -/
theorem syscallSuccessOutcome_blocks_of_not_runnable
    (syscallNum opCode : UInt32) (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hTcb : st.getTcb? tid = some tcb) (hStop : tcb.isRunnable = false) :
    syscallSuccessOutcome syscallNum opCode st tid = .blocks := by
  unfold syscallSuccessOutcome
  rw [syscallReturnOutcome_blocks_of_not_runnable opCode st tid tcb hTcb hStop]
  split <;> rfl

/-- …and a caller whose TCB the dispatch destroyed gets `.blocks` too. -/
theorem syscallSuccessOutcome_blocks_of_getTcb?_none
    (syscallNum opCode : UInt32) (st : SystemState) (tid : SeLe4n.ThreadId)
    (hTcb : st.getTcb? tid = none) :
    syscallSuccessOutcome syscallNum opCode st tid = .blocks := by
  unfold syscallSuccessOutcome
  rw [syscallReturnOutcome_of_getTcb?_none opCode st tid hTcb]
  split <;> rfl

/-- **The boundary hands a frame only to a runnable caller**, whatever it
issued: a `.returns` outcome names a caller with a TCB that is IPC-`.ready` and
not `Inactive`.  A caller the syscall blocked, suspended or destroyed is never
resumed with a frame; its core resumes the thread the committed state runs
there (`Architecture.restoreTargetOnCore`). -/
theorem syscallSuccessOutcome_returns_runnable
    (syscallNum opCode : UInt32) (st : SystemState) (tid : SeLe4n.ThreadId)
    (f : Architecture.SyscallReturnFrame)
    (h : syscallSuccessOutcome syscallNum opCode st tid = .returns f) :
    ∃ tcb : TCB, st.getTcb? tid = some tcb ∧
      tcb.ipcState = .ready ∧ tcb.threadState ≠ .Inactive := by
  cases hTcb : st.getTcb? tid with
  | none =>
      rw [syscallSuccessOutcome_blocks_of_getTcb?_none syscallNum opCode st tid hTcb] at h
      cases h
  | some tcb =>
      cases hR : tcb.isRunnable with
      | false =>
          rw [syscallSuccessOutcome_blocks_of_not_runnable syscallNum opCode st tid tcb hTcb hR]
            at h
          cases h
      | true => exact ⟨tcb, rfl, (Architecture.isRunnable_eq_true_iff tcb).mp hR⟩

/-- …and the outcome is `.blocks` only for a blocked caller. -/
theorem syscallSuccessOutcome_blocks_iff
    (syscallNum opCode : UInt32) (st : SystemState) (tid : SeLe4n.ThreadId) :
    syscallSuccessOutcome syscallNum opCode st tid = .blocks ↔
      syscallReturnOutcome opCode st tid = .blocks := by
  unfold syscallSuccessOutcome
  split
  · split <;> simp_all
  · exact Iff.rfl

/-- `.faulted` is outside this function's range, as it is outside
`syscallReturnOutcome`'s. -/
theorem syscallSuccessOutcome_ne_faulted
    (syscallNum opCode : UInt32) (st : SystemState) (tid : SeLe4n.ThreadId) :
    syscallSuccessOutcome syscallNum opCode st tid ≠ .faulted := by
  unfold syscallSuccessOutcome
  split
  · split <;> simp
  · exact syscallReturnOutcome_ne_faulted opCode st tid

-- ============================================================================
-- WS-SM SM9.B.9 — the refusal seam
-- ============================================================================

/-! ## Why the refusal audit is written here and nowhere else

`Kernel α = SystemState → Except KernelError (α × SystemState)`, so a kernel
transition's `.error` arm carries **no post-state** and no producer can be put
on it — which is what SM8.C's `declassification_refusal_is_unrecorded`
recorded, and why closing the gap needed either a total transformer for the
transition or a structure written one layer up.

One layer up is here.  `syscallDispatchFromAbi` already converts every kernel
error into a **committed** `(SyscallOutcome, state)` pair, and it does so with
every field a refusal record needs already in hand: the executing core, the
resolved subject, the deployment's labeling context, the raw syscall number and
`x0`, and the `KernelError` itself.  So the refusal audit costs no change to
the kernel's error discipline, no widening of `syscallEntryChecked`'s error
type (which would move ~40 theorem statements and break the two that bake in
*"an error changes nothing"*), and no decode replay.

**What the caller learns is unchanged.**  The outcome this arm returns is
`Architecture.errorFrameFor` — computed from the error and the caller's own IPC
buffer (whether a fifth payload word reaches it), exactly as before the ledger
existed (`refusalLedger_write_is_caller_invisible`).  And
`recordRefusal` is **total**: a full ring evicts and counts the eviction rather
than refusing, so the ledger has no failure mode that could surface to the
caller.  That matters more than it looks: a fail-closed ledger would make its
own occupancy readable from an unprivileged syscall's outcome, which is exactly
the CC-8 channel the trail's fail-closed bound already forces and which the
plan requires SM9.B not to duplicate. -/

/-- WS-SM SM9.B.9: **record a refused syscall in the ledger**, if its
classification says to.

Fail-closed on an unrecognised syscall number: an ABI number the kernel cannot
decode cannot be classified either, and such a call never reached a
declassification path — `syscallEntryChecked` rejects it with
`.invalidSyscallNumber` before any transition runs.

The subject's domain is resolved **here**, from the dispatch's own context, and
stored: `(liftLegacyContext ctx).threadDomainOf tid` is definitionally the
domain the live declassification path assigns that subject, so a refusal and a
success name the same subject the same way.  Recomputing it later is not
available — `LabelingContext` is an argument to this function, not persistent
state (`refusalRecord_domain_is_seam_resolved_at_seam`). -/
noncomputable def recordSyscallRefusal
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32) (tid : SeLe4n.ThreadId) (ke : KernelError) (x0 : UInt64)
    (st : SystemState) : SystemState :=
  match SyscallId.ofNat? syscallId.toNat with
  | none => st
  | some sid =>
      match refusalSeamClass sid with
      | .exempt => st
      | .records =>
          -- An internal code is no refusal a caller or a monitor may read
          -- (`KernelError.isInternal`): the ledger never records one.
          if ke.isInternal then st else
          { st with
            declassificationRefusals :=
              recordRefusal st.declassificationRefusals
                { originatingCore := executingCore
                  subject := tid
                  subjectDomain := (liftLegacyContext ctx).threadDomainOf tid
                  syscall := sid
                  reason := ke
                  requestedTarget := SeLe4n.CPtr.ofNat x0.toNat
                  refusedReceiver := none } }

/-- **The refused syscall recorded as words**: `recordSyscallRefusal` as it
runs.  The ledger's slot is written over in its own cell (`recordRefusalWords`)
and no record is built; the operand is the caller's `x0` as a word.  Equal to
the specification (`recordSyscallRefusal_eq_impl`). -/
@[inline] def recordSyscallRefusalImpl
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32) (tid : SeLe4n.ThreadId) (ke : KernelError) (x0 : UInt64)
    (st : SystemState) : SystemState :=
  match SyscallId.ofNat? syscallId.toNat with
  | none => st
  | some sid =>
      match refusalSeamClass sid with
      | .exempt => st
      | .records =>
          -- The lifted context's thread domain, read without building the
          -- lifted context (`liftLegacyContext` holds three closures).
          if ke.isInternal then st else
          let domain := embedLegacyLabel (ctx.threadLabelOf tid)
          { st with
            declassificationRefusals :=
              recordRefusalWords st.declassificationRefusals executingCore tid domain sid
                ke.toDiscriminant (ke.payloadWord 0) (ke.payloadWord 1) (ke.payloadWord 2)
                (ke.payloadWord 3) (ke.payloadWord 4) (SeLe4n.CPtr.ofWord x0) false ⟨0⟩ }

/-- The refused syscall recorded as words is the specification's record. -/
@[csimp] theorem recordSyscallRefusal_eq_impl :
    @recordSyscallRefusal = @recordSyscallRefusalImpl := by
  funext ctx executingCore syscallId tid ke x0 st
  unfold recordSyscallRefusal recordSyscallRefusalImpl
  have hT : SeLe4n.CPtr.ofNat x0.toNat = SeLe4n.CPtr.ofWord x0 :=
    SeLe4n.CPtr.ofNat_toNat (SeLe4n.CPtr.ofWord x0)
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · dsimp only
        rw [recordRefusalWords_eq _ _ _ _ _ _ _ _ _ (fun _ => rfl), hT]
        rfl

/-- `recordSyscallRefusal` for a refusal handed on as its discriminant and
payload words: the error is rebuilt only where the ledger records it.  Out of
line, so the entry calls it once per refusal continuation rather than holding
the ledger's write, and the decode, in each. -/
@[noinline] def recordSyscallRefusalW
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32) (tid : SeLe4n.ThreadId) (d : Nat) (w0 w1 w2 w3 w4 : UInt64)
    (x0 : UInt64) (st : SystemState) : SystemState :=
  match SyscallId.ofNat? syscallId.toNat with
  | none => st
  | some sid =>
      match refusalSeamClass sid with
      | .exempt => st
      | .records =>
          if KernelError.kernelErrorAbiBound ≤ d then st else
          let domain := embedLegacyLabel (ctx.threadLabelOf tid)
          { st with
            declassificationRefusals :=
              recordRefusalWords st.declassificationRefusals executingCore tid domain sid
                d w0 w1 w2 w3 w4 (SeLe4n.CPtr.ofWord x0) false ⟨0⟩ }

/-- **The refused syscall recorded from its words is the specification's
record** of the error those words are (`KernelError.ofPayloadWords_payloadWord`):
neither the error nor the record is built. -/
theorem recordSyscallRefusalW_eq
    (ctx : LabelingContext) (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32) (tid : SeLe4n.ThreadId) (ke : KernelError)
    (x0 : UInt64) (st : SystemState) :
    recordSyscallRefusalW ctx executingCore syscallId tid ke.toDiscriminant (ke.payloadWord 0)
        (ke.payloadWord 1) (ke.payloadWord 2) (ke.payloadWord 3) (ke.payloadWord 4) x0 st =
      recordSyscallRefusal ctx executingCore syscallId tid ke x0 st := by
  rw [recordSyscallRefusal_eq_impl]
  unfold recordSyscallRefusalW recordSyscallRefusalImpl KernelError.isInternal
  split
  · rfl
  · split
    · rfl
    · simp only [decide_eq_true_eq]

/-- WS-SM SM9.B.9: an exempt syscall's refusal is not recorded — the ledger is
a declassification audit, not a general syscall-failure log. -/
theorem recordSyscallRefusal_exempt
    (ctx : LabelingContext) (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32) (tid : SeLe4n.ThreadId) (ke : KernelError) (x0 : UInt64)
    (st : SystemState) (sid : SyscallId)
    (hDecode : SyscallId.ofNat? syscallId.toNat = some sid)
    (hExempt : refusalSeamClass sid = .exempt) :
    recordSyscallRefusal ctx executingCore syscallId tid ke x0 st = st := by
  simp only [recordSyscallRefusal, hDecode, hExempt]

/-- WS-SM SM9.B.9 (**fail-closed**): a syscall number the kernel cannot decode
records nothing.  There is no classification to consult, and no declassification
was attempted — `syscallEntryChecked` rejects such a call outright. -/
theorem recordSyscallRefusal_undecodable
    (ctx : LabelingContext) (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32) (tid : SeLe4n.ThreadId) (ke : KernelError) (x0 : UInt64)
    (st : SystemState)
    (hDecode : SyscallId.ofNat? syscallId.toNat = none) :
    recordSyscallRefusal ctx executingCore syscallId tid ke x0 st = st := by
  unfold recordSyscallRefusal
  rw [hDecode]

/-- WS-SM SM9.B.9: a recorded syscall's refusal lands in the ledger's selected
slot, attributed — the positive half of the classification. -/
theorem recordSyscallRefusal_records
    (ctx : LabelingContext) (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32) (tid : SeLe4n.ThreadId) (ke : KernelError) (x0 : UInt64)
    (st : SystemState) (sid : SyscallId)
    (hDecode : SyscallId.ofNat? syscallId.toNat = some sid)
    (hRecords : refusalSeamClass sid = .records) (hNI : ke.isInternal = false) :
    (recordSyscallRefusal ctx executingCore syscallId tid ke x0 st).declassificationRefusals
      = recordRefusal st.declassificationRefusals
          { originatingCore := executingCore
            subject := tid
            subjectDomain := (liftLegacyContext ctx).threadDomainOf tid
            syscall := sid
            reason := ke
            requestedTarget := SeLe4n.CPtr.ofNat x0.toNat
            refusedReceiver := none } := by
  simp only [recordSyscallRefusal, hDecode, hRecords, hNI, Bool.false_eq_true, if_false]

/-- WS-SM SM9.B.9 (**the frame**): recording a refusal writes the ledger and
**nothing else**.

Stated over the whole state rather than field by field: the post-state is the
pre-state with exactly one field replaced, so every other component — the
object store, the scheduler, the machine, and in particular the audit trail —
is carried through by construction. -/
theorem recordSyscallRefusal_frame
    (ctx : LabelingContext) (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32) (tid : SeLe4n.ThreadId) (ke : KernelError) (x0 : UInt64)
    (st : SystemState) :
    ∃ L : RefusalLedger,
      recordSyscallRefusal ctx executingCore syscallId tid ke x0 st =
        { st with declassificationRefusals := L } := by
  unfold recordSyscallRefusal
  split
  · exact ⟨st.declassificationRefusals, rfl⟩
  · split
    · exact ⟨st.declassificationRefusals, rfl⟩
    · split
      · exact ⟨st.declassificationRefusals, rfl⟩
      · exact ⟨_, rfl⟩

/-- WS-SM SM9.B.9 (**the bundle survives the refusal write**): every
`proofLayerInvariantBundle` conjunct holds of the committed post-state.

**Unconditional**, and that is the content: the ledger is bounded by its
*type* — a `Vector` ring and two `Fin` counters — so no conjunct reads it and
the writer owes nothing.  A `List` ring with `Nat` counters would have needed a
seventeenth conjunct and a capacity obligation at *every* writer, and this
theorem is where that cost would have been paid — the carriage block behind it
is owed either way, since no field write transports the bundle definitionally.

Not definitional: three conjuncts fail `isDefEq` outright for structural
reasons (v0.32.151), which is why the write is routed through
`Architecture.proofLayerInvariantBundle_setDeclassificationRefusals` rather than
closed by `rfl`. -/
theorem recordSyscallRefusal_preserves_proofLayerInvariantBundle
    (ctx : LabelingContext) (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32) (tid : SeLe4n.ThreadId) (ke : KernelError) (x0 : UInt64)
    (st : SystemState)
    (hInv : SeLe4n.Kernel.Architecture.proofLayerInvariantBundle st) :
    SeLe4n.Kernel.Architecture.proofLayerInvariantBundle
      (recordSyscallRefusal ctx executingCore syscallId tid ke x0 st) := by
  obtain ⟨L, hEq⟩ :=
    recordSyscallRefusal_frame ctx executingCore syscallId tid ke x0 st
  rw [hEq]
  exact SeLe4n.Kernel.Architecture.proofLayerInvariantBundle_setDeclassificationRefusals st L hInv

/-- WS-SM SM9.B.9: the object store is untouched by a refusal write — the
frame the "an error stages no return frame" statement rides. -/
theorem recordSyscallRefusal_objects_eq
    (ctx : LabelingContext) (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32) (tid : SeLe4n.ThreadId) (ke : KernelError) (x0 : UInt64)
    (st : SystemState) :
    (recordSyscallRefusal ctx executingCore syscallId tid ke x0 st).objects = st.objects := by
  unfold recordSyscallRefusal
  split
  · rfl
  · split <;> (try split) <;> rfl

/-- A refusal write writes no ASID pool slot. -/
@[simp] theorem recordSyscallRefusal_asidPools
    (ctx : LabelingContext) (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32) (tid : SeLe4n.ThreadId) (ke : KernelError) (x0 : UInt64)
    (st : SystemState) :
    (recordSyscallRefusal ctx executingCore syscallId tid ke x0 st).asidPools = st.asidPools := by
  unfold recordSyscallRefusal
  split
  · rfl
  · split <;> (try split) <;> rfl

/-- WS-SM SM9.B.9: the scheduler is untouched by a refusal write. -/
theorem recordSyscallRefusal_scheduler_eq
    (ctx : LabelingContext) (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32) (tid : SeLe4n.ThreadId) (ke : KernelError) (x0 : UInt64)
    (st : SystemState) :
    (recordSyscallRefusal ctx executingCore syscallId tid ke x0 st).scheduler = st.scheduler := by
  unfold recordSyscallRefusal
  split
  · rfl
  · split <;> (try split) <;> rfl

/-- WS-SM SM9.B.9: the machine is untouched by a refusal write. -/
theorem recordSyscallRefusal_machine_eq
    (ctx : LabelingContext) (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32) (tid : SeLe4n.ThreadId) (ke : KernelError) (x0 : UInt64)
    (st : SystemState) :
    (recordSyscallRefusal ctx executingCore syscallId tid ke x0 st).machine = st.machine := by
  unfold recordSyscallRefusal
  split
  · rfl
  · split <;> (try split) <;> rfl

/-- WS-SM SM9.B.9: **the refusal write stages no return frame.**

`readReturnFrame` reads the caller's TCB register file, and the refusal write
does not touch the object store — so the frame the boundary would hand back is
exactly the one the argument spill left, which is what keeps WS-RA's RA.B.4
contract ("an error stages nothing") true of the committed state. -/
theorem recordSyscallRefusal_readReturnFrame_eq
    (ctx : LabelingContext) (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32) (tid : SeLe4n.ThreadId) (ke : KernelError) (x0 : UInt64)
    (st : SystemState) (t : SeLe4n.ThreadId) :
    Architecture.readReturnFrame
        (recordSyscallRefusal ctx executingCore syscallId tid ke x0 st) t
      = Architecture.readReturnFrame st t := by
  unfold Architecture.readReturnFrame SystemState.getTcb?
  rw [recordSyscallRefusal_objects_eq]

/-- WS-SM SM9.B.9 (**the subject's domain is resolved by the dispatch's own
context**): two deployments that label the same subject differently record
different source domains for the identical refusal.

The seam-level half of `refusalRecord_domain_is_seam_resolved`.  Together they
are the argument for storing the domain rather than the subject id alone: the
context is an *argument* to this function, not persistent state, so nothing a
later reader can consult determines which domain the subject held when it was
refused. -/
theorem refusalRecord_domain_is_seam_resolved_at_seam
    (ctx₁ ctx₂ : LabelingContext) (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32) (tid : SeLe4n.ThreadId) (ke : KernelError) (x0 : UInt64)
    (st : SystemState) (sid : SyscallId)
    (hDecode : SyscallId.ofNat? syscallId.toNat = some sid)
    (hRecords : refusalSeamClass sid = .records)
    (hNI : ke.isInternal = false)
    (hDiffer : ctx₁.threadLabelOf tid ≠ ctx₂.threadLabelOf tid)
    (r₁ r₂ : DeclassificationRefusal)
    (hRec₁ : (recordSyscallRefusal ctx₁ executingCore syscallId tid ke x0 st).declassificationRefusals.recent.get
      st.declassificationRefusals.nextSlot = some r₁)
    (hRec₂ : (recordSyscallRefusal ctx₂ executingCore syscallId tid ke x0 st).declassificationRefusals.recent.get
      st.declassificationRefusals.nextSlot = some r₂) :
    r₁.subjectDomain ≠ r₂.subjectDomain := by
  rw [recordSyscallRefusal_records ctx₁ executingCore syscallId tid ke x0 st sid hDecode hRecords hNI,
      recordRefusal_writes_selected_slot] at hRec₁
  rw [recordSyscallRefusal_records ctx₂ executingCore syscallId tid ke x0 st sid hDecode hRecords hNI,
      recordRefusal_writes_selected_slot] at hRec₂
  obtain rfl := Option.some.inj hRec₁
  obtain rfl := Option.some.inj hRec₂
  intro hEq
  apply hDiffer
  have h : unembedLegacyDomain (embedLegacyLabel (ctx₁.threadLabelOf tid))
      = unembedLegacyDomain (embedLegacyLabel (ctx₂.threadLabelOf tid)) :=
    congrArg unembedLegacyDomain hEq
  simpa using h

/-- WS-SM SM9.B.10 (**the ledger congruence**): the recorded ledger depends on
the pre-state through the ledger, and through nothing else.

Every component of the record is built from this function's own arguments, so
two states whose ledgers agree record the same rows.  This is what makes the
refusal write a congruence for SM9.A.4a's observation relation — the §3.7
obligation every writer of a readable structure owes. -/
theorem recordSyscallRefusal_ledger_congr
    (ctx : LabelingContext) (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32) (tid : SeLe4n.ThreadId) (ke : KernelError) (x0 : UInt64)
    (s₁ s₂ : SystemState)
    (h : s₁.declassificationRefusals = s₂.declassificationRefusals) :
    (recordSyscallRefusal ctx executingCore syscallId tid ke x0 s₁).declassificationRefusals
      = (recordSyscallRefusal ctx executingCore syscallId tid ke x0 s₂).declassificationRefusals := by
  cases hD : SyscallId.ofNat? syscallId.toNat with
  | none =>
      simp only [recordSyscallRefusal, hD]
      exact h
  | some sid =>
      cases hC : refusalSeamClass sid with
      | exempt =>
          simp only [recordSyscallRefusal, hD, hC]
          exact h
      | records =>
          cases hI : ke.isInternal with
          | true =>
              simp only [recordSyscallRefusal, hD, hC, hI, if_true]
              exact h
          | false =>
              rw [recordSyscallRefusal_records ctx executingCore syscallId tid ke x0 s₁ sid hD hC hI,
                  recordSyscallRefusal_records ctx executingCore syscallId tid ke x0 s₂ sid hD hC hI,
                  h]

/-- WS-SM SM9.B.9 (**the security theorem the plan names**): a refusal write
leaves the declassification **audit trail** and its epoch untouched.

The ledger is not the trail, and this is what stops an unprivileged caller from
turning refusals into a denial of service against authorized downgrades: the
trail's bound is fail-closed at `maxDeclassificationAuditEntries`, so a caller
able to append to it on refusal could exhaust those entries and deny every
subsequent *authorized* declassification.  It cannot, because refusals go to a
different structure. -/
theorem refusalWrite_declassificationAuditLog_eq
    (ctx : LabelingContext) (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32) (tid : SeLe4n.ThreadId) (ke : KernelError) (x0 : UInt64)
    (st : SystemState) :
    (recordSyscallRefusal ctx executingCore syscallId tid ke x0 st).declassificationAuditLog
      = st.declassificationAuditLog ∧
    (recordSyscallRefusal ctx executingCore syscallId tid ke x0 st).declassificationAuditEpoch
      = st.declassificationAuditEpoch := by
  unfold recordSyscallRefusal
  split
  · exact ⟨rfl, rfl⟩
  · split <;> (try split) <;> exact ⟨rfl, rfl⟩

/-- WS-SM SM9.B.9 (**the trail's capacity is untouched, operationally**): after
any refusal write, an authorized downgrade is admitted exactly when it was
admitted before.

The consequence of `refusalWrite_declassificationAuditLog_eq` that a monitor
and an operator actually care about: refusals cannot consume the trail's
capacity, so no volume of refused attempts can push an authorized downgrade
into `.auditLogCapacityExceeded`. -/
theorem refusalWrite_cannot_exhaust_trail
    (ctx : LabelingContext) (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32) (tid : SeLe4n.ThreadId) (ke : KernelError) (x0 : UInt64)
    (st : SystemState) (e : DeclassificationEvent) :
    (recordDeclassificationChecked
        (recordSyscallRefusal ctx executingCore syscallId tid ke x0 st).declassificationAudit
        e).isSome
      = (recordDeclassificationChecked st.declassificationAudit e).isSome := by
  unfold recordSyscallRefusal
  split
  · rfl
  · split <;> (try split) <;> rfl

/-- PR #887 review round 3: the trap frame's fault window as the SVC seam
carries it.  `x0`-`x5` are the syscall arguments the seam already spills,
`x6` the reply register (seL4-MCS `replyRegister`), `x7` the
syscall's word (seL4's negated number), and `SP_EL0` / `x30` cross with the round's ABI extension —
the same nine registers the abort entry spills, so a capability fault's
context is built from what the thread held at the `SVC`, never from the
mirror's stale last-syscall contents. -/
@[inline] def syscallWindow (syscallId : UInt32) (x0 x1 x2 x3 x4 x5 x6 spEl0 x30 : UInt64) :
    FaultRegisterWindow :=
  { x0 := x0, x1 := x1, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6,
    x7 := Syscall.wordOfNumber syscallId, sp := spEl0, lr := x30 }

/-- seL4's `FaultIP` on the syscall path: the `SVC` instruction itself, one
instruction before the return address `ELR_EL1` holds, so a payload-free
handler reply restarts the thread by re-issuing the syscall
(`handleFaultReply`'s `CapFault` arm answers `Restart`). -/
def svcFaultIP (elr : UInt64) : UInt64 := elr - 4

/-- PR #887 review round 3: which syscalls answer a failed capability lookup
with a **capability fault**, and the `seL4_CapFault_InRecvPhase` flag each
carries; `none` returns the error instead.

seL4's rule is the syscall's blocking flag, not the object invoked.
`handleInvocation(isBlocking := true)` — `SysSend` and `SysCall`, hence every
object invocation libsel4 issues as a `seL4_Call`, and `seL4_Signal`, which
*is* `seL4_Send` — raises `CapFault` with the flag clear when the invoked
capability cannot be looked up; `handleRecv(isBlocking := true)` — `SysRecv`,
`SysWait`, `SysReplyRecv` — raises it with the flag set.  Only the
non-blocking forms (`NBSend`, `NBRecv`, `NBWait`) return the error, and this
model defines none of them.  Under MCS a reply is a `Send` on the reply
object, so `.reply` faults in the send phase as `.send` does.

The two syscalls that return their lookup failure are the declassifying
pair, for a reason this model owns rather than inherits: SM9.B attributes and
**records** their refusals in the refusal ledger (`refusalSeamClass` =
`.records`) so a monitor sees every refused downgrade attempt, and a fault
would move that refusal out of the ledger and into a handler's mailbox.  The
partition is therefore the ledger's, and it is pinned
(`capFaultReceivePhase?_none_iff_records`): a syscall returns its lookup
failure exactly when the seam records it.  Total, with no wildcard: a new
syscall decides its arm at elaboration, and the pin decides it against the
ledger.  The one other `none` is the yield (WS-ZA ZA4.3), which looks up no
capability: a refused yield (no current thread, a missing SchedContext) returns
its error, and its unused capability-address register can never turn that
refusal into a fault. -/
def capFaultReceivePhase? : SyscallId → Option Bool
  | .send                   => some false
  | .receive                => some true
  | .call                   => some false
  | .reply                  => some false
  | .cspaceMint             => some false
  | .cspaceCopy             => some false
  | .cspaceMove             => some false
  | .cspaceDelete           => some false
  | .cspaceRevoke           => some false
  | .untypedRetype          => some false
  | .vspaceMap              => some false
  | .vspaceUnmap            => some false
  | .serviceRegister        => some false
  | .serviceRevoke          => some false
  | .serviceQuery           => some false
  | .notificationSignal     => some false
  | .notificationWait       => some true
  | .replyRecv              => some true
  | .schedContextConfigure  => some false
  | .schedContextBind       => some false
  | .schedContextUnbind     => some false
  | .schedContextUnbindObject => some false
  | .asidPoolAssign         => some false
  | .asidControlMakePool    => some false
  | .tcbSuspend             => some false
  | .tcbResume              => some false
  | .tcbSetPriority         => some false
  | .tcbSetMCPriority       => some false
  | .tcbSetIPCBuffer        => some false
  | .tcbSetAffinity         => some false
  | .tcbBindNotification    => some false
  | .tcbUnbindNotification  => some false
  | .mintReplyCap           => some false
  | .vspaceUnifyInstruction => some false
  | .declassify             => none
  | .auditRead              => some false
  | .auditDrain             => some false
  | .declassifySignal       => none
  | .tcbSetSpace            => some false
  | .pageTableMap           => some false
  | .pageTableUnmap         => some false
  | .schedContextConsumed   => some false
  | .schedContextYieldTo    => some false
  | .irqHandlerAck          => some false
  | .irqControlGet          => some false
  | .irqHandlerSetNotification => some false
  | .irqHandlerClear        => some false
  -- WS-ZA ZA4.3: a yield looks up no capability, so it has no lookup failure
  -- to deliver in either phase.
  | .yield                  => none

/-- The partition, pinned against the ledger rather than listed twice: a
syscall that looks up a capability returns its lookup failure exactly when the
refusal seam records it, and the capability-free yield has none to deliver.
A third recording syscall, or a fault arm given to a declassifying one or to
the yield, fails here. -/
theorem capFaultReceivePhase?_none_iff_records_or_capabilityFree (sid : SyscallId) :
    (capFaultReceivePhase? sid).isNone =
      (decide (refusalSeamClass sid = .records) || decide (sid = .yield)) := by
  cases sid <;> rfl

/-- **The capability fault a refusal raises, its lookups read where they
ran** (WS-SX SX4, SX6.1): the decode, the operand's resolution and, on a
syscall that does not receive on its capability, its extra capabilities'
lookups (seL4's `lookupExtraCaps`), on the state the entry was handed, `st`,
which is where the entry ran them, the fault raised at the address whose
lookup failed (`syscallOperandLookup`); the reply
capability's lookup on the state the refusal hands back, `s`, from that state's
own CSpace root, which is where the receive re-reads it once its busy reply's
cancel is committed (`replyLookupRefusal`).  A refusal that writes nothing
before it hands back `st` itself (`syscallCapFaultOf`). -/
def syscallCapFaultAt (ctx : LabelingContext) (layout : SeLe4n.SyscallRegisterLayout) (st s : SystemState)
    (tid : SeLe4n.ThreadId) (ke : KernelError) : Option Fault :=
  match st.getObject? tid.toObjId with
  | some (.tcb tcb) =>
    match SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
        (threadOperationCode st tid layout tcb.registerContext)
        st tid layout tcb.registerContext 32 with
    | .error _ => none
    | .ok decoded =>
      match capFaultReceivePhase? decoded.syscallId with
      | none => none
      | some inRecv =>
        let gate : SyscallGate :=
          { callerId := tid, cspaceRootCap := tcb.spaceCells[0], capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId }
        let replyFault : Option Fault :=
          match receiveReplyFaults { gate with cspaceRootCap := callerCspaceRoot s tid }
              decoded s ke with
          | some (replyAddr, lf) => some (.capFault replyAddr.word true lf)
          | none => none
        match syscallOperandLookup decoded.syscallId gate
            (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) st with
        | .error (a, e) =>
            if replyRecvLooksUpAfterReply ctx decoded tid st then
              match syscallOperandLookup decoded.syscallId gate
                  (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) s with
              | .error (a', e') =>
                  if e' = ke then some (.capFault a'.word inRecv e'.capFaultLookup)
                  else replyFault
              | .ok _ => replyFault
            else if e = ke then some (.capFault a.word inRecv e.capFaultLookup)
            else replyFault
        | .ok _ => replyFault
  | _ => none

/-- PR #887 review round 3: **the capability-fault producer's decision.**
Given the refusal `ke` the checked dispatcher returned for the thread `tid`
on the argument-spilled state `st`, decide whether it was the syscall's
capability lookup that failed on a syscall that faults
(`capFaultReceivePhase?`) — and if so, the fault to deliver.

The decision re-runs the dispatcher's own prologue on the same state: decode
the arguments from the spilled registers, build the gate
`dispatchSyscallChecked` builds (the caller's CSpace root, the root's depth,
the syscall's required right), and run the lookup a fault reads,
`syscallOperandLookup`: the **resolution half** of the lookup,
`syscallResolveCap`, and, on a syscall that receives on its capability, the
capability's type and its right, as seL4's `handleRecv` checks them before it
raises the fault, and on every other syscall the extra capabilities' lookups
seL4's `handleInvocation` runs before the invocation's decode
(`lookupExtraCaps`), a failure raised at the failing extra capability's
address.  The fault is produced only when that lookup fails **with the
very error the dispatcher returned**: seL4 raises the `CapFault` from
`lookupCapAndSlot` and from `handleRecv`, and on every other syscall a
capability that resolved but lacks the right (seL4's `decodeInvocation`
refusing an endpoint capability without send) is a syscall *error*, as is
every arm-level refusal on a resolved capability (a wrong-kind target, a full
queue).  Matching on the error, not only on the arm, is what keeps a refusal
raised *before* the lookup — the insecure-context rejection, a decode
failure — from being delivered as a fault the CSpace did not raise.
`capAddress` is the CPtr that failed, `inReceivePhase` the syscall's flag,
and the resolution's `KernelError` rides as the reason, the model's
`lookup_fault_t`.

This is the specification's decision; the compiled entry does not run it.
`syscallEntryCheckedK` hands the operand's failed resolution to the fault
delivery with the address and error its own lookup produced
(`deliverSyscallLookupFault`), so the decode and the lookup run once, and
`syscallEntryCheckedK_outcome_eq` proves that outcome the one this decision
gives on the dispatcher's refusal.  The prologue re-run here reads the
argument-spilled state the dispatcher decoded from, the state the dispatcher
is handed, so the two resolutions agree.  A receive's second lookup, its reply capability's
(seL4-MCS's `lookupReply`), is re-run the same way: on a receive that names a
reply capability (`receiveReplyAddr?`), a refusal that is that lookup's own
failure (`receiveReplyFaults`) is raised as the capability fault at the reply
capability's address, in the receive phase, with its lookup fault, as
`lookupReply` raises it (`resolveRecvReplyId_failedLookup`,
`resolveReplyRecvReply_failedLookup`). -/
def syscallCapFaultOf (layout : SeLe4n.SyscallRegisterLayout) (st : SystemState)
    (tid : SeLe4n.ThreadId) (ke : KernelError) : Option Fault :=
  match st.getObject? tid.toObjId with
  | some (.tcb tcb) =>
    match SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
        (threadOperationCode st tid layout tcb.registerContext)
        st tid layout tcb.registerContext 32 with
    | .error _ => none
    | .ok decoded =>
      match capFaultReceivePhase? decoded.syscallId with
      | none => none
      | some inRecv =>
        let gate : SyscallGate :=
          { callerId := tid, cspaceRootCap := tcb.spaceCells[0], capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId }
        let replyFault : Option Fault :=
          match receiveReplyFaults { gate with cspaceRootCap := callerCspaceRoot st tid }
              decoded st ke with
          | some (replyAddr, lf) => some (.capFault replyAddr.word true lf)
          | none => none
        match syscallOperandLookup decoded.syscallId gate
            (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) st with
        | .error (a, e) =>
            if e = ke then some (.capFault a.word inRecv e.capFaultLookup)
            else replyFault
        | .ok _ => replyFault
  | _ => none

/-- `syscallCapFaultOf` for a refusal handed on as its discriminant and payload
words, compared on the words (`KernelError.matchesWords`). -/
def syscallCapFaultOfW (layout : SeLe4n.SyscallRegisterLayout) (st : SystemState)
    (tid : SeLe4n.ThreadId) (d : Nat) (w0 w1 w2 w3 w4 : UInt64) : Option Fault :=
  match st.getObject? tid.toObjId with
  | some (.tcb tcb) =>
    match SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
        (threadOperationCode st tid layout tcb.registerContext)
        st tid layout tcb.registerContext 32 with
    | .error _ => none
    | .ok decoded =>
      match capFaultReceivePhase? decoded.syscallId with
      | none => none
      | some inRecv =>
        let gate : SyscallGate :=
          { callerId := tid, cspaceRootCap := tcb.spaceCells[0], capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId }
        let replyFault : Option Fault :=
          match receiveReplyFaultsW gate decoded st d w0 w1 w2 w3 w4 with
          | some (replyAddr, lf) => some (.capFault replyAddr.word true lf)
          | none => none
        match syscallOperandLookup decoded.syscallId gate
            (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) st with
        | .error (a, e) =>
            if e.matchesWords d w0 w1 w2 w3 w4 then
              some (.capFault a.word inRecv e.capFaultLookup)
            else replyFault
        | .ok _ => replyFault
  | _ => none

theorem syscallCapFaultOfW_eq (layout : SeLe4n.SyscallRegisterLayout) (st : SystemState)
    (tid : SeLe4n.ThreadId) (ke : KernelError) :
    syscallCapFaultOfW layout st tid ke.toDiscriminant (ke.payloadWord 0) (ke.payloadWord 1)
        (ke.payloadWord 2) (ke.payloadWord 3) (ke.payloadWord 4) =
      syscallCapFaultOf layout st tid ke := by
  unfold syscallCapFaultOfW syscallCapFaultOf
  cases hObj : st.getObject? tid.toObjId with
  | none => rfl
  | some o =>
    cases o <;> try rfl
    rename_i tcb
    have hRoot : callerCspaceRoot st tid = tcb.spaceCells[0] := by
      simp only [callerCspaceRoot, hObj]
    simp only [KernelError.matchesWords_iff, receiveReplyFaultsW_eq, hRoot]

/-- An operand lookup refuses only with a failed lookup or an invalid
capability, never an internal code. -/
theorem syscallOperandLookup_error_not_internal {sid : SyscallId} {gate : SyscallGate} {xc : Nat}
    {st : SystemState} {a : SeLe4n.CPtr} {e : KernelError}
    (h : syscallOperandLookup sid gate xc st = .error (a, e)) : e.isInternal = false := by
  rcases syscallOperandLookup_error_cases sid gate xc st a e h with ⟨-, hR | rfl⟩ | ⟨f, rfl, -⟩
  · unfold syscallResolveCap at hR
    split at hR
    · cases hR; rfl
    · split at hR
      · cases hR; rfl
      · split at hR
        · cases hR; rfl
        · cases hR
  · rfl
  · rfl

/-- An internal code names no reply capability's fault. -/
theorem receiveReplyFaults_internal (gate : SyscallGate) (decoded : SyscallDecodeResult)
    (st : SystemState) {ke : KernelError} (hI : ke.isInternal = true) :
    receiveReplyFaults gate decoded st ke = none := by
  unfold receiveReplyFaults
  split
  · rcases (KernelError.isInternal_iff ke).1 hI with rfl | rfl <;> simp
  · rfl

/-- **An internal code raises no capability fault** (WS-SX SX53.3 part 2): a
preempted or stuck delete is answered at the seam, never delivered to a fault
handler. -/
theorem syscallCapFaultAt_internal (ctx : LabelingContext) (layout : SeLe4n.SyscallRegisterLayout)
    (st s : SystemState) (tid : SeLe4n.ThreadId) {ke : KernelError} (hI : ke.isInternal = true) :
    syscallCapFaultAt ctx layout st s tid ke = none := by
  unfold syscallCapFaultAt
  split
  · split
    · rfl
    · split
      · rfl
      · dsimp only
        rw [receiveReplyFaults_internal _ _ _ hI]
        split
        · next a e hL =>
          have hE := syscallOperandLookup_error_not_internal hL
          have hNe : e ≠ ke := fun h => by rw [h, hI] at hE; cases hE
          split
          · split
            · next a' e' hL' =>
              have hE' := syscallOperandLookup_error_not_internal hL'
              have hNe' : e' ≠ ke := fun h => by rw [h, hI] at hE'; cases hE'
              simp [hNe']
            · rfl
          · simp
        · rfl
  · rfl

theorem syscallCapFaultOf_internal (layout : SeLe4n.SyscallRegisterLayout) (st : SystemState)
    (tid : SeLe4n.ThreadId) {ke : KernelError} (hI : ke.isInternal = true) :
    syscallCapFaultOf layout st tid ke = none := by
  unfold syscallCapFaultOf
  split
  · split
    · rfl
    · split
      · rfl
      · dsimp only
        rw [receiveReplyFaults_internal _ _ _ hI]
        split
        · next a e hL =>
          have hE := syscallOperandLookup_error_not_internal hL
          have hNe : e ≠ ke := fun h => by rw [h, hI] at hE; cases hE
          simp [hNe]
        · rfl
  · rfl

/-- **The decision on a refusal that reports the state it was handed** is
`syscallCapFaultOf`'s: the post-reply lookup a reply-receive's fault reads
(`replyRecvLooksUpAfterReply`) then runs on that same state. -/
theorem syscallCapFaultAt_self (ctx : LabelingContext) (layout : SeLe4n.SyscallRegisterLayout)
    (st : SystemState) (tid : SeLe4n.ThreadId) (ke : KernelError) :
    syscallCapFaultAt ctx layout st st tid ke = syscallCapFaultOf layout st tid ke := by
  unfold syscallCapFaultAt syscallCapFaultOf
  cases st.getObject? tid.toObjId with
  | none => rfl
  | some o =>
    cases o <;> try rfl
    rename_i tcb
    dsimp only
    cases SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
        (threadOperationCode st tid layout tcb.registerContext)
        st tid layout tcb.registerContext 32 with
    | error _ => rfl
    | ok decoded =>
      dsimp only
      cases capFaultReceivePhase? decoded.syscallId with
      | none => rfl
      | some inRecv =>
        dsimp only
        cases syscallOperandLookup decoded.syscallId
            { callerId := tid, cspaceRootCap := tcb.spaceCells[0], capAddr := decoded.capAddr,
              requiredRight := syscallRequiredRight decoded.syscallId }
            (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) st with
        | ok _ => rfl
        | error p =>
          obtain ⟨a, e⟩ := p
          dsimp only
          cases replyRecvLooksUpAfterReply ctx decoded tid st <;> rfl

/-- PR #887 review round 3: deliver a syscall-raised capability fault — the
abort entry's delivery, at the SVC seam: spill the trap frame's window, build
the context from the spilled file with the `SVC` instruction as the restart
PC, and run the flow-checked delivery on the executing core.  The result is
the committed state; the outcome is `.faulted` (tag 2), because the faulting
thread is now waiting on its handler, no frame exists for it, and the trap
layer must never `eret` the thread past the `SVC` the handler's reply will
restart it at: it resumes the successor the context restore staged (WS-BP
BP7.6), or halts where none was (PR #887 review
round 5). -/
noncomputable def deliverSyscallCapFault (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState)
    (tid : SeLe4n.ThreadId) (fault : Fault) (w : FaultRegisterWindow)
    (elr spsr : UInt64) : SystemState :=
  let stW := writeFaultRegistersToTcb st tid w
  let fctx := Architecture.faultContextOfThread stW tid (svcFaultIP elr) spsr
  (faultDeliverOnCoreChecked ctx stW tid fault fctx executingCore).1

/-- WS-ZA ZA6.31: the compiled `deliverSyscallCapFault` — the fault handed on
as its words and the context read off the spilled registers
(`faultDeliveredWords_eq`), so no context record is built. -/
@[inline] def deliverSyscallCapFaultImpl (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState)
    (tid : SeLe4n.ThreadId) (fault : Fault) (w : FaultRegisterWindow)
    (elr spsr : UInt64) : SystemState :=
  faultDeliveredWords ctx st (ThreadFaultWords.ofFault fault {}).kind
    (ThreadFaultWords.ofFault fault {}).flag (ThreadFaultWords.ofFault fault {}).word0
    (ThreadFaultWords.ofFault fault {}).word1 (ThreadFaultWords.ofFault fault {}).lookup
    (svcFaultIP elr) spsr w executingCore tid

@[csimp] theorem deliverSyscallCapFault_eq_impl :
    @deliverSyscallCapFault = @deliverSyscallCapFaultImpl := by
  funext ctx executingCore st tid fault w elr spsr
  unfold deliverSyscallCapFault deliverSyscallCapFaultImpl
  rw [faultDeliveredWords_eq]

/-- A refusal on a syscall that returns its lookup failure (the recorded
declassifying pair) produces no capability fault — one of the two discharges
for every theorem below that is stated on the error-frame arm. -/
theorem syscallCapFaultAt_none_of_no_fault_phase (ctx : LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout)
    (st s : SystemState) (tid : SeLe4n.ThreadId) (ke : KernelError) (tcb : TCB)
    (decoded : SeLe4n.Model.SyscallDecodeResult)
    (hTcb : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hDec : SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
        (threadOperationCode st tid layout tcb.registerContext)
        st tid layout tcb.registerContext 32 = .ok decoded)
    (hNot : capFaultReceivePhase? decoded.syscallId = none) :
    syscallCapFaultAt ctx layout st s tid ke = none := by
  simp [syscallCapFaultAt, hTcb, hDec, hNot]

/-- …and neither does a refusal whose capability **passed the lookup a fault
reads** and that names no reply capability's fault: the fault is a lookup's,
never the invocation's — a capability refused by its arm returns the error. -/
theorem syscallCapFaultAt_none_of_lookup_ok (ctx : LabelingContext)
    (layout : SeLe4n.SyscallRegisterLayout)
    (st s : SystemState) (tid : SeLe4n.ThreadId) (ke : KernelError) (tcb : TCB)
    (decoded : SeLe4n.Model.SyscallDecodeResult) (inRecv : Bool)
    (hTcb : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hDec : SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
        (threadOperationCode st tid layout tcb.registerContext)
        st tid layout tcb.registerContext 32 = .ok decoded)
    (hIpc : capFaultReceivePhase? decoded.syscallId = some inRecv)
    (hLookup : syscallOperandLookup decoded.syscallId
        { callerId := tid, cspaceRootCap := tcb.spaceCells[0], capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId }
        (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) st = .ok ())
    (hReply : receiveReplyFault?
        { callerId := tid, cspaceRootCap := callerCspaceRoot s tid, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId }
        decoded s = none) :
    syscallCapFaultAt ctx layout st s tid ke = none := by
  simp [syscallCapFaultAt, receiveReplyFaults, hTcb, hDec, hIpc, hLookup, hReply]

/-- The syscalls whose type and right the fault's lookup checks are the ones
that fault in the receive phase: `syscallReceivesOnCap` and
`capFaultReceivePhase?` answer one question. -/
theorem syscallReceivesOnCap_iff_receivePhase (sid : SyscallId) :
    syscallReceivesOnCap sid = true ↔ capFaultReceivePhase? sid = some true := by
  cases sid <;> decide

/-- **The operation the spilled frame selects, as the seam reads it** (WS-SX
SX7.2): the seam takes seL4's syscall number, and the operation the
refusal record and the return shape are keyed on is the one the selection
answers for the caller's trapped registers on the spilled state
(`selectedOperationCode`, the code the entry's own decode routes on);
`SyscallId.encodingBound`, which names no operation, for a caller with no
TCB. -/
@[inline] def seamOperationCode (st : SystemState) (tid : SeLe4n.ThreadId) : UInt32 :=
  match st.getTcb? tid with
  | some tcb =>
    (selectedOperationCode st tcb SeLe4n.arm64DefaultLayout tcb.registerContext).toUInt32
  | none => SyscallId.encodingBound.toUInt32

/-- **seL4's fault drop for a capability fault in phase `inRecv`** raised by
the syscall numbered `syscallId`: dropped exactly when it is raised in the
invoke phase of a non-blocking invocation (`handleInvocation` with
`isBlocking = false`: `NBSend`, and the invoke phase of `ReplyRecv`,
`NBSendRecv` and `NBSendWait`, `Syscall.dropsInvocationFault`); a
receive-phase fault is always delivered (`handleRecv`). -/
@[inline] def syscallDropsCapFault (syscallId : UInt32) (inRecv : Bool) : Bool :=
  !inRecv && Syscall.numberDropsInvocationFault syscallId

/-- `syscallDropsCapFault` on a fault the seam raised: a capability fault's
phase is its `InRecvPhase` word; no other fault is dropped. -/
@[inline] def syscallDropsFault (syscallId : UInt32) : Fault → Bool
  | .capFault _ inRecv _ => syscallDropsCapFault syscallId inRecv
  | _ => false

/-- **A dropped capability fault, recorded in the refusal ledger.**  seL4
drops an invoke-phase lookup fault of a non-blocking invocation
(`syscallDropsFault`), so nothing reaches a fault handler and the caller
resumes with the registers it trapped with; the refusal it was is recorded as
every other refusal of a recording syscall is (`recordSyscallRefusal`), its
reason seL4's failed lookup carrying the fault's lookup fault
(`recordDroppedFault_capFault`).  Recording is total and invisible to the
caller, so the outcome is the one seL4 gives.  The record is built from the
lookup fault's words (`recordSyscallRefusalW`), so no error is built; a fault
other than a capability fault is never dropped and records nothing. -/
@[inline] def recordDroppedFault (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (opCode : UInt32)
    (tid : SeLe4n.ThreadId) (x0 : UInt64) (fault : Fault) (s : SystemState) : SystemState :=
  match fault with
  | .capFault _ _ lf =>
      recordSyscallRefusalW ctx executingCore opCode tid
        (KernelError.failedLookup false .invalidRoot).toDiscriminant 0
        (lf.word 0) (lf.word 1) (lf.word 2) (lf.word 3) x0 s
  | _ => s

/-- The dropped fault's record is the refusal `failedLookup false lf`. -/
theorem recordDroppedFault_capFault (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (opCode : UInt32)
    (tid : SeLe4n.ThreadId) (x0 : UInt64) (capAddress : UInt64) (inRecv : Bool)
    (lf : LookupFault) (s : SystemState) :
    recordDroppedFault ctx executingCore opCode tid x0 (.capFault capAddress inRecv lf) s =
      recordSyscallRefusal ctx executingCore opCode tid (.failedLookup false lf) x0 s :=
  recordSyscallRefusalW_eq ctx executingCore opCode tid (.failedLookup false lf) x0 s

/-- A dropped fault's record leaves the object store as it stands. -/
theorem recordDroppedFault_objects_eq (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (opCode : UInt32)
    (tid : SeLe4n.ThreadId) (x0 : UInt64) (fault : Fault) (s : SystemState) :
    (recordDroppedFault ctx executingCore opCode tid x0 fault s).objects = s.objects := by
  cases fault with
  | capFault a r lf =>
    rw [recordDroppedFault_capFault]; exact recordSyscallRefusal_objects_eq _ _ _ _ _ _ _
  | _ => rfl

/-- A dropped fault's record leaves the scheduler as it stands. -/
theorem recordDroppedFault_scheduler_eq (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (opCode : UInt32)
    (tid : SeLe4n.ThreadId) (x0 : UInt64) (fault : Fault) (s : SystemState) :
    (recordDroppedFault ctx executingCore opCode tid x0 fault s).scheduler = s.scheduler := by
  cases fault with
  | capFault a r lf =>
    rw [recordDroppedFault_capFault]; exact recordSyscallRefusal_scheduler_eq _ _ _ _ _ _ _
  | _ => rfl

/-- `recordDroppedFault` of the capability fault a refusal's words name
(`KernelError.capFaultLookup`), on the words: the lookup fault's words are the
refusal's own payload words when it is a failed lookup, and
`missingCapability 0`'s otherwise. -/
@[inline] def recordDroppedLookupW (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (opCode : UInt32)
    (tid : SeLe4n.ThreadId) (x0 : UInt64) (d : Nat) (w1 w2 w3 w4 : UInt64)
    (s : SystemState) : SystemState :=
  if d = (KernelError.failedLookup false .invalidRoot).toDiscriminant then
    recordSyscallRefusalW ctx executingCore opCode tid d 0 w1 w2 w3 w4 x0 s
  else
    recordSyscallRefusalW ctx executingCore opCode tid
      (KernelError.failedLookup false .invalidRoot).toDiscriminant 0
      ((LookupFault.missingCapability 0).word 0) ((LookupFault.missingCapability 0).word 1)
      ((LookupFault.missingCapability 0).word 2) ((LookupFault.missingCapability 0).word 3) x0 s

theorem recordDroppedLookupW_eq (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (opCode : UInt32)
    (tid : SeLe4n.ThreadId) (x0 : UInt64) (e : KernelError) (s : SystemState) :
    recordDroppedLookupW ctx executingCore opCode tid x0 e.toDiscriminant
        (e.payloadWord 1) (e.payloadWord 2) (e.payloadWord 3) (e.payloadWord 4) s =
      recordSyscallRefusal ctx executingCore opCode tid (.failedLookup false e.capFaultLookup) x0 s := by
  rw [← recordSyscallRefusalW_eq]
  unfold recordDroppedLookupW
  cases e with
  | failedLookup w f => rfl
  | _ => simp [KernelError.toDiscriminant, KernelError.capFaultLookup, KernelError.payloadWord]

/-- A receive-phase fault is never dropped, whatever the syscall. -/
theorem syscallDropsCapFault_recv (syscallId : UInt32) :
    syscallDropsCapFault syscallId true = false := rfl

/-- A blocking invocation's fault is never dropped: `Call` and `Send` run
`handleInvocation` with `isBlocking`. -/
theorem syscallDropsCapFault_blocking (s : Syscall) (inRecv : Bool)
    (h : s.invocationBlocks = true) :
    syscallDropsCapFault s.number.toUInt32 inRecv = false := by
  unfold syscallDropsCapFault
  rw [Syscall.numberDropsInvocationFault_number]
  cases s <;> simp_all [Syscall.invocationBlocks, Syscall.dropsInvocationFault]

/-- An invoke-phase fault of `NBSend`, or of the invoke phase of `ReplyRecv`,
`NBSendRecv` or `NBSendWait`, is dropped. -/
theorem syscallDropsCapFault_nonBlocking (s : Syscall)
    (h : s.dropsInvocationFault = true) :
    syscallDropsCapFault s.number.toUInt32 false = true := by
  unfold syscallDropsCapFault
  rw [Syscall.numberDropsInvocationFault_number, h]
  rfl

/-- WS-SX SX53.3 part 2 (D94): **the internal code the entry's arm answered**,
read off the refusal-carrying entry itself (`syscallEntryCheckedR`), whose delete
arms hand on their loop's stop bit as `preempted` (or `deleteStuck`): the stop
bit has one owner, and the seam reads it from the arm, not from the state. -/
noncomputable def syscallEntryInternalCode (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState) : Option KernelError :=
  match syscallEntryCheckedR ctx executingCore st with
  | .error (e, _) => if e.isInternal then some e else none
  | .ok _ => none

/-- **The outcome of a committed entry**: the syscall's success, or, where the
arm answered an internal code (`syscallEntryInternalCode`), the refusal answer
for it, which restarts a preempted syscall and answers a stuck delete's
`illegalState` (`KernelError.abi`). -/
noncomputable def syscallOkOutcome (syscallNum opCode : UInt32) (st : SystemState) (tid : SeLe4n.ThreadId) :
    Option KernelError → Architecture.SyscallOutcome
  | none => syscallSuccessOutcome syscallNum opCode st tid
  | some c =>
    Architecture.SyscallOutcome.ofRefusal c (.returns (Architecture.errorFrameFor st tid c.abi))

/-- The ledger records no internal code. -/
theorem recordSyscallRefusal_internal (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (syscallId : UInt32) (tid : SeLe4n.ThreadId)
    {ke : KernelError} (x0 : UInt64) (st : SystemState) (hI : ke.isInternal = true) :
    recordSyscallRefusal ctx executingCore syscallId tid ke x0 st = st := by
  unfold recordSyscallRefusal
  split
  · rfl
  · split
    · rfl
    · rw [if_pos hI]

/-- WS-RC R2.B.1 (restated at the WS-RA type): the pure typed-ABI entry
    point behind the `lean_syscall_dispatch_cross_core` export
    (`Kernel/SyscallDispatchEntry.lean`).

`syscallId` is **seL4's syscall number** (WS-SX SX7.2): `1` (`Call`) to `11`
(`Yield`), the trapped `x7` negated (`Syscall.numberOfWord`), never an
operation.  The spill writes its word back into `x7` (`Syscall.wordOfNumber`),
and the operation the syscall invokes is selected on the spilled state from
the syscall, the invoked capability's type and the label in `x1`
(`seamOperationCode`), as seL4's `handleSyscall` and `decodeInvocation` do.
How the seam answers depends on the syscall alone: only a `Call` receives an
error frame, and a fault is dropped by `syscallDropsFault`.

Pipeline:
  1. Look up `(st.scheduler.currentOnCore executingCore)` (must be `some` on a real syscall,
     and not an idle thread, which runs the kernel's own loop and never traps from EL0).
  2. Spill the FFI register values into the current thread's TCB
     `registerContext` (matches the ARM64 trap handler's spill).  The
     message info is the trapped `x1` word and nothing else: the decode
     reads it from the `x1` slot (`layout.msgInfoReg`), so the seam takes
     one `x1` and no second "message info" argument that could disagree
     with it (the `v0.36.47` audit's `msgInfo` row; the guard that
     compared the two was reachable only from a host test).
  3. Invoke `syscallEntryChecked` with the deployment's labeling
     context and the canonical `arm64DefaultLayout`.
  4. Hand back a `SyscallOutcome` (WS-RA, plan §3.1/§3.5): on success
     `syscallSuccessOutcome` decides `blocks` from the caller's post-state
     or composes the shape-driven return frame; on failure a **computed**
     error frame carries the status label on `x1`
     (`Architecture.errorFrame`), staged into no TCB
     (`syscallDispatchFromAbi_error_stages_no_frame`).
  5. WS-SM SM9.B.9: on failure, additionally record the attributed refusal
     for the syscalls `refusalSeamClass` admits.  This is the *only* way the
     committed error state differs from the argument-spilled one, it is
     invisible to the caller and to every observer
     (`refusalLedger_write_is_caller_invisible`, `recordSyscallRefusal_frame`),
     and it preserves the bundle
     (`recordSyscallRefusal_preserves_proofLayerInvariantBundle`).
  6. PR #887 review round 3: on failure, when the refusal is the syscall's
     **failed capability lookup** (`syscallCapFaultOf`: the resolution the
     dispatcher's gate ran, on a syscall `capFaultReceivePhase?` names),
     deliver a `capFault` to the thread's fault handler instead of returning
     the error — seL4's `handleInvocation` / `handleRecv` — and hand back
     `.faulted` (outcome tag 2; PR #887 review round 5): a delivered fault,
     on which the trap layer resumes the staged successor (WS-BP BP7.6), or
     halts where none was, as it does for an unknown-syscall delivery, never the `.blocks` sentinel that would
     resume the thread past the `SVC`.
     The trap frame's `ELR_EL1`, `SPSR_EL1`, `SP_EL0` and `x30` cross for
     this: the fault context is built from the spilled window
     (`syscallWindow`) with the `SVC` instruction as the restart PC
     (`svcFaultIP`), so a payload-free reply re-issues the syscall.

`x6` is the trapped reply register (seL4-MCS `replyRegister`): the spill
writes it into the caller's context with `x0`–`x5` and `x7`, so the decode
reads the reply capability the thread trapped with on the seam alone, and it
crosses into the fault window (`syscallWindow`), so a capability fault's
context carries what the thread held at the `SVC`.  The IPC buffer is `tcb.ipcBuffer` (set by
`tcbSetIPCBuffer`), never a register. -/
noncomputable def syscallDispatchFromAbi
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 : UInt64)
    (elr spsr spEl0 x30 : UInt64) : Kernel Architecture.SyscallOutcome :=
  fun st =>
    -- Errors ride the x1 label as frames computed HERE, never staged into any
    -- TCB (WS-RA RA.B.4, `syscallDispatchFromAbi_error_stages_no_frame`).  The
    -- pre-dispatch rejection below returns the pre-state itself; the entry
    -- rejection returns the argument-spilled state plus the SM9.B refusal
    -- record, which is projection-invisible and bundle-preserving.
    -- WS-SM SM6.A: resolve the caller on the *executing* (trapping) core, not
    -- the boot core, so a secondary-core syscall acts on that core's current
    -- thread; the cross-core dispatch seam reads `executingCore` from the
    -- hardware (`currentCoreId`).
    match (st.scheduler.currentOnCore executingCore) with
    | none => .ok (.returns (Architecture.errorFrame .illegalState false), st)
    | some tid =>
      -- An idle thread runs the kernel's own loop at EL1 and never executes an
      -- `SVC` (seL4's idle thread makes no system calls), so a syscall the
      -- model attributes to one is refused as on a core with no thread.
      if SeLe4n.Kernel.isIdleThreadId tid then
        .ok (.returns (Architecture.errorFrame .illegalState false), st) else
      let stRegs := writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6
      let layout := SeLe4n.arm64DefaultLayout
      match syscallEntryChecked ctx layout executingCore 32 stRegs with
      | .error ke =>
          -- WS-SX SX4: a receive that cancelled its busy reply's holder before
          -- its refusal hands back the cancelled state, the cancel committed as
          -- seL4-MCS commits `cancelIPC`; every other refusal writes nothing
          -- before it and hands back `stRegs` (`cancelReceiveBusyReply`).  The
          -- fault the refusal raises reads each lookup where it ran
          -- (`syscallCapFaultAt`).
          let stR := cancelReceiveBusyReply ctx executingCore stRegs
          match syscallCapFaultAt ctx layout stRegs stR tid ke with
          | some fault =>
              -- PR #887 review round 3: a syscall whose capability lookup
              -- failed is **delivered**, not returned — seL4's
              -- `handleInvocation` / `handleRecv` `CapFault`.  The outcome
              -- is `.faulted` (tag 2): the thread now waits on its handler,
              -- no frame exists for it, and the trap layer halts rather
              -- than resumes it (PR #887 review round 5).  WS-SX SX7.2: a
              -- non-blocking invocation runs `handleInvocation` without
              -- `isBlocking`, so its invoke-phase fault is dropped and the
              -- thread resumes with the registers it trapped with; a
              -- receive-phase fault is always delivered (`syscallDropsFault`).
              -- The dropped fault is recorded in the refusal ledger as the
              -- refusal it was (`recordDroppedFault`), invisible to the caller.
              if syscallDropsFault syscallId fault then
                .ok (.resumes, recordDroppedFault ctx executingCore (seamOperationCode stRegs tid)
                  tid x0 fault stR) else
              .ok (.faulted,
                   deliverSyscallCapFault ctx executingCore stR tid fault
                     (syscallWindow syscallId x0 x1 x2 x3 x4 x5 x6 spEl0 x30)
                     elr spsr)
          | none =>
              -- WS-SM SM9.B.9: the refusal seam.  The outcome is the error
              -- frame computed from `ke` alone — bit-identical to what this
              -- arm returned before the ledger existed — and the committed
              -- state additionally carries the attributed refusal record, for
              -- the syscalls the total `refusalSeamClass` admits.
              -- `recordRefusal` is total, so this adds no failure mode the
              -- caller could observe (`refusalLedger_write_is_caller_invisible`),
              -- and it writes a different structure from the trail, so refusals
              -- can never exhaust the trail's fail-closed capacity
              -- (`refusalWrite_declassificationAuditLog_eq`).
              -- The payload rides in `x2`-`x5`, and a fifth word goes to the
              -- caller's IPC buffer (`recordErrorOverflow`, seL4's `setMR`).
              -- WS-SX SX7.2: only a `Call` receives the error (seL4's
              -- `handleInvocation`, `if (isCall) replyFromKernel_error`); any
              -- other syscall writes no message register and no IPC-buffer
              -- word, and the thread resumes with the registers it trapped
              -- with (`.resumes`).
              -- WS-SX SX53.3 part 2 (D94): the frame carries `ke.abi`, never an
              -- internal code, and `preempted` restarts the syscall instead; an
              -- internal code is answered as a `Call`'s refusal on any syscall, so
              -- a stuck delete is answered `illegalState` rather than resumed.
              if syscallId = Syscall.call.number.toUInt32 ∨ ke.isInternal = true then
                .ok (Architecture.SyscallOutcome.ofRefusal ke
                       (.returns (Architecture.errorFrameFor stR tid ke.abi)),
                     recordSyscallRefusal ctx executingCore (seamOperationCode stRegs tid) tid ke x0
                       (Architecture.recordErrorOverflow stR tid ke.abi))
              else
                .ok (Architecture.SyscallOutcome.ofRefusal ke .resumes,
                     recordSyscallRefusal ctx executingCore (seamOperationCode stRegs tid) tid ke x0 stR)
      | .ok ((), st') =>
          -- WS-SX SX53.3 part 2 (D94): the specification commits a stopped
          -- delete's state; the arm's own answer says whether it stopped
          -- (`syscallEntryInternalCode`), and the seam restarts the syscall.
          .ok (syscallOkOutcome syscallId (seamOperationCode stRegs tid) st' tid
                (syscallEntryInternalCode ctx executingCore stRegs), st')

/-- **WS-RR RR7.3**: the FFI argument spill leaves the scheduler untouched.

`writeFfiRegistersToTcb` rewrites one TCB's register mirror in the object store
and nothing else, so the thread the entry finds on the executing core is the one
the seam resolved before spilling. -/
theorem writeFfiRegistersToTcb_scheduler
    (st : SystemState) (tid : SeLe4n.ThreadId) (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 : UInt64) :
    (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6).scheduler = st.scheduler := by
  unfold writeFfiRegistersToTcb
  exact SystemState.updateTcb_scheduler st tid _

/-- WS-ZA ZA6.31: a refusal of the entry, handed on as the specification hands
it on: a refusal `syscallCapFaultOf` reads as a capability fault to `onFault`,
any other refusal to `onRefuse`, a committed state to `onOk`. -/
@[inline] def syscallRefusalOutcome {β : Type} (tid : SeLe4n.ThreadId)
    (onFault : SystemState → Fault → β) (onRefuse : KernelError → SystemState → β)
    (onOk : SystemState → β) (r : Except (KernelError × SystemState) (Unit × SystemState)) : β :=
  match r with
  | .error (ke, s) =>
    match syscallCapFaultOf SeLe4n.arm64DefaultLayout s tid ke with
    | some fault => onFault s fault
    | none => onRefuse ke s
  | .ok ((), st') => onOk st'

/-- A refusal of the entry handed on as the specification hands it on, the
fault it raises read where each lookup ran (`syscallCapFaultAt`, `st` the state
the entry was handed): a capability fault to `onFault`, any other refusal to
`onRefuse`, a committed state to `onOk`. -/
@[inline] def syscallRefusalOutcomeAt {β : Type} (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (st : SystemState)
    (onFault : SystemState → Fault → β) (onRefuse : KernelError → SystemState → β)
    (onOk : SystemState → β) (r : Except (KernelError × SystemState) (Unit × SystemState)) : β :=
  match r with
  | .error (ke, s) =>
    match syscallCapFaultAt ctx SeLe4n.arm64DefaultLayout st s tid ke with
    | some fault => onFault s fault
    | none => onRefuse ke s
  | .ok ((), st') => onOk st'

/-- WS-ZA ZA6.31: an operand dispatch's arm result, whose refusals no
resolution raised (`syscallEntryCheckedK_spec`): a refusal to `onRefuse`, a
committed state to `onOk`. -/
@[inline] def syscallArmOutcome {β : Type} (onRefuse : KernelError → SystemState → β)
    (onOk : SystemState → β) (r : Except (KernelError × SystemState) (Unit × SystemState)) : β :=
  match r with
  | .error (ke, s) => onRefuse ke s
  | .ok ((), st') => onOk st'

/-- WS-ZA ZA6.31: an operand's failed resolution, as the entry found it: on a
syscall seL4 faults on, the capability fault built from the operand's address
word, the syscall's phase and the resolution's error, handed to
`onLookupFault` as those words; otherwise the refusal. -/
@[inline] def syscallLookupOutcome {β : Type}
    (onLookupFault : SystemState → UInt64 → Bool → KernelError → β)
    (onRefuse : KernelError → SystemState → β) (sid : SyscallId) (capAddr : SeLe4n.CPtr)
    (e : KernelError) (s : SystemState) : β :=
  match capFaultReceivePhase? sid with
  | some inRecv => onLookupFault s capAddr.word inRecv e
  | none => onRefuse e s

/-- A refusal that names a reply capability's fault is a receive's, which
faults in the receive phase. -/
theorem capFaultReceivePhase?_of_receiveReplyFaults (gate : SyscallGate)
    (decoded : SeLe4n.Model.SyscallDecodeResult) (st : SystemState)
    (ke : KernelError) (replyAddr : SeLe4n.CPtr) (lf : LookupFault)
    (h : receiveReplyFaults gate decoded st ke = some (replyAddr, lf)) :
    capFaultReceivePhase? decoded.syscallId = some true := by
  have hN : syscallNamesReply decoded.syscallId = true := by
    cases hX : syscallNamesReply decoded.syscallId
    · rw [receiveReplyFaults_none_of_namesReply gate decoded st ke hX] at h
      cases h
    · rfl
  revert hN
  cases decoded.syscallId <;> simp [syscallNamesReply, capFaultReceivePhase?]

/-- `syscallEntryCheckedK_outcome_eq` where a reply-receive's receive
capability was looked up after its reply (WS-SX SX36.1): the after-reply
outcome is the decision `syscallCapFaultAt` takes on the post-reply lookup. -/
theorem syscallEntryCheckedK_outcome_eq_afterReply {β : Type} (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState)
    (tid : SeLe4n.ThreadId) (hCur : st.scheduler.currentOnCore executingCore = some tid)
    (onFault : SystemState → Fault → β) (onRefuse : KernelError → SystemState → β)
    (onOk : SystemState → β) (onLookupFault : SystemState → UInt64 → Bool → KernelError → β)
    (hF : ∀ s w b e, onLookupFault s w b e = onFault s (.capFault w b e.capFaultLookup))
    (result : β)
    (hA : ReplyRecvAfterReplyOutcome ctx executingCore st (syscallArmOutcome onRefuse onOk)
      (syscallLookupOutcome onLookupFault onRefuse) result) :
    result = syscallRefusalOutcomeAt ctx tid st onFault onRefuse onOk
        (syscallEntryCheckedR ctx executingCore st) := by
  obtain ⟨tid', tcb, decoded, gate, q, hCur', hObj, hDec, hRR, hRo, hK⟩ := hA
  rw [hCur] at hCur'
  cases hCur'
  obtain ⟨tcb', e0, hT, hG, -, -⟩ := replyRecvRefusedOnEntry?_some hRo
  rw [hObj] at hT
  cases hT
  subst hG
  have hFlT := replyRecvLooksUpAfterReply_of_some hRR hRo
  have hPh : capFaultReceivePhase? decoded.syscallId = some true := by rw [hRR]; rfl
  have hRFn : ∀ g s ke, receiveReplyFaults g (replyRecvDecodeNorm decoded) s ke =
      receiveReplyFaults g decoded s ke := by
    intro g s ke
    unfold receiveReplyFaults receiveReplyFault? receiveReplyAddr?
    simp only [replyRecvDecodeNorm, hRR]
  have hLO : ∀ a e s, syscallLookupOutcome onLookupFault onRefuse .replyRecv a e s =
      onFault s (.capFault a.word true e.capFaultLookup) := fun a e s => hF s a.word true e
  rw [hK]
  cases hR : syscallEntryCheckedR ctx executingCore st with
  | ok v => obtain ⟨⟨⟩, st'⟩ := v; rfl
  | error p =>
    obtain ⟨ke, s⟩ := p
    unfold replyRecvAfterReplyOutcome
    simp only [hRFn]
    unfold syscallRefusalOutcomeAt syscallCapFaultAt replyRecvCallerGate
    simp only [hObj, hDec, hPh, hFlT, ↓reduceIte, replyRecvDecodeNorm]
    cases syscallOperandLookup decoded.syscallId
        { callerId := tid, cspaceRootCap := tcb.spaceCells[0], capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId }
        (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) st with
    | ok _ =>
      cases receiveReplyFaults { callerId := tid, cspaceRootCap := callerCspaceRoot s tid, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId }
          decoded s ke with
      | none => rfl
      | some p => obtain ⟨ra, lf⟩ := p; simp only [hLO]; rfl
    | error p0 =>
      cases syscallOperandLookup decoded.syscallId
          { callerId := tid, cspaceRootCap := tcb.spaceCells[0], capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId }
          (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) s with
      | error p1 =>
        obtain ⟨a, e⟩ := p1
        by_cases hE : e = ke
        · simp only [hE, ↓reduceIte, hLO]
        · simp only [hE, ↓reduceIte]
          cases receiveReplyFaults { callerId := tid, cspaceRootCap := callerCspaceRoot s tid, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId }
              decoded s ke with
          | none => rfl
          | some p => obtain ⟨ra, lf⟩ := p; simp only [hLO]; rfl
      | ok _ =>
        cases receiveReplyFaults { callerId := tid, cspaceRootCap := callerCspaceRoot s tid, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId }
            decoded s ke with
        | none => rfl
        | some p => obtain ⟨ra, lf⟩ := p; simp only [hLO]; rfl

/-- WS-ZA ZA6.31: **the entry's lookup reused.**  Running the entry as
`syscallEntryCheckedK`, with a failed operand resolution delivered from the
words the entry already holds, is the specification's handling of
`syscallEntryCheckedR`'s result, where `syscallCapFaultOf` decodes and resolves
the operand again: the resolution the entry ran is the one the fault reads. -/
theorem syscallEntryCheckedK_outcome_eq {β : Type} (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState)
    (tid : SeLe4n.ThreadId) (hCur : st.scheduler.currentOnCore executingCore = some tid)
    (onFault : SystemState → Fault → β) (onRefuse : KernelError → SystemState → β)
    (onOk : SystemState → β) (onLookupFault : SystemState → UInt64 → Bool → KernelError → β)
    (hF : ∀ s w b e, onLookupFault s w b e = onFault s (.capFault w b e.capFaultLookup)) :
    syscallEntryCheckedK ctx executingCore st (syscallRefusalOutcome tid onFault onRefuse onOk)
        (syscallArmOutcome onRefuse onOk) (syscallLookupOutcome onLookupFault onRefuse) =
      syscallRefusalOutcomeAt ctx tid st onFault onRefuse onOk
        (syscallEntryCheckedR ctx executingCore st) := by
  -- Every refusal but an internal code hands back the entry's report
  -- (`syscallEntryCheckedR_agrees`).
  have hState : ∀ ke s, syscallEntryCheckedR ctx executingCore st = .error (ke, s) →
      ke.isInternal = false → s = cancelReceiveBusyReply ctx executingCore st := fun ke s hE hI =>
    ((syscallEntryCheckedR_agrees ctx executingCore st).error_of_not_internal hE hI).2
  rcases syscallEntryCheckedK_spec_fixedReport ctx executingCore st
      (syscallRefusalOutcome tid onFault onRefuse onOk) (syscallArmOutcome onRefuse onOk)
      (syscallLookupOutcome onLookupFault onRefuse) with
    ⟨h, hFix⟩ | ⟨tid', tcb, decoded, hCur', hObj, hDec, hFl, h⟩ | hA
  · rw [h]
    cases hR : syscallEntryCheckedR ctx executingCore st with
    | ok v => obtain ⟨⟨⟩, st'⟩ := v; rfl
    | error p =>
      obtain ⟨ke, s⟩ := p
      cases hI : ke.isInternal
      · have hs : s = st := (hState ke s hR hI).trans hFix
        subst hs
        simp only [syscallRefusalOutcome, syscallRefusalOutcomeAt, syscallCapFaultAt_self]
      · simp only [syscallRefusalOutcome, syscallRefusalOutcomeAt,
          syscallCapFaultOf_internal _ _ _ hI, syscallCapFaultAt_internal _ _ _ _ _ hI]
  rotate_left
  · exact syscallEntryCheckedK_outcome_eq_afterReply ctx executingCore st tid hCur onFault onRefuse
      onOk onLookupFault hF _ hA
  rw [hCur] at hCur'
  cases hCur'
  rcases h with ⟨hK, hNe⟩ | ⟨a, e, s, hK, hE, hRes⟩ | ⟨ke, s, replyAddr, lf, hK, hE, hNe, hRF⟩
  · rw [hK]
    cases hR : syscallEntryCheckedR ctx executingCore st with
    | ok v => obtain ⟨⟨⟩, st'⟩ := v; rfl
    | error p =>
      obtain ⟨ke, s⟩ := p
      obtain ⟨hNe', hRF⟩ := hNe ke s hR
      have hNone : syscallCapFaultAt ctx SeLe4n.arm64DefaultLayout st s tid ke = none := by
        unfold syscallCapFaultAt
        simp only [hObj, hDec]
        cases capFaultReceivePhase? decoded.syscallId with
        | none => rfl
        | some inRecv =>
          simp only
          cases hG : syscallOperandLookup decoded.syscallId ⟨tid, tcb.spaceCells[0],
              decoded.capAddr, syscallRequiredRight decoded.syscallId⟩
              (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) st with
          | ok _ => simp only [hRF]
          | error p =>
            obtain ⟨a, e⟩ := p
            simp only [hFl, Bool.false_eq_true, hNe' a e hG, ↓reduceIte, hRF]
      simp only [syscallArmOutcome, syscallRefusalOutcomeAt, hNone]
  · rw [hK, hE]
    simp only [syscallLookupOutcome, syscallRefusalOutcomeAt]
    unfold syscallCapFaultAt
    simp only [hObj, hDec]
    cases capFaultReceivePhase? decoded.syscallId with
    | none => rfl
    | some inRecv => simp only [hRes, hFl, Bool.false_eq_true, ↓reduceIte, hF]
  · rw [hK, hE]
    have hPhase := capFaultReceivePhase?_of_receiveReplyFaults _ decoded s ke replyAddr lf hRF
    simp only [syscallLookupOutcome, syscallRefusalOutcomeAt, hPhase]
    unfold syscallCapFaultAt
    simp only [hObj, hDec, hPhase]
    cases hG : syscallOperandLookup decoded.syscallId ⟨tid, tcb.spaceCells[0],
        decoded.capAddr, syscallRequiredRight decoded.syscallId⟩
        (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) st with
    | ok _ => simp only [hRF, hF]; rfl
    | error p =>
      obtain ⟨a, e⟩ := p
      simp only [hFl, Bool.false_eq_true, hNe a e hG, ↓reduceIte, hRF, hF]; rfl

/-- WS-ZA ZA6.31: a capability fault the entry's own resolution raised,
delivered from its words: the operand's address word, the syscall's phase and
the resolution's refusal as its discriminant `d` and payload words `w1`–`w4`
(a failed lookup's type word and fields), with the trap frame's registers.
The lookup failure's two stored words are computed on those words
(`LookupFault.storedWordOfWords`), a refusal other than a failed lookup being
`missingCapability 0` (`KernelError.capFaultLookup`), so neither the error nor
the fault is built (WS-SX SX2).  Out of line, so the entry's every
failed-resolution site calls it with scalars; `deliverSyscallLookupFault_eq`
is `deliverSyscallCapFault` of the fault the refusal names. -/
@[noinline] def deliverSyscallLookupFault (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState)
    (tid : SeLe4n.ThreadId) (capWord : UInt64) (inRecv : Bool) (d : Nat)
    (w1 w2 w3 w4 : UInt64)
    (syscallId : UInt32) (x0 x1 x2 x3 x4 x5 x6 spEl0 x30 elr spsr : UInt64) :
    SystemState :=
  let failed := d = (KernelError.failedLookup false .invalidRoot).toDiscriminant
  faultDeliveredWords ctx st (Fault.capFault 0 false .invalidRoot).kindCode inRecv capWord
    (if failed then LookupFault.guardWordOfWords w1 w3 else 0)
    (if failed then LookupFault.storedWordOfWords w1 w2 w3 w4
     else (LookupFault.missingCapability 0).storedWord)
    (svcFaultIP elr) spsr (syscallWindow syscallId x0 x1 x2 x3 x4 x5 x6 spEl0 x30)
    executingCore tid

/-- **The lookup fault delivered from a refusal's words is the capability
fault the refusal names.** -/
theorem deliverSyscallLookupFault_eq (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState)
    (tid : SeLe4n.ThreadId) (capWord : UInt64) (inRecv : Bool) (e : KernelError)
    (syscallId : UInt32) (x0 x1 x2 x3 x4 x5 x6 spEl0 x30 elr spsr : UInt64) :
    deliverSyscallLookupFault ctx executingCore st tid capWord inRecv e.toDiscriminant
        (e.payloadWord 1) (e.payloadWord 2) (e.payloadWord 3) (e.payloadWord 4)
        syscallId x0 x1 x2 x3 x4 x5 x6 spEl0 x30 elr spsr =
      deliverSyscallCapFault ctx executingCore st tid (.capFault capWord inRecv e.capFaultLookup)
        (syscallWindow syscallId x0 x1 x2 x3 x4 x5 x6 spEl0 x30) elr spsr := by
  rw [deliverSyscallCapFault_eq_impl]
  unfold deliverSyscallLookupFault deliverSyscallCapFaultImpl
  have hw : (if e.toDiscriminant = (KernelError.failedLookup false .invalidRoot).toDiscriminant
        then LookupFault.guardWordOfWords (e.payloadWord 1) (e.payloadWord 3) else 0) =
          e.capFaultLookup.guardWord ∧
      (if e.toDiscriminant = (KernelError.failedLookup false .invalidRoot).toDiscriminant
        then LookupFault.storedWordOfWords (e.payloadWord 1) (e.payloadWord 2) (e.payloadWord 3)
          (e.payloadWord 4)
        else (LookupFault.missingCapability 0).storedWord) = e.capFaultLookup.storedWord := by
    cases e with
    | failedLookup w f =>
      simp only [KernelError.payloadWord, KernelError.capFaultLookup,
        ← LookupFault.guardWord_ofWords (f.word 0) (f.word 1) (f.word 2) (f.word 3),
        ← LookupFault.storedWord_ofWords, LookupFault.ofWords_word]
      exact ⟨if_pos rfl, if_pos rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  dsimp only
  rw [hw.1, hw.2]
  rfl

/-- WS-ZA ZA4: a completed caller's boundary words, read off its post-state:
`syscallSuccessOutcome`'s words (`returnOutcomeWords_eq`) with a value shape's
frame read register by register, so neither the frame nor the outcome is
built.  A `Send`, `NBSend` or `Yield` answers the caller's own `x0`-`x5`, a
`.unit` operation the empty reply over the caller's own `x2`-`x5`. -/
@[inline] def returnOutcomeWords (syscallNum syscallId : UInt32) (st : SystemState)
    (tid : SeLe4n.ThreadId) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  match st.getTcb? tid with
  | some tcb =>
      if Architecture.tcbWithholdsReply tcb then (1, 0, 0, 0, 0, 0, 0)
      else if Syscall.numberReturnsNothing syscallNum then
        (0, tcb.registerContext.x0, tcb.registerContext.x1, tcb.registerContext.x2,
         tcb.registerContext.x3, tcb.registerContext.x4, tcb.registerContext.x5)
      else
        match ((SyscallId.ofNat? syscallId.toNat).map Architecture.syscallReturnShape).getD
            .unit with
        | .unit =>
            (0, 0, 0, tcb.registerContext.x2, tcb.registerContext.x3, tcb.registerContext.x4,
             tcb.registerContext.x5)
        | _ =>
            (0, tcb.registerContext.x0, tcb.registerContext.x1, tcb.registerContext.x2,
             tcb.registerContext.x3, tcb.registerContext.x4, tcb.registerContext.x5)
  | none => (1, 0, 0, 0, 0, 0, 0)

theorem returnOutcomeWords_eq (syscallNum syscallId : UInt32) (st : SystemState)
    (tid : SeLe4n.ThreadId) :
    (syscallSuccessOutcome syscallNum syscallId st tid).words =
      returnOutcomeWords syscallNum syscallId st tid := by
  unfold syscallSuccessOutcome syscallReturnOutcome returnOutcomeWords
  simp only [Architecture.tcbWithholdsReply_eq]
  generalize ((SyscallId.ofNat? syscallId.toNat).map Architecture.syscallReturnShape).getD
    .unit = shape
  cases hT : st.getTcb? tid with
  | none =>
    cases hN : Syscall.numberReturnsNothing syscallNum <;>
      simp [Architecture.SyscallOutcome.words, Architecture.SyscallOutcome.tagWord,
        Architecture.SyscallOutcome.mailboxFrame, Architecture.SyscallReturnFrame.zero]
  | some tcb =>
    cases hR : tcb.isRunnable
    · cases hN : Syscall.numberReturnsNothing syscallNum <;>
        simp [hR, Architecture.SyscallOutcome.words, Architecture.SyscallOutcome.tagWord,
          Architecture.SyscallOutcome.mailboxFrame, Architecture.SyscallReturnFrame.zero]
    · cases hN : Syscall.numberReturnsNothing syscallNum
      · simp only [hR, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Architecture.SyscallOutcome.words,
          Architecture.SyscallOutcome.tagWord, Architecture.SyscallOutcome.mailboxFrame,
          Architecture.readReturnFrame, hT]
        cases shape <;>
          simp [Architecture.frameForShape, Architecture.emptyReplyFrame,
            SeLe4n.RegisterFile.gpr, SeLe4n.RegisterFile.word, SeLe4n.RegisterFile.wordOfByte,
            Architecture.trapFrameWordCount]
      · cases shape <;>
          simp [hR, hT, Architecture.SyscallOutcome.words, Architecture.SyscallOutcome.tagWord,
            Architecture.SyscallOutcome.mailboxFrame, Architecture.readReturnFrame,
            SeLe4n.RegisterFile.gpr, SeLe4n.RegisterFile.word, SeLe4n.RegisterFile.wordOfByte,
            Architecture.trapFrameWordCount]

/-- **A refusal's boundary words, as scalars**: tag `0` and the error frame's
six words (`errorFrame`'s `x1` label and length, the payload's first four words
in `x2`-`x5`), read from the error's fields without building the frame or its
outcome, so a refused syscall allocates neither (`errorOutcomeWords_eq`). -/
@[inline] def errorOutcomeWords (ke : KernelError) (overflowWritten : Bool) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  (0, 0, Architecture.errorInfoWord ke (ke.messageLength overflowWritten),
    ke.payloadWord 0, ke.payloadWord 1, ke.payloadWord 2, ke.payloadWord 3)

theorem errorOutcomeWords_eq (ke : KernelError) (w : Bool) :
    errorOutcomeWords ke w =
      (Architecture.SyscallOutcome.returns (Architecture.errorFrame ke w)).words :=
  rfl

/-- A refusal answered to `tid` in `s`: on a `Call` (`syscallId`, seL4's
number), its words, with the fifth payload word written to the caller's IPC
buffer where it has one (`recordErrorOverflow`); on any other syscall an
unchanged resume and nothing written (WS-SX SX7.2, seL4's `handleInvocation`
replies only `if (isCall)`); either way the refusal of the selected operation
`opCode` recorded.  The frame carries `ke.abi`, never an internal code
(`errorRefusalWords_frame_abi`), and the internal code `preempted` restarts the
syscall instead, on any syscall, with no frame (WS-SX SX53.3 part 2, D94); the
ledger records no internal code (`recordSyscallRefusal`). -/
@[inline] noncomputable def errorRefusalWords (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (syscallId opCode : UInt32)
    (tid : SeLe4n.ThreadId) (x0 : UInt64) (ke : KernelError) (s : SystemState) :
    (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) × SystemState :=
  if syscallId = Syscall.call.number.toUInt32 ∨ ke.isInternal = true then
    (if ke.toDiscriminant = KernelError.preempted.toDiscriminant then
        Architecture.SyscallOutcome.restarts.words
      else errorOutcomeWords ke.abi (Architecture.errorOverflowPAddr? s tid ke.abi).isSome,
      recordSyscallRefusal ctx executingCore opCode tid ke x0
        (Architecture.recordErrorOverflow s tid ke.abi))
  else
    ((Architecture.SyscallOutcome.ofRefusal ke .resumes).words,
      recordSyscallRefusal ctx executingCore opCode tid ke x0 s)

/-- **No refusal's words encode an internal code**: they are a restart's, an
unchanged resume's, or the error frame of an error inside the ABI. -/
theorem errorRefusalWords_frame_abi (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (syscallId opCode : UInt32)
    (tid : SeLe4n.ThreadId) (x0 : UInt64) (ke : KernelError) (s : SystemState) :
    (errorRefusalWords ctx executingCore syscallId opCode tid x0 ke s).1 =
        Architecture.SyscallOutcome.restarts.words ∨
      (errorRefusalWords ctx executingCore syscallId opCode tid x0 ke s).1 =
        Architecture.SyscallOutcome.resumes.words ∨
      ∃ ke' w, ke'.isInternal = false ∧
        (errorRefusalWords ctx executingCore syscallId opCode tid x0 ke s).1 =
          (Architecture.SyscallOutcome.returns (Architecture.errorFrame ke' w)).words := by
  unfold errorRefusalWords Architecture.SyscallOutcome.ofRefusal
  split
  · split
    · exact .inl rfl
    · exact .inr (.inr ⟨ke.abi, _, KernelError.abi_isInternal ke, rfl⟩)
  · split
    · exact .inl rfl
    · exact .inr (.inl rfl)

/-- **A refusal answered from its words** (D2b): `errorRefusalWords` for a
refusal handed on as its discriminant `d` and payload words `w0`–`w4`, so the
answer builds no error (`errorRefusalWordsW_eq`). -/
@[inline] def errorRefusalWordsW (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (syscallId opCode : UInt32)
    (tid : SeLe4n.ThreadId) (x0 : UInt64) (d : Nat) (w0 w1 w2 w3 w4 : UInt64)
    (s : SystemState) :
    (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) × SystemState :=
  if syscallId = Syscall.call.number.toUInt32 ∨ KernelError.kernelErrorAbiBound ≤ d then
    let da := KernelError.abiDiscriminant d
    let len := KernelError.payloadLengthOfWords da w1
    let msgLen :=
      if len ≤ 4 then len
      else if Architecture.errorOverflowWritten s tid len then len else 4
    let s' := recordSyscallRefusalW ctx executingCore opCode tid d w0 w1 w2 w3 w4 x0
      (Architecture.recordErrorOverflowWord s tid len w4)
    if d = KernelError.preempted.toDiscriminant then ((4, 0, 0, 0, 0, 0, 0), s')
    else
      ((0, 0, (Architecture.errorLabelBase + da).toUInt64 <<< 12 ||| msgLen.toUInt64, w0, w1, w2, w3),
        s')
  else
    let s' := recordSyscallRefusalW ctx executingCore opCode tid d w0 w1 w2 w3 w4 x0 s
    if d = KernelError.preempted.toDiscriminant then ((4, 0, 0, 0, 0, 0, 0), s')
    else ((3, 0, 0, 0, 0, 0, 0), s')

theorem errorRefusalWordsW_eq (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (syscallId opCode : UInt32)
    (tid : SeLe4n.ThreadId) (x0 : UInt64) (ke : KernelError) (s : SystemState) :
    errorRefusalWordsW ctx executingCore syscallId opCode tid x0 ke.toDiscriminant (ke.payloadWord 0)
        (ke.payloadWord 1) (ke.payloadWord 2) (ke.payloadWord 3) (ke.payloadWord 4) s =
      errorRefusalWords ctx executingCore syscallId opCode tid x0 ke s := by
  unfold errorRefusalWordsW errorRefusalWords
  rw [KernelError.abiDiscriminant_toDiscriminant]
  have hI : (ke.isInternal = true) = (KernelError.kernelErrorAbiBound ≤ ke.toDiscriminant) := by
    simp [KernelError.isInternal]
  simp only [hI]
  by_cases hC : syscallId = Syscall.call.number.toUInt32 ∨
    KernelError.kernelErrorAbiBound ≤ ke.toDiscriminant
  case neg =>
    simp only [hC, ↓reduceIte, recordSyscallRefusalW_eq, Architecture.SyscallOutcome.ofRefusal]
    by_cases hd : ke.toDiscriminant = KernelError.preempted.toDiscriminant <;>
      simp only [hd, ↓reduceIte] <;> rfl
  simp only [hC, ↓reduceIte]
  rw [recordSyscallRefusalW_eq]
  unfold errorOutcomeWords Architecture.errorInfoWord
    Architecture.errorLabelWord Architecture.errorLabel
  have hP : ∀ i, ke.payloadWord i = ke.abi.payloadWord i :=
    fun i => (KernelError.payloadWord_abi ke i).symm
  rw [hP 1, KernelError.payloadLengthOfWords_eq]
  rw [← hP 1]
  have hO : Architecture.recordErrorOverflowWord s tid ke.abi.payloadLength (ke.payloadWord 4) =
      Architecture.recordErrorOverflow s tid ke.abi := by
    rw [hP 4]; exact Architecture.recordErrorOverflowWord_eq s tid ke.abi
  rw [hO]
  have hLen : (if ke.abi.payloadLength ≤ 4 then ke.abi.payloadLength
      else if Architecture.errorOverflowWritten s tid ke.abi.payloadLength then ke.abi.payloadLength
        else 4) = ke.abi.messageLength (Architecture.errorOverflowPAddr? s tid ke.abi).isSome := by
    rw [← Architecture.errorOverflowWritten_eq]
    unfold KernelError.messageLength
    by_cases h : ke.abi.payloadLength ≤ 4 <;> simp [h]
  rw [hLen, hP 0, hP 1, hP 2, hP 3]
  by_cases hd : ke.toDiscriminant = KernelError.preempted.toDiscriminant <;>
    simp only [hd, ↓reduceIte] <;> rfl

/-- **The ABI entry's join point, on words** (D2b): a routed arm's report
handed on with each refusal as its discriminant and payload words
(`Kernel.entryReportOutcomeW`), so no refusal builds an error on its way to the
caller's frame.  The continued entry's continuations, as the words entry hands
them (`abiEntryRoutedWith_eq`). -/
@[inline] def abiEntryFinishW (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (syscallId opCode : UInt32)
    (tid : SeLe4n.ThreadId) (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (sid : SyscallId) (capWord : UInt64) (s : SystemState) :
    (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) × SystemState :=
  SeLe4n.Kernel.entryReportOutcomeW
    (fun st' => (returnOutcomeWords syscallId opCode st' tid, st'))
    (fun st' => (returnOutcomeWords syscallId opCode st' tid, st'))
    (fun d w0 w1 w2 w3 w4 s =>
      match syscallCapFaultOfW SeLe4n.arm64DefaultLayout s tid d w0 w1 w2 w3 w4 with
      | some fault =>
          if syscallDropsFault syscallId fault then
            (Architecture.SyscallOutcome.resumes.words,
              recordDroppedFault ctx executingCore opCode tid x0 fault s) else
          (Architecture.SyscallOutcome.faulted.words,
          deliverSyscallCapFault ctx executingCore s tid fault
            (syscallWindow syscallId x0 x1 x2 x3 x4 x5 x6 spEl0 x30) elr spsr)
      | none => errorRefusalWordsW ctx executingCore syscallId opCode tid x0 d w0 w1 w2 w3 w4 s)
    (fun d w0 w1 w2 w3 w4 s => errorRefusalWordsW ctx executingCore syscallId opCode tid x0 d w0 w1 w2 w3 w4 s)
    (fun d w0 w1 w2 w3 w4 s =>
      match capFaultReceivePhase? sid with
      | some inRecv =>
          if syscallDropsCapFault syscallId inRecv then
            (Architecture.SyscallOutcome.resumes.words,
              recordDroppedLookupW ctx executingCore opCode tid x0 d w1 w2 w3 w4 s) else
          (Architecture.SyscallOutcome.faulted.words,
          deliverSyscallLookupFault ctx executingCore s tid capWord inRecv d w1 w2 w3 w4
            syscallId x0 x1 x2 x3 x4 x5 x6 spEl0 x30 elr spsr)
      | none => errorRefusalWordsW ctx executingCore syscallId opCode tid x0 d w0 w1 w2 w3 w4 s)
    -- a receive's reply capability's failed lookup (seL4-MCS `lookupReply`):
    -- the fault raised at the reply capability's address, from its words
    (fun replyWord w1 w2 w3 w4 s =>
      match capFaultReceivePhase? sid with
      | some inRecv =>
          if syscallDropsCapFault syscallId inRecv then
            (Architecture.SyscallOutcome.resumes.words,
              recordSyscallRefusalW ctx executingCore opCode tid
                (KernelError.failedLookup false .invalidRoot).toDiscriminant 0 w1 w2 w3 w4 x0 s) else
          (Architecture.SyscallOutcome.faulted.words,
          deliverSyscallLookupFault ctx executingCore s tid replyWord inRecv
            (KernelError.failedLookup false .invalidRoot).toDiscriminant w1 w2 w3 w4
            syscallId x0 x1 x2 x3 x4 x5 x6 spEl0 x30 elr spsr)
      | none => errorRefusalWordsW ctx executingCore syscallId opCode tid x0
          (KernelError.failedLookup false .invalidRoot).toDiscriminant 0 w1 w2 w3 w4 s)
    s

/-- The routed entry joined at `abiEntryFinishW` is the continued entry into the
words entry's continuations. -/
theorem abiEntryRoutedWith_eq (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (syscallId opCode : UInt32)
    (tid : SeLe4n.ThreadId) (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st : SystemState) :
    SeLe4n.Kernel.syscallEntryRoutedWith ctx executingCore st
        (abiEntryFinishW ctx executingCore syscallId opCode tid x0 x1 x2 x3 x4 x5 x6 elr spsr
          spEl0 x30) =
      syscallEntryCheckedK ctx executingCore st
        (syscallRefusalOutcome tid
          (fun s fault =>
            if syscallDropsFault syscallId fault then
              (Architecture.SyscallOutcome.resumes.words,
                recordDroppedFault ctx executingCore opCode tid x0 fault s) else
            (Architecture.SyscallOutcome.faulted.words,
            deliverSyscallCapFault ctx executingCore s tid fault
              (syscallWindow syscallId x0 x1 x2 x3 x4 x5 x6 spEl0 x30) elr spsr))
          (fun ke s => errorRefusalWords ctx executingCore syscallId opCode tid x0 ke s)
          (fun st' => (returnOutcomeWords syscallId opCode st' tid, st')))
        (syscallArmOutcome
          (fun ke s => errorRefusalWords ctx executingCore syscallId opCode tid x0 ke s)
          (fun st' => (returnOutcomeWords syscallId opCode st' tid, st')))
        (syscallLookupOutcome
          (fun s w b e =>
            if syscallDropsCapFault syscallId b then
              (Architecture.SyscallOutcome.resumes.words,
                recordDroppedFault ctx executingCore opCode tid x0 (.capFault w b e.capFaultLookup) s)
            else
            (Architecture.SyscallOutcome.faulted.words,
            deliverSyscallCapFault ctx executingCore s tid (.capFault w b e.capFaultLookup)
              (syscallWindow syscallId x0 x1 x2 x3 x4 x5 x6 spEl0 x30) elr spsr))
          (fun ke s => errorRefusalWords ctx executingCore syscallId opCode tid x0 ke s)) := by
  apply SeLe4n.Kernel.syscallEntryRoutedWith_eq
  · intro sid w r
    unfold abiEntryFinishW
    rw [SeLe4n.Kernel.entryReportOutcomeW_general]
    rcases r with ⟨e, s⟩ | ⟨⟨⟩, s⟩
    · simp only [SeLe4n.Kernel.liftReport, syscallRefusalOutcome, syscallCapFaultOfW_eq,
        errorRefusalWordsW_eq]
    · rfl
  · intro sid w r
    unfold abiEntryFinishW
    rw [SeLe4n.Kernel.entryReportOutcomeW_resolved]
    rcases r with ⟨e, s⟩ | ⟨⟨⟩, s⟩
    · simp only [SeLe4n.Kernel.liftReport, syscallArmOutcome, errorRefusalWordsW_eq]
    · rfl
  · intro sid w e s
    unfold abiEntryFinishW
    rw [SeLe4n.Kernel.entryReportOutcomeW_lookup]
    unfold syscallLookupOutcome
    cases capFaultReceivePhase? sid with
    | some inRecv =>
      simp only [deliverSyscallLookupFault_eq, recordDroppedLookupW_eq, recordDroppedFault_capFault]; rfl
    | none => simp only [errorRefusalWordsW_eq]
  · intro sid w rw lf s
    unfold abiEntryFinishW
    rw [SeLe4n.Kernel.entryReportLookupAt, SeLe4n.Kernel.entryReportOutcomeW_lookupAt]
    unfold syscallLookupOutcome
    cases capFaultReceivePhase? sid with
    | some inRecv =>
      dsimp only
      split
      · rfl
      · exact congrArg (Prod.mk _) (deliverSyscallLookupFault_eq ctx executingCore s tid rw inRecv
          (.failedLookup false lf) syscallId x0 x1 x2 x3 x4 x5 x6 spEl0 x30 elr spsr)
    | none =>
      exact errorRefusalWordsW_eq ctx executingCore syscallId opCode tid x0 (.failedLookup false lf) s

/-- The words the entry answers when the executing core has no caller it may
serve (no current thread, or the reserved idle thread): the `.illegalState`
error frame as a `.returns` outcome.  A closed constant, so the entry's two
no-caller branches read one statically initialised tuple and build neither the
error frame nor the outcome (seL4 never reaches this: its idle thread runs at
EL1 and cannot trap a system call). -/
def noCallerReturnWords : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  (Architecture.SyscallOutcome.returns (Architecture.errorFrame .illegalState false)).words

/-- WS-ZA ZA4: `syscallDispatchFromAbi` with its outcome as the boundary's words
(`syscallDispatchFromAbiWords_eq`).  Inlined into the step, each branch hands
its words on as scalars, so no outcome is built. -/
@[inline] def syscallDispatchFromAbiWords
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 : UInt64)
    (elr spsr spEl0 x30 : UInt64) (st : SystemState) :
    (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) × SystemState :=
    match (st.scheduler.currentOnCore executingCore) with
    | none => (noCallerReturnWords, st)
    | some tid =>
      if SeLe4n.Kernel.isIdleThreadId tid then (noCallerReturnWords, st)
      else
      let stRegs := writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6
      -- the selected operation, read before the entry takes the state, so the
      -- continuation holds a code and never the spilled state (KSC-1)
      let opCode := seamOperationCode stRegs tid
      SeLe4n.Kernel.syscallEntryRoutedWith ctx executingCore stRegs
        (fun sid capWord s => abiEntryFinishW ctx executingCore syscallId opCode tid
          x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 sid capWord s)

theorem syscallDispatchFromAbiWords_eq
    (ctx : LabelingContext) (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32) (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st st' : SystemState) (o : Architecture.SyscallOutcome)
    (h : syscallDispatchFromAbi ctx executingCore syscallId x0 x1 x2 x3 x4 x5 x6
      elr spsr spEl0 x30 st = .ok (o, st')) :
    syscallDispatchFromAbiWords ctx executingCore syscallId x0 x1 x2 x3 x4 x5 x6
      elr spsr spEl0 x30 st = (o.words, st') := by
  unfold syscallDispatchFromAbi at h
  unfold syscallDispatchFromAbiWords
  (try dsimp only at h ⊢)
  split at h
  · next hC => (try rw [hC]); cases h; rfl
  · next tid hC =>
    (try rw [hC]); (try dsimp only)
    by_cases hI : SeLe4n.Kernel.isIdleThreadId tid = true
    · simp only [hI, ↓reduceIte] at h ⊢; cases h; rfl
    · simp only [hI, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hCR : (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6).scheduler.currentOnCore
          executingCore = some tid := by rw [writeFfiRegistersToTcb_scheduler]; exact hC
      rw [abiEntryRoutedWith_eq, syscallEntryCheckedK_outcome_eq ctx executingCore _ tid hCR]
      rotate_left
      · intros; rfl
      have hA := syscallEntryCheckedR_agrees ctx executingCore
        (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
      unfold syscallRefusalOutcomeAt
      unfold syscallEntryInternalCode at h
      cases hR : syscallEntryCheckedR ctx executingCore
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) with
      | ok v =>
        obtain ⟨⟨⟩, st''⟩ := v
        rw [hR] at h
        rw [hA.ok_of_ok hR] at h
        simp only [syscallOkOutcome] at h
        cases h
        rw [returnOutcomeWords_eq]
      | error p =>
        obtain ⟨ke, s⟩ := p
        rw [hR] at h
        rcases hA with hL | ⟨c, s', hc, hR', hK⟩
        · rw [hR] at hL
          cases hE : syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32
              (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) with
          | ok v => rw [hE] at hL; cases hL
          | error ke' =>
            rw [hE] at hL
            cases hL
            simp only [hE] at h ⊢
            cases hF : syscallCapFaultAt ctx SeLe4n.arm64DefaultLayout
                (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
                (cancelReceiveBusyReply ctx executingCore
                  (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid ke with
            | some fault =>
              simp only [hF] at h ⊢
              cases hN : syscallDropsFault syscallId fault
              · simp only [hN, Bool.false_eq_true, ↓reduceIte] at h ⊢; cases h; rfl
              · simp only [hN, ↓reduceIte] at h ⊢; cases h; rfl
            | none =>
              simp only [hF] at h ⊢
              unfold errorRefusalWords
              by_cases hC : syscallId = Syscall.call.number.toUInt32 ∨ ke.isInternal = true
              · rw [if_pos hC] at h ⊢; cases h
                simp only [Architecture.SyscallOutcome.ofRefusal]
                split <;> rfl
              · rw [if_neg hC] at h ⊢; cases h; rfl
        · rw [hR] at hR'
          cases hR'
          rw [hK] at h
          simp only [hc, ↓reduceIte, syscallOkOutcome] at h
          dsimp only
          rw [syscallCapFaultAt_internal _ _ _ _ _ hc]
          dsimp only
          have hAbi : ke.abi.payloadLength ≤ 4 := by
            rw [KernelError.payloadLength_abi]
            rcases (KernelError.isInternal_iff ke).1 hc with rfl | rfl <;> decide
          unfold errorRefusalWords
          rw [recordSyscallRefusal_internal _ _ _ _ _ _ hc,
            recordSyscallRefusal_internal _ _ _ _ _ _ hc,
            Architecture.recordErrorOverflow_of_le_four _ _ _ hAbi]
          rw [if_pos (Or.inr hc)]; cases h
          simp only [Architecture.SyscallOutcome.ofRefusal]
          split <;> rfl

/-- WS-RC R2.B.5 (restated at the WS-RA type): The pure typed-ABI entry
    point never returns `Except.error` — every kernel rejection is a
    success-shaped `(SyscallOutcome, state)` pair whose outcome carries
    the error on the `x1` label (`Architecture.errorFrame`).  This is the
    structural witness that the export wrapper's `Except.error` arm is
    vacuous.

The proof unfolds `syscallDispatchFromAbi` and case-splits on the
scheduler's `current` slot and on the `syscallEntryChecked` result;
every branch produces an `.ok` value. -/
theorem syscallDispatchFromAbi_total
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st : SystemState) :
    ∃ (outcome : Architecture.SyscallOutcome) (st' : SystemState),
      syscallDispatchFromAbi ctx executingCore syscallId x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st
        = Except.ok (outcome, st') := by
  unfold syscallDispatchFromAbi
  -- The function case-splits on `(st.scheduler.currentOnCore executingCore)`,
  -- then on the `syscallEntryChecked` result.  Every branch produces `.ok`.
  cases (st.scheduler.currentOnCore executingCore) with
  | none =>
      exact ⟨.returns (Architecture.errorFrame .illegalState false), st, by simp⟩
  | some tid =>
      by_cases hI : SeLe4n.Kernel.isIdleThreadId tid = true
      · exact ⟨.returns (Architecture.errorFrame .illegalState false), st, by simp [hI]⟩
      simp only [hI]
      cases hSyscall : syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32
              (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) with
      | error ke =>
          cases hCap : syscallCapFaultAt ctx SeLe4n.arm64DefaultLayout
              (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
              (cancelReceiveBusyReply ctx executingCore
                (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid ke with
          | some fault =>
              simp only [hCap, ↓reduceIte, Bool.false_eq_true]
              by_cases hN : syscallDropsFault syscallId fault = true
              · rw [if_pos hN]; exact ⟨_, _, rfl⟩
              · rw [if_neg hN]; exact ⟨_, _, rfl⟩
          | none =>
              simp only [hCap, ↓reduceIte, Bool.false_eq_true]
              by_cases hC : syscallId = Syscall.call.number.toUInt32 ∨ ke.isInternal = true
              · rw [if_pos hC]; exact ⟨_, _, rfl⟩
              · rw [if_neg hC]; exact ⟨_, _, rfl⟩
      | ok r =>
          obtain ⟨_, st'⟩ := r
          exact ⟨_, st', rfl⟩

/-- WS-ZA ZA1.3: the compiled `syscallDispatchFromAbi`: the words form
(`syscallDispatchFromAbiWords`), its words read back as the outcome they name
(`Architecture.SyscallOutcome.ofWords`), so the two forms of the dispatch share
one body.  The entry runs as `syscallEntryCheckedR`, whose refusal carries the
state it was refused in, so the refusal arms read that state instead of
keeping `stRegs` alive across the dispatch; a syscall that checks before it
writes then owns the state it writes (WS-ZA D1).
Equal to the specification through `syscallDispatchFromAbiWords_eq`. -/
@[inline] def syscallDispatchFromAbiImpl
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 : UInt64)
    (elr spsr spEl0 x30 : UInt64) : Kernel Architecture.SyscallOutcome :=
  fun st =>
    match syscallDispatchFromAbiWords ctx executingCore syscallId x0 x1 x2 x3 x4 x5
        x6 elr spsr spEl0 x30 st with
    | (w, st') => .ok (Architecture.SyscallOutcome.ofWords w, st')

@[csimp] theorem syscallDispatchFromAbi_eq_impl :
    @syscallDispatchFromAbi = @syscallDispatchFromAbiImpl := by
  funext ctx executingCore syscallId x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st
  obtain ⟨o, st', h⟩ := syscallDispatchFromAbi_total ctx executingCore syscallId
    x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st
  rw [h]
  unfold syscallDispatchFromAbiImpl
  rw [syscallDispatchFromAbiWords_eq ctx executingCore syscallId x0 x1 x2 x3 x4 x5
    x6 elr spsr spEl0 x30 st st' o h]
  simp only [Architecture.SyscallOutcome.ofWords_words]

-- ============================================================================
-- AN9-D (DEF-C-M04): the boot-pinned suspend reference path
-- ============================================================================

/-- AN9-D inner — the boot-pinned suspend, run against the kernel-state
    reference.  **No C symbol and no production caller**: the live suspend is
    the syscall `.tcbSuspend` arm (`syscallDispatchCrossCoreEntry`), which runs
    inside the kernel-entry bracket and ends with the residency settle every
    committing entry ends with.

    The body reads the live `SystemState` from `kernelStateRef`, runs the
    per-core suspend (`suspendThreadOnCore`) on the boot core with a
    type-checked `ValidThreadId`, writes the post-state back and returns the
    encoded result, dropping the cross-core SGI the transition reports; the
    single-core `suspendThread` writes the run queue only through the
    proof-only ghost (WS-ZA ZA4.5), so it has no compiled code.

    Failure modes:
    - `tid` corresponds to `ThreadId.sentinel` (the reserved value):
      reject with `.invalidArgument` (`KernelError.toUInt32 = 39`)
      without invoking the transition — the type system would otherwise
      refuse a `ValidThreadId` argument.
    - the transition returns `.error e`: forward `e`'s discriminant and
      leave `kernelStateRef` unchanged.
    - the transition returns `.ok`: install the post-state and return `0`.

    **WS-RR RR5.17 retired its `@[export]`**: the body commits through
    `initialiseKernelState`, a bare `kernelStateRef.set` with no kernel-entry
    bracket, so a C symbol would have been an unserialised kernel-state write
    for any future caller.  WS-ZA ZA6.10 retired the raw cross-core suspend
    seam (`suspend_thread_cross_core`, the Rust `sele4n_suspend_thread`) for a
    related reason: it committed a core's scheduling decision without the
    residency settle, so it could leave a thread current on one core while
    another core still held its unsaved registers.  What remains is this
    reference path, exercised by `tests/SyscallDispatchSuite.lean`
    (SD-020..SD-023).  New code must not call it. -/
def suspendThreadInner (tid : UInt64) : BaseIO UInt32 := do
  let st ← getKernelState
  let threadId := SeLe4n.ThreadId.ofNat tid.toNat
  match threadId.toValid? with
  | none =>
      -- Sentinel rejected at the FFI boundary; matches the
      -- `ValidThreadId` discipline at the verified handler's
      -- signature.
      pure (KernelError.toUInt32 (.invalidArgument 0))
  | some vtid =>
      match suspendThreadOnCore st vtid Concurrency.bootCoreId with
      | Except.ok (st', _) =>
          initialiseKernelState st'
          pure 0
      | Except.error e =>
          pure (KernelError.toUInt32 e)

-- ============================================================================
-- AN9-F (DEF-R-HAL-L14): SVC dispatch entry — Rust → Lean direction
-- ============================================================================

-- ============================================================================
-- WS-SM SM7.D.1 — Instruction-cache maintenance broadcast
-- ============================================================================

/-- **WS-SM SM7.D.1**: broadcast I-cache invalidate-all witness —
    `IC IALLUIS` + `DSB ISH` + `ISB`, dropping every instruction-cache line on
    **every** PE of the Inner Shareable domain.

    The broadcast counterpart of `ffiIcIallu`.  The Lean model's
    `icInvalidateBroadcast … .iallu` is what this emits.

    Rust: `cache::ic_invalidate_all_inner_shareable` in
    `sele4n-hal/src/cache.rs`. -/
@[extern "cache_ic_ialluis"]
opaque ffiIcIalluIs : BaseIO Unit

/-- **WS-SM SM7.D.1**: typed instruction-cache maintenance dispatcher.

    Takes the `(opTag, addr, size)` encoding of an
    `Architecture.ICacheInvalidation` and emits the corresponding broadcast
    maintenance instruction plus its completing barriers:

      opTag : 0 = Iallu (`IC IALLUIS`), 1 = IvauPage (per-page `IC IVAU` loop),
              2 = UnifyPage (`DC CVAU` loop → `DSB` → `IC IVAU` loop → `DSB` → `ISB`),
              3 = CleanRangeIallu (`DC CVAU` loop over `[addr, addr+size)` →
                  `DSB` → `IC IALLUIS` → `DSB` → `ISB`)
      addr  : page base virtual address operand, or the range base for tag 3
              (RES0 for Iallu)
      size  : range length in bytes (tag 3 only; RES0 otherwise)

    The encoding is pinned to the Lean side by
    `ICacheInvalidation.toOpTag` / `.toPaddr` / `.toSize` and to the Rust side by
    `cache::decode_icache_invalidation`; the dispatcher **panics** on an
    out-of-range tag (fail closed — a silently skipped invalidation is a
    correctness violation the caller cannot detect), which
    `ICacheInvalidation.toOpTag_in_range` proves unreachable from any
    well-formed Lean caller.

    Tag 2 (`unifyPage`) is the `.vspaceUnifyInstruction` syscall's operand — the
    full ARMv8-A data-to-instruction sequence, whose *inter-loop* `DSB ISH`
    matters: the invalidations must not be observed before the cleans complete,
    or a PE could re-fill an instruction line from the pre-clean PoU content.

    Tag 3 (`cleanRangeIallu`) is the scrub operand (a zeroed page's
    `PhysicalWrite.icacheMaintenance`, and the boot image's clean), and carries
    the same inter-loop ordering for the same reason — with a caller-supplied
    extent and a domain-wide invalidate, because a scrub cannot name the
    mappings that alias the memory it rewrote.

    Rust: `ffi::cache_ic_maintenance` in `sele4n-hal/src/ffi.rs`. -/
@[extern "cache_ic_maintenance"]
opaque ffiIcMaintenance : UInt32 → UInt64 → UInt64 → BaseIO Unit

/-- **WS-SM SM7.D.1**: typed wrapper over `ffiIcMaintenance` — emit the
    inner-shareable broadcast maintenance for a typed operand.

    The bridge between the SM7.D model (`icInvalidateBroadcast`, which evolves
    every core's `perCoreICache` view) and the hardware: the model says which
    lines disappear on which cores, this call makes it so.

    For `.ivauPage p` the operand passed to the HAL is the page's **base
    address**: the `IC IVAU` instruction takes a *virtual* address and the PE
    translates it, and the boot tables identity-map RAM, so a RAM frame's kernel
    VA equals its PA and `ICacheInvalidation.toPaddr` is the correct operand.

    **WS-RR RR7.1 / RR7.2 — the identity map, and what enforces it.**  That
    argument is a claim about the boot page tables, and until RR7.1 the tables
    did not support it: they mapped `0xC000_0000`–`0xFFFF_FFFF` as one Device
    block, so 960 MiB of the RAM `link.ld` declares was Device-typed, and
    nothing above 4 GiB was mapped at all.  RR7.1 builds the tables from
    `mmu::boot_mapping_for`, which mirrors `rpi5MemoryMapForConfig` below and
    is sized to the board's own `/memory` node, so every RAM frame a BCM2712
    board reports is identity-mapped Normal.  RR7.2 makes the claim *enforced*
    rather than merely true: `cache::apply_icache_invalidation` refuses an
    operand outside that window — at the extent it maintains, so a range that
    starts in RAM and runs off the end of it is refused too — and halts the PE
    rather than issuing an instruction whose address is not the address the
    kernel means.  A well-formed caller cannot reach the refusal; a caller that
    could would otherwise have left a stale instruction line behind a re-typed
    frame with nothing to detect it.

    Note the granularity expansion — `IC IVAU` invalidates one 64-byte cache
    line, so the HAL issues `icacheLinesPerPage` of them for one page operand
    (`cache::ic_invalidate_page_inner_shareable`), exactly as seL4's
    `invalidateCacheRange_I` does.

    `.unifyPage p` uses the same operand under the same identity-map argument,
    and routes to `cache::unify_instruction_page_inner_shareable`: a `DC CVAU`
    loop over the page, `DSB ISH`, the `IC IVAU` loop, `DSB ISH`, `ISB`.  It is
    a *distinct* op tag rather than a stronger `.ivauPage` because the clean to
    the Point of Unification has no counterpart in the invalidation dimension —
    which is also why the emission ledger keeps it under a coverage preorder
    instead of a join (`ICacheInvalidation.iallu_not_covers_unifyPage`).

    `.cleanRangeIallu b s` passes `b` as the address and `s` as the length, and
    routes to `cache::clean_range_pou_then_invalidate_all_inner_shareable`.  It
    is the re-type's operand: `IC IALLUIS` alone would drop the stale
    instruction lines but leave the scrub's zeroing stores in the data cache, so
    the very next fetch would re-fill from the pre-scrub Point-of-Unification
    content — the previous owner's code.  The `DC CVAU` loop is what closes
    that, and bundling it into one operand is what keeps the ordering out of the
    ledger's accumulation order
    (`ICacheInvalidation.iallu_not_covers_cleanRangeIallu`). -/
def icMaintenanceBroadcast
    (op : SeLe4n.Kernel.Architecture.ICacheInvalidation) : BaseIO Unit :=
  ffiIcMaintenance op.toOpTag op.toPaddr op.toSize


/-- **WS-ZA ZA5.2: the executing core's entry-word buffer** — a persistent
    `ByteArray` outside the heap that this core's syscall entry reads the
    caller's (and a blocked sender's) overflow message registers into, as
    sixteen-byte address/word pairs (`IpcBufferRead.pairAddr`, `pairWord`).
    Nothing is allocated; the step reads the buffer and the committed state
    drops it (`IpcBufferRead.clearUserWords`), so it is never read after the
    entry that filled it.

    Rust: `ffi_entry_word_buffer` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_entry_word_buffer"]
opaque ffiEntryWordBuffer : BaseIO ByteArray

/-- **The kernel heap's free bytes**: its free pages times the page size, read
    under the heap's lock (`lean_heap::kernel_heap_free_bytes`), as a word, so
    nothing is allocated.  The syscall entry reads it before its atomic step
    and hands it to the state (`SystemState.withKernelHeapFreeBytes`), where a
    retype reads it to refuse a carve the heap could not hold.  `0` when the
    heap cannot be taken into service, which refuses every retype: a capacity
    nothing can read is no capacity.

    Rust: `ffi_kernel_heap_free_bytes` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_kernel_heap_free_bytes"]
opaque ffiKernelHeapFreeBytes : BaseIO UInt64

/-- **WS-BP BP7.8 (batched at the `v0.36.47` audit, into the entry-word buffer
    at WS-ZA ZA5.2): the `count` user words at `base`**, read into the
    executing core's entry-word buffer as pairs `index, index + 1, …` — a run
    of a thread's own RAM frame, read so the kernel decodes the message
    registers the thread wrote into its IPC buffer rather than its model of
    that memory.  One call per contiguous run (`IpcBufferRead.overflowRuns`):
    the HAL translates the base once and bounds the run against its page
    (`base % 4096 + 8 · count ≤ 4096`,
    `user_translation::user_word_run_admissible`) and the buffer.  It admits
    only an eight-byte aligned base of RAM past the kernel's reserved extent
    and a run that stays in the page and the buffer, and halts the system on
    anything else: the kernel never asks for such a run
    (`IpcBufferRead.overflowRuns_within_page`), so a refusal is a kernel
    defect.  Nothing is allocated.

    Rust: `ffi_capture_user_words` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_capture_user_words"]
opaque ffiCaptureUserWords : UInt64 → UInt64 → UInt64 → BaseIO Unit

/-- **WS-BP BP7.2**: typed wrapper over `ffiApplyPhysicalWrite`. -/
def physicalWriteApply (w : SeLe4n.Kernel.Architecture.PhysicalWrite) : BaseIO Unit :=
  ffiApplyPhysicalWrite w.tag w.addr w.value

/-- **WS-BP BP7.2** (the physical-write seam): perform the physical-memory writes
the just-committed transition recorded, in record order.

A transition that changes an address space — a mapping, an installed or removed
table, a page carved for an address space, a table page returned to its untyped
— is a pure state function, so what makes the translation tables in memory agree
with the model is recorded in `SystemState.pendingPhysicalWrites`
(`Architecture.recordPhysicalWrites`) and performed here, exactly as the
instruction-cache ledger is.  The ledger is read and cleared in the atomic step,
so a write is performed once and never stranded into the next syscall.

**Order is the content.**  The writes run in the order recorded, because a
detach records the parent-entry clear before the zeroing of the pages beneath
it and the ASID invalidation after both; and the whole list runs before the
cross-core SGIs and the shootdown round, so no core refills a TLB entry from a
descriptor the model has already cleared.  Inert when nothing was recorded
(`completePhysicalWrites_nil`), which is every syscall that changed no address
space.

**WS-BP BP7.8**: every entry whose commit can record a write drains the
ledger through this one function — the syscall seam and, since a fault
message carries thirteen words, both fault seams. -/
def performPhysicalWrites (owed : List Architecture.PhysicalWrite) : BaseIO Unit :=
  owed.forM physicalWriteApply

/-- **WS-BP BP7.2**: a commit that recorded no physical write performs none. -/
theorem performPhysicalWrites_nil : performPhysicalWrites [] = pure () := rfl

/-- **WS-BP BP7.2**: the seam performs **every** recorded write, in record
order — pinned so a refactor that keeps only the last one (the descriptor store
of a detach, say, and not the zeroing of the pages beneath it) fails here. -/
theorem performPhysicalWrites_cons (w : Architecture.PhysicalWrite)
    (rest : List Architecture.PhysicalWrite) :
    performPhysicalWrites (w :: rest) =
      (do physicalWriteApply w; performPhysicalWrites rest) := rfl

theorem applyLedgerFrom_eq (b : ByteArray) :
    ∀ (i k : Nat), applyLedgerFrom b i k =
      (Architecture.decodeLedgerFrom b i k).forM fun e => ffiApplyPhysicalWrite e.1 e.2.1 e.2.2
  | _, 0 => rfl
  | i, k + 1 => by
    rw [applyLedgerFrom, applyLedgerFrom_eq b (i + 1) k]
    rfl

theorem completePhysicalWrites_eq (owed : Architecture.PhysicalWriteLedger) :
    completePhysicalWrites owed = performPhysicalWrites owed.toList := by
  unfold completePhysicalWrites performPhysicalWrites
  rw [applyLedgerFrom_eq, ← Architecture.decodeLedger_eq_from, owed.encodes]
  show _ = owed.ghost.out.forM physicalWriteApply
  induction owed.ghost.out with
  | nil => rfl
  | cons w ws ih =>
    show (do ffiApplyPhysicalWrite w.words.1 w.words.2.1 w.words.2.2
             (ws.map Architecture.PhysicalWrite.words).forM _) =
      (do physicalWriteApply w; ws.forM physicalWriteApply)
    rw [ih]; rfl

/-- **WS-SM SM7.D.1** (the live instruction-cache maintenance seam): emit the
instruction-cache maintenance the just-committed transition recorded.

**How the work is recovered.**  Kernel transitions are pure state functions, so
every hardware effect is emitted here, after the commit.  The TLB round is
recoverable from the `(pre, post)` diff because it *posts descriptors* into
`tlbShootdown`; the instruction-cache maintenance has no such queue, so the
model records the operand it applied in `SystemState.pendingIcacheMaintenance`
(`Architecture.recordIcacheMaintenance`) and this seam emits exactly that.  The
ledger is cleared in the same atomic step that reads it, so no operand can be
emitted twice and none can be stranded into the next syscall.

**Why not key on the shootdown diff.**  That was the SM7.D landing's
approximation, and it was doubly imprecise: it fired the *strongest* operand
(`IC IALLUIS`) for every unmap — including the common non-executable one, which
owes nothing at all — and it missed a retype that posted no round.  Recovering
the precise operand from the round's encoded `.vae1` instead would need an
`ASID`/`VAddr` round-trip whose failure mode is **under**-invalidation, the one
direction that is unsafe.  The ledger avoids both: the runtime emits the
model's operand, no reconstruction and no over-approximation.

**Why a list.**  The ledger holds the operands *in record order* rather than a
single joined operand, because the operands do not form a join-semilattice:
`iallu` (`IC IALLUIS`) invalidates instruction caches but issues no `DC CVAU`,
so it does not discharge a `unifyPage`'s clean to the Point of Unification, and
collapsing into it would silently drop that clean.  The seam therefore emits
every entry.  On the live path the list holds at most one operand (one
maintenance-bearing transition per syscall, drained here), so this is a `forM`
over a singleton or the empty list.

**Every state-committing entry drains this ledger** (`v0.36.39`, moved here
from `SyscallDispatchEntry` so the timer, reschedule, secondary and fault entries
can reach it): only syscall arms record into it today, and an entry that
committed a recording step and did not drain it would leave the operand owed
until an unrelated syscall emitted it.

**Ordering.**  Called *after* `completeShootdownRounds`, so the translations a
transition retired are gone from every core's TLB before the instruction lines
fetched through them are dropped.  Inert when the transition owed nothing
(`completeIcacheMaintenance_nil`), which is every syscall that touched no
executable mapping and re-purposed no memory. -/
def completeIcacheMaintenance
    (owed : List SeLe4n.Kernel.Architecture.ICacheInvalidation) : BaseIO Unit :=
  owed.forM icMaintenanceBroadcast

/-- **WS-SM SM7.D.1** (structural marker): a commit that owed no
instruction-cache maintenance emits none — no maintenance instruction, no
barriers.  The definition-level inertness of the SM7.D runtime bracket,
mirroring `completeShootdownRounds_nil`. -/
theorem completeIcacheMaintenance_nil :
    completeIcacheMaintenance [] = pure () := rfl

/-- **WS-SM SM7.D.1**: when maintenance *was* owed the seam emits exactly the
recorded operand — pinned so a refactor that widened it back to the domain-wide
invalidate, or dropped the emission, breaks here. -/
theorem completeIcacheMaintenance_singleton (op : SeLe4n.Kernel.Architecture.ICacheInvalidation) :
    completeIcacheMaintenance [op] =
      icMaintenanceBroadcast op := rfl

/-- **WS-SM SM7.D**: the seam emits **every** recorded operand, in record order.
Pinned so a refactor that collapses the ledger to one operand — the unsound
direction, since `iallu` does not discharge a `unifyPage`'s clean-to-PoU — fails
here rather than silently under-maintaining. -/
theorem completeIcacheMaintenance_cons (op : SeLe4n.Kernel.Architecture.ICacheInvalidation)
    (rest : List SeLe4n.Kernel.Architecture.ICacheInvalidation) :
    completeIcacheMaintenance (op :: rest) =
      (do icMaintenanceBroadcast op; completeIcacheMaintenance rest) := rfl

/-- **WS-BP BP7.2: install a translation on the executing PE.**  `(0, 0)` is the
    kernel's own boot tables under ASID 0; anything else is an address space's
    top-level table page and its ASID, which the HAL writes into `TTBR0_EL1`
    after making the page's entry 0 the kernel window.

    Rust: `ffi::mmu_install_translation` in `sele4n-hal/src/ffi.rs`. -/
@[extern "mmu_install_translation"]
opaque ffiInstallTranslation : UInt64 → UInt64 → BaseIO Unit

/-- **WS-BP BP7.2**: install the translation a thread runs under — its own
    address space, or the kernel's (`Architecture.threadTranslationOperands`).
    The context restore (BP7.6) calls it for the thread it resumes. -/
def installThreadTranslation (st : SystemState) (tid : SeLe4n.ThreadId) : BaseIO Unit :=
  let ops := SeLe4n.Kernel.Architecture.threadTranslationOperands st tid
  ffiInstallTranslation ops.1 ops.2

/-- **WS-BP BP7.4**: stage the context the executing PE resumes (the
`ffiTrapContext` layout) in its per-core staging buffer, all thirty-five
words in one call.  Nothing reaches the trap frame until `ffiRestoreCommit`.

Rust: `ffi_restore_stage_context` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_restore_stage_context"]
opaque ffiRestoreStageContext : (@& SeLe4n.RegisterFile) → BaseIO Unit

/-- **WS-BP BP7.4**: commit the staged context into the executing PE's in-flight
    trap frame — kind `0` a thread at EL0 (its processor state sanitised to
    `EL0t` and the condition flags), kind `1` the kernel's idle wait loop at EL1.
    The trap handler then returns through it instead of through the thread that
    trapped.

    **WS-BP BP7.9**: kind `2` is kind `0` for a thread whose FP/SIMD values the
    core's registers hold (`RestoreTarget.user`'s `fpLive`): the commit lifts the
    FP/SIMD trap for it, where kinds `0` and `1` arm it.

    **PR #904 (`v0.36.41`)**: the translation the core resumes under rides
    with the commit — an address space's table page and ASID, or `(0, 0)` for
    the kernel's own — and the HAL installs it only once the frame is replaced,
    so a commit that declines leaves the core under the kernel's translation.

    Rust: `ffi_restore_commit` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_restore_commit"]
opaque ffiRestoreCommit : UInt32 → UInt64 → UInt64 → BaseIO Unit

/-- **WS-BP BP7.4: install what a core resumes** — a thread's context, staged
    in one call that borrows the thread's own register file (`ffiRestoreStageContext`,
    no copy), then its translation
    and the commit; the idle loop under the kernel's translation; or nothing.
    Inlined, so the entry matches the target it computed (WS-ZA ZA3.1). -/
@[inline] def restoreTrapFrame : SeLe4n.Kernel.Architecture.RestoreTarget → BaseIO Unit
  | .user ctx tableBase asid fpLive => do
    ffiRestoreStageContext ctx
    ffiRestoreCommit (if fpLive then 2 else 0) tableBase asid
  | .idle => ffiRestoreCommit 1 0 0
  | .none => pure ()

/-- **`restoreTrapFrame` from a target's parts** (`RestoreTarget.commitKind`,
`.context`, `.tableBase`, `.asid`): kind `3` installs nothing, kind `1` the
wait loop, and a thread's kind stages its context first.  An entry reads the
parts off the state it committed (`Architecture.restoreCommitKindOnCore` and
its siblings), so no target crosses the commit as a heap cell (WS-ZA ZA3.1);
`restoreTrapFrameParts_eq` is the equality with `restoreTrapFrame`. -/
@[inline] def restoreTrapFrameParts (kind : UInt32) (ctx : SeLe4n.RegisterFile)
    (tableBase asid : UInt64) : BaseIO Unit :=
  if kind = 3 then pure ()
  else if kind = 1 then ffiRestoreCommit 1 0 0
  else do
    ffiRestoreStageContext ctx
    ffiRestoreCommit kind tableBase asid

theorem restoreTrapFrameParts_eq (t : SeLe4n.Kernel.Architecture.RestoreTarget) :
    restoreTrapFrameParts t.commitKind t.context t.tableBase t.asid = restoreTrapFrame t := by
  cases t with
  | user ctx tableBase asid fpLive => cases fpLive <;> rfl
  | idle => rfl
  | none => rfl

/-- `restoreTrapFrame` of the target the committed state names for core `c`,
from its parts read off that state. -/
theorem restoreTrapFrameParts_onCore (st : SystemState) (c : Concurrency.CoreId) :
    restoreTrapFrameParts (SeLe4n.Kernel.Architecture.restoreCommitKindOnCore st c)
        (SeLe4n.Kernel.Architecture.restoreContextOnCore st c)
        (SeLe4n.Kernel.Architecture.restoreTableBaseOnCore st c)
        (SeLe4n.Kernel.Architecture.restoreAsidOnCore st c) =
      restoreTrapFrame (SeLe4n.Kernel.Architecture.restoreTargetOnCore st c) := by
  rw [SeLe4n.Kernel.Architecture.restoreCommitKindOnCore_eq,
    SeLe4n.Kernel.Architecture.restoreContextOnCore_eq,
    SeLe4n.Kernel.Architecture.restoreTableBaseOnCore_eq,
    SeLe4n.Kernel.Architecture.restoreAsidOnCore_eq, restoreTrapFrameParts_eq]

-- ============================================================================
-- WS-BP BP7.9 — the lazy FP/SIMD switch
-- ============================================================================

/-- **WS-BP BP7.9: save the executing PE's live FP/SIMD registers and hand them
    over** — the whole context (`FpContext`, `fpContextWordCount` words) in one
    call, where the seam used to issue one call per word.  The save
    (`fp_context.S`'s `sele4n_fp_save_context`) leaves the FP/SIMD trap
    **armed**: a capture is taken exactly when the values are about to stop
    being the running thread's.

    Rust: `ffi_fp_capture` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_fp_capture"]
opaque ffiFpCapture : BaseIO SeLe4n.FpContext

/-- **WS-ZA ZA6.31**: `ffiFpCapture` into a context handed over — the
switched-out owner's own saved context, taken out of its TCB
(`Kernel.Concurrency.fpTakeOwnerCell`).  Rewritten in place when the reference
is the only one, so a release allocates nothing; the answer holds the live
values either way.

    Rust: `ffi_fp_capture_into` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_fp_capture_into"]
opaque ffiFpCaptureInto : SeLe4n.FpContext → BaseIO SeLe4n.FpContext

/-- **WS-BP BP7.9**: stage the context the executing PE loads, all
    `fpContextWordCount` words in one call.  Nothing reaches the registers until
    `ffiFpLoadCommit`.

    Rust: `ffi_fp_stage_context` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_fp_stage_context"]
opaque ffiFpStageContext : (@& SeLe4n.FpContext) → BaseIO Unit

/-- **WS-BP BP7.9**: load the staged context into the executing PE's FP/SIMD
    registers (`sele4n_fp_load_context`), every register it names overwritten,
    with the trap re-armed: the restore commit lifts it when the core resumes
    the owner (PR #904, `v0.36.41`), so nothing is live before that commit.

    Rust: `ffi_fp_load_commit` in `sele4n-hal/src/ffi.rs`. -/
@[extern "ffi_fp_load_commit"]
opaque ffiFpLoadCommit : BaseIO Unit

/-- **WS-BP BP7.9: the live FP/SIMD values in the executing PE's registers** —
    one extern call. -/
def captureLiveFp : BaseIO SeLe4n.FpContext :=
  ffiFpCapture

/-- **WS-BP BP7.9: load a thread's FP/SIMD context** into the executing PE —
    staged in one call, then the commit; the restore commit lifts the trap. -/
def loadFpContext (ctx : SeLe4n.FpContext) : BaseIO Unit := do
  ffiFpStageContext ctx
  ffiFpLoadCommit

/-- **WS-SM SM7.D.1**: the invalidate-all operand routes to op tag 0. -/
theorem icMaintenanceBroadcast_iallu_encoding :
    (SeLe4n.Kernel.Architecture.ICacheInvalidation.iallu).toOpTag = 0 ∧
    (SeLe4n.Kernel.Architecture.ICacheInvalidation.iallu).toPaddr = 0 :=
  ⟨rfl, rfl⟩

/-- **WS-SM SM7.D.1**: the per-page operand routes to op tag 1 carrying the
    page base address. -/
theorem icMaintenanceBroadcast_ivauPage_encoding (p : SeLe4n.PAddr) :
    (SeLe4n.Kernel.Architecture.ICacheInvalidation.ivauPage p).toOpTag = 1 ∧
    (SeLe4n.Kernel.Architecture.ICacheInvalidation.ivauPage p).toPaddr =
      UInt64.ofNat p.toNat :=
  ⟨rfl, rfl⟩

/-- **WS-SM SM7.D**: the re-type's range operand routes to op tag 3 carrying
    the scrubbed extent's base **and length** — the only operand for which the
    HAL reads the third word. -/
theorem icMaintenanceBroadcast_cleanRangeIallu_encoding
    (b : SeLe4n.PAddr) (s : Nat) :
    (SeLe4n.Kernel.Architecture.ICacheInvalidation.cleanRangeIallu b s).toOpTag = 3 ∧
    (SeLe4n.Kernel.Architecture.ICacheInvalidation.cleanRangeIallu b s).toPaddr =
      UInt64.ofNat b.toNat ∧
    (SeLe4n.Kernel.Architecture.ICacheInvalidation.cleanRangeIallu b s).toSize =
      UInt64.ofNat s :=
  ⟨rfl, rfl, rfl⟩


-- ============================================================================
-- WS-RA: the vestigial `syscall_dispatch_inner` export is REMOVED
-- ============================================================================
--
-- `syscallDispatchInner` was the boot-pinned single-core BaseIO wrapper
-- around `syscallDispatchFromAbi`, exported as `syscall_dispatch_inner`.
-- The Rust `svc_dispatch` extern was flipped to
-- `lean_syscall_dispatch_cross_core` at v0.31.67 (SM6.A), no Rust source
-- declared the symbol since, and it was the last production consumer of the
-- retired bit-63 protocol (`encodeOk` / `encodeError`).  Its planned SM10.1
-- removal moved into the WS-RA flip: a dead export still speaking a retired
-- protocol is a half-migrated artifact (plan §3.7).
-- `tests/SyscallDispatchSuite.lean`'s bridge coverage now drives the pure
-- `syscallDispatchFromAbi` plus the IO.Ref bootstrap directly.

-- ============================================================================
-- AN9-A (DEF-A-M04): TLB+Cache composition witnesses
-- ============================================================================

/-- AN9-A.1: TLB+Cache composition witness — clean a page-table page
    range followed by `dsb ish` so the writeback completes before any
    subsequent operation observes the page-table state.

    Rust: `cache::clean_pagetable_range` in `sele4n-hal/src/cache.rs`. -/
@[extern "cache_clean_pagetable_range"]
opaque ffiCacheCleanPagetableRange : UInt64 → UInt64 → BaseIO Unit

/-- AN9-A.1: I-cache invalidation witness — drop every I-cache line so
    subsequent instruction fetches re-read from coherent memory.

    **Local (non-broadcast) variant** — it reaches only the executing PE.
    WS-SM SM7.D.1: production kernel code under SMP must use
    `icMaintenanceBroadcast` below, which routes to the Inner Shareable
    broadcast variants; this binding is kept for the single-PE boot path,
    symmetric with `ffiTlbiByAsid`.

    Rust: `cache::ic_iallu` in `sele4n-hal/src/cache.rs`. -/
@[extern "cache_ic_iallu"]
opaque ffiIcIallu : BaseIO Unit

-- ============================================================================
-- WS-RC R2.B.5 — Correctness theorems for the syscall-dispatch bridge
-- ============================================================================

/-- The ABI dispatch never takes its `Except.error` arm (`syscallDispatchFromAbi_total`),
so a caller may discharge that arm by `absurd` rather than keep the pre-state alive
to return on it (KSC-1). -/
theorem syscallDispatchFromAbi_ne_error
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st : SystemState) (e : KernelError) :
    syscallDispatchFromAbi ctx executingCore syscallId x0 x1 x2 x3 x4 x5 x6 elr spsr
      spEl0 x30 st ≠ Except.error e := by
  obtain ⟨_, _, h⟩ := syscallDispatchFromAbi_total ctx executingCore syscallId
    x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st
  rw [h]; intro h'; cases h'

/-- WS-RC R2.B.5 (restated at the WS-RA type): When `syscallEntryChecked`
    succeeds on the register-spilled state, `syscallDispatchFromAbi`
    returns `(syscallSuccessOutcome syscallId opCode st' tid, st')`, `opCode`
    the operation the spilled frame selects (`seamOperationCode`) — the
    outcome decided from the caller's post-state (blocked or suspended ⇒ `.blocks`; a
    `Send`, `NBSend` or `Yield` ⇒ `.resumes`; otherwise the shape-driven
    frame composition).

Together with the `total` theorem above, it pins the bridge's behaviour:
no bypass, no shortcut, the verified `syscallEntryChecked` is the sole
source of success outcomes. -/
theorem syscallDispatchFromAbi_ok_of_syscallEntryChecked_ok
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st : SystemState) (tid : SeLe4n.ThreadId) (st' : SystemState)
    (hCur : (st.scheduler.currentOnCore executingCore) = some tid)
    (hNI : SeLe4n.Kernel.isIdleThreadId tid = false)
    (hSyscall :
      syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        = Except.ok ((), st')) :
    syscallDispatchFromAbi ctx executingCore syscallId x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st
      = Except.ok (syscallOkOutcome syscallId
          (seamOperationCode (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid)
          st' tid (syscallEntryInternalCode ctx executingCore
            (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)), st') := by
  unfold syscallDispatchFromAbi
  simp [hCur, hNI, hSyscall]

/-- `syscallDispatchFromAbi_ok_of_syscallEntryChecked_ok` where the arm ran to
completion (no delete loop stopped, `syscallEntryInternalCode` is `none`): the
syscall's success outcome. -/
theorem syscallDispatchFromAbi_success_of_syscallEntryChecked_ok
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st : SystemState) (tid : SeLe4n.ThreadId) (st' : SystemState)
    (hCur : (st.scheduler.currentOnCore executingCore) = some tid)
    (hNI : SeLe4n.Kernel.isIdleThreadId tid = false)
    (hSyscall :
      syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        = Except.ok ((), st'))
    (hRan : syscallEntryInternalCode ctx executingCore
      (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) = none) :
    syscallDispatchFromAbi ctx executingCore syscallId x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st
      = Except.ok (syscallSuccessOutcome syscallId
          (seamOperationCode (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid)
          st' tid, st') := by
  rw [syscallDispatchFromAbi_ok_of_syscallEntryChecked_ok ctx executingCore syscallId
    x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st tid st' hCur hNI hSyscall, hRan]
  rfl


/-- **WS-RA RA.B.5a at the live seam (`blockingArm_returns_no_frame`, plan
§10)**: when the checked entry leaves the caller not runnable — blocked in IPC,
or suspended by its own syscall (a self-suspend, a `Call` that links no reply)
— the **exported boundary** returns `.blocks`: no frame reaches the trap layer,
and the core resumes the thread the committed state runs on it.

The family above is about `syscallReturnOutcome`; this is the composition that
makes it a statement about `lean_syscall_dispatch_cross_core`'s own result, and
it is where the property is actually load-bearing: `dispatch_svc` reads the
outcome tag, and tag 1 is what sends it down the poison-and-park path rather
than writing a return frame into a thread that has not been answered. -/
theorem syscallDispatchFromAbi_blocks_of_not_runnable
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st : SystemState) (tid : SeLe4n.ThreadId) (st' : SystemState) (tcb : TCB)
    (hCur : (st.scheduler.currentOnCore executingCore) = some tid)
    (hNI : SeLe4n.Kernel.isIdleThreadId tid = false)
    (hSyscall :
      syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        = Except.ok ((), st'))
    (hRan : syscallEntryInternalCode ctx executingCore
      (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) = none)
    (hTcb : st'.getTcb? tid = some tcb) (hStop : tcb.isRunnable = false) :
    syscallDispatchFromAbi ctx executingCore syscallId
        x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st
      = Except.ok (.blocks, st') := by
  rw [syscallDispatchFromAbi_success_of_syscallEntryChecked_ok ctx executingCore syscallId
        x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st tid st' hCur hNI hSyscall hRan,
      syscallSuccessOutcome_blocks_of_not_runnable _ _ st' tid tcb hTcb hStop]

/-- …and the negative form the trap layer relies on: **no frame** crosses the
boundary for such a caller. -/
theorem syscallDispatchFromAbi_blocked_returns_no_frame
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st : SystemState) (tid : SeLe4n.ThreadId) (st' : SystemState) (tcb : TCB)
    (hCur : (st.scheduler.currentOnCore executingCore) = some tid)
    (hNI : SeLe4n.Kernel.isIdleThreadId tid = false)
    (hSyscall :
      syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        = Except.ok ((), st'))
    (hRan : syscallEntryInternalCode ctx executingCore
      (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) = none)
    (hTcb : st'.getTcb? tid = some tcb) (hStop : tcb.isRunnable = false) :
    ∀ (frame : Architecture.SyscallReturnFrame) (stAny : SystemState),
      syscallDispatchFromAbi ctx executingCore syscallId
          x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st
        ≠ Except.ok (.returns frame, stAny) := by
  intro frame stAny h
  rw [syscallDispatchFromAbi_blocks_of_not_runnable ctx executingCore syscallId
        x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st tid st' tcb
        hCur hNI hSyscall hRan hTcb hStop] at h
  exact absurd h (by simp)

/-- **WS-RR RR7.3**: the capability guarantee at the **exported seam**.

Register §4 finding 5: the flagship "syscall entry implies capability held"
theorem was stated over the legacy boot-pinned entry (since retired, owner
decision 2026-11-13), whose only non-test callers were the trace harness and the
exception model, while the path the hardware takes
is `@[export lean_syscall_dispatch_cross_core]` →
`syscallDispatchCrossCoreEntry` → this function → `syscallEntryChecked` →
`dispatchSyscallChecked`.  `syscallEntryChecked_implies_capability_held` covers
the entry; this carries it the last hop, to the state the seam itself builds.

The hypothesis is the same one every other `syscallDispatchFromAbi_*` theorem
takes — the entry's success on the register-spilled state — and
`syscallDispatchFromAbi_ok_of_syscallEntryChecked_ok` is its converse: together
they say that a success outcome exists at this seam **only** for a caller whose
capability carried the required right.  The rejection arms cannot manufacture
one: `syscallDispatchFromAbi_error_of_syscallEntryChecked_error` sends an entry
rejection to a computed error frame, `syscallDispatchFromAbi_capFault_faulted`
sends a capability-lookup failure to `.faulted`, and the two pre-dispatch
rejections return the pre-state.

The resolution is stated against `writeFfiRegistersToTcb st tid …` — the
argument spill the seam performs before the entry — because that is the state
the entry is handed.  The spill writes the caller's own register mirror and
nothing else, so this is the same CSpace the trapping thread had. -/
theorem syscallDispatchFromAbi_implies_capability_held
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st : SystemState) (tid : SeLe4n.ThreadId) (st' : SystemState)
    (hCur : (st.scheduler.currentOnCore executingCore) = some tid)
    (hNI : SeLe4n.Kernel.isIdleThreadId tid = false)
    (hSyscall :
      syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        = Except.ok ((), st')) :
    syscallDispatchFromAbi ctx executingCore syscallId x0 x1 x2 x3 x4 x5
        x6 elr spsr spEl0 x30 st
      = Except.ok (syscallOkOutcome syscallId
          (seamOperationCode (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid)
          st' tid (syscallEntryInternalCode ctx executingCore
            (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)), st') ∧
    isInsecureDefaultContext ctx = false ∧
    ∃ regs decoded,
      SeLe4n.Kernel.Architecture.RegisterDecode.decodeSyscallArgsFromState
        (threadOperationCode (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid
          SeLe4n.arm64DefaultLayout regs)
        (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        tid SeLe4n.arm64DefaultLayout regs 32 = Except.ok decoded ∧
      (decoded.syscallId ≠ .yield →
      ∃ tcb, (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6).getTcb? tid
          = some tcb ∧
          ∃ (s : SystemState), ∃ cap ref,
            (decoded.syscallId ≠ .replyRecv ∨
                replyRecvAnsweringReply? ctx
                    { callerId := tid, cspaceRootCap := tcb.spaceCells[0],
                      capAddr := decoded.capAddr,
                      requiredRight := syscallRequiredRight decoded.syscallId }
                    decoded tid (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) =
                  none →
              s = writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) ∧
            lookupSlot tcb decoded.capAddr s = Except.ok ref ∧
            SystemState.lookupSlotCap s ref = some cap ∧
            cap.admitsRight (syscallRequiredRight decoded.syscallId) = true) := by
  refine ⟨syscallDispatchFromAbi_ok_of_syscallEntryChecked_ok ctx executingCore syscallId
            x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st tid st'
            hCur hNI hSyscall, ?_⟩
  obtain ⟨hCtx, tid', regs, decoded, hCurrent', hLookup, hDecode, hHeld⟩ :=
    syscallEntryChecked_implies_capability_held
      ctx SeLe4n.arm64DefaultLayout executingCore 32 _ st' hSyscall
  -- The spill leaves the scheduler untouched, so the thread the entry found on
  -- the executing core is the one this seam resolved.
  have hTidEq : tid' = tid := by
    have hSched : (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6).scheduler
        = st.scheduler := writeFfiRegistersToTcb_scheduler st tid syscallId x0 x1 x2 x3 x4 x5 x6
    rw [hSched, hCur] at hCurrent'
    exact (Option.some.inj hCurrent').symm
  subst hTidEq
  exact ⟨hCtx, regs, decoded, hDecode, hHeld⟩

/-- WS-RC R2.B.5 (restated at the WS-RA type, and again at SM9.B.9): when
    `syscallEntryChecked` rejects on the register-spilled state,
    `syscallDispatchFromAbi` propagates the error as a **computed** error
    frame — the status label on `x1` — over the post-spill `SystemState`
    **with the SM9.B refusal record applied**.

WS-RA RA.B.4's content survives the ledger: an error still stages nothing into
any TCB (`syscallDispatchFromAbi_error_stages_no_frame`, whose second conjunct
is exactly that), which is what keeps `syscallEntryChecked_error_perCore_NI` and
`syscallEntryChecked_error_preserves_proofLayerInvariantBundle` trivially true —
both are statements about `syscallEntryChecked`, whose error arm carries no
post-state at all.  What the ledger adds is confined to one `SystemState`
field: `recordSyscallRefusal_frame` names it, and the projection, machine,
scheduler, object-store and bundle frames say what it costs (nothing). -/
theorem syscallDispatchFromAbi_error_of_syscallEntryChecked_error
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st : SystemState) (tid : SeLe4n.ThreadId) (ke : KernelError)
    (hCur : (st.scheduler.currentOnCore executingCore) = some tid)
    (hNI : SeLe4n.Kernel.isIdleThreadId tid = false)
    (hSyscall :
      syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        = Except.error ke)
    (hKe : ke.isInternal = false)
    (hNoCapFault : syscallCapFaultAt ctx SeLe4n.arm64DefaultLayout
        (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        (cancelReceiveBusyReply ctx executingCore
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid ke = none)
    (hCall : syscallId = Syscall.call.number.toUInt32) :
    syscallDispatchFromAbi ctx executingCore syscallId x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st
      = Except.ok (.returns (Architecture.errorFrameFor
                     (cancelReceiveBusyReply ctx executingCore
                       (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid ke),
                   recordSyscallRefusal ctx executingCore (seamOperationCode (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid) tid ke x0
                     (Architecture.recordErrorOverflow
                       (cancelReceiveBusyReply ctx executingCore
                         (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid ke)) := by
  unfold syscallDispatchFromAbi
  simp [hCur, hNI, hSyscall, hNoCapFault, KernelError.abi_of_not_internal hKe, hKe]
  simp [hCall]

/-- PR #887 review round 3 (**the capability-fault arm**): when the checked
dispatcher refuses and the refusal is the syscall's failed capability
lookup, the seam **delivers** the fault — the outcome is
`.faulted` (tag 2, PR #887 review round 5) and the committed state is the
delivery on the executing core, built from the trap frame's window with the
`SVC` instruction as the restart PC.  The error-frame theorems above are
stated on the complementary arm (`hNoCapFault`); together the two cover the
refusal path. -/
theorem syscallDispatchFromAbi_capFault_faulted
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st : SystemState) (tid : SeLe4n.ThreadId) (ke : KernelError) (fault : Fault)
    (hCur : (st.scheduler.currentOnCore executingCore) = some tid)
    (hNI : SeLe4n.Kernel.isIdleThreadId tid = false)
    (hSyscall :
      syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        = Except.error ke)
    (hCap : syscallCapFaultAt ctx SeLe4n.arm64DefaultLayout
        (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        (cancelReceiveBusyReply ctx executingCore
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid ke = some fault)
    (hDelivered : syscallDropsFault syscallId fault = false) :
    syscallDispatchFromAbi ctx executingCore syscallId x0 x1 x2 x3 x4 x5 x6
        elr spsr spEl0 x30 st
      = Except.ok (.faulted,
          deliverSyscallCapFault ctx executingCore
            (cancelReceiveBusyReply ctx executingCore
              (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid fault
            (syscallWindow syscallId x0 x1 x2 x3 x4 x5 x6 spEl0 x30) elr spsr) := by
  unfold syscallDispatchFromAbi
  simp [hCur, hNI, hSyscall, hCap, hDelivered]

/-- **WS-SX SX7.2 (an error only a `Call` receives)**: when the checked entry
refuses a syscall other than `Call` and the refusal raises no fault, the seam
answers `.resumes` — no error frame, no fifth payload word in the caller's IPC
buffer — and commits the spilled state with only the refusal record, as seL4's
`handleInvocation` does (`if (isCall) replyFromKernel_error`).  The caller's
saved registers are those it trapped with (`syscallDispatchFromAbi_resumes_frame`),
and `.resumes` stages nothing (`stageCallerReturn_resumes`). -/
theorem syscallDispatchFromAbi_error_resumes_of_not_call
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st : SystemState) (tid : SeLe4n.ThreadId) (ke : KernelError)
    (hCur : (st.scheduler.currentOnCore executingCore) = some tid)
    (hNI : SeLe4n.Kernel.isIdleThreadId tid = false)
    (hSyscall :
      syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        = Except.error ke)
    (hKe : ke.isInternal = false)
    (hNoCapFault : syscallCapFaultAt ctx SeLe4n.arm64DefaultLayout
        (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        (cancelReceiveBusyReply ctx executingCore
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid ke = none)
    (hNotCall : syscallId ≠ Syscall.call.number.toUInt32) :
    syscallDispatchFromAbi ctx executingCore syscallId x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st
      = Except.ok (.resumes,
          recordSyscallRefusal ctx executingCore
            (seamOperationCode (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid)
            tid ke x0
            (cancelReceiveBusyReply ctx executingCore
              (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6))) := by
  unfold syscallDispatchFromAbi
  simp [hCur, hNI, hSyscall, hNoCapFault, hNotCall, hKe]

/-- **WS-SX SX7.2 (a non-blocking invocation's failed lookup is silent)**: seL4
runs `handleInvocation` without `isBlocking` for `NBSend` and the invoke phase
of `ReplyRecv`, `NBSendRecv` and `NBSendWait`, so an invoke-phase capability
fault is dropped: no fault is delivered, no register or IPC-buffer word is
written, and the caller resumes with the registers it trapped with
(`syscallDropsFault`; a receive-phase fault is delivered,
`syscallDropsCapFault_recv`).  The committed state differs from the spilled
one only by the refusal's ledger record (`recordDroppedFault`), which the
caller cannot observe (`syscallDispatchFromAbi_invokeFault_dropped_frame`). -/
theorem syscallDispatchFromAbi_invokeFault_dropped
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st : SystemState) (tid : SeLe4n.ThreadId) (ke : KernelError) (fault : Fault)
    (hCur : (st.scheduler.currentOnCore executingCore) = some tid)
    (hNI : SeLe4n.Kernel.isIdleThreadId tid = false)
    (hSyscall :
      syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        = Except.error ke)
    (hCap : syscallCapFaultAt ctx SeLe4n.arm64DefaultLayout
        (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        (cancelReceiveBusyReply ctx executingCore
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6))
          tid ke = some fault)
    (hDrop : syscallDropsFault syscallId fault = true) :
    syscallDispatchFromAbi ctx executingCore syscallId x0 x1 x2 x3 x4 x5
        x6 elr spsr spEl0 x30 st
      = Except.ok (.resumes,
          recordDroppedFault ctx executingCore
            (seamOperationCode (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid)
            tid x0 fault
            (cancelReceiveBusyReply ctx executingCore
              (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6))) := by
  unfold syscallDispatchFromAbi
  simp [hCur, hNI, hSyscall, hCap, hDrop]

/-- A dropped fault's record writes the refusal ledger and nothing else. -/
theorem recordDroppedFault_frame (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (opCode : UInt32)
    (tid : SeLe4n.ThreadId) (x0 : UInt64) (fault : Fault) (st : SystemState) :
    ∃ L : RefusalLedger,
      recordDroppedFault ctx executingCore opCode tid x0 fault st =
        { st with declassificationRefusals := L } := by
  cases fault with
  | capFault a r lf =>
    rw [recordDroppedFault_capFault]
    exact recordSyscallRefusal_frame ctx executingCore opCode tid _ x0 st
  | _ => exact ⟨st.declassificationRefusals, rfl⟩

/-- **A dropped fault is invisible to its caller**: the state the seam commits
for it gives every thread the return frame the spilled state gave it, so the
caller resumes with the registers it trapped with, as seL4's dropped fault
leaves them, though the refusal is recorded in the ledger. -/
theorem syscallDispatchFromAbi_invokeFault_dropped_frame
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st : SystemState) (tid : SeLe4n.ThreadId) (ke : KernelError) (fault : Fault)
    (hCur : (st.scheduler.currentOnCore executingCore) = some tid)
    (hNI : SeLe4n.Kernel.isIdleThreadId tid = false)
    (hSyscall :
      syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        = Except.error ke)
    (hCap : syscallCapFaultAt ctx SeLe4n.arm64DefaultLayout
        (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        (cancelReceiveBusyReply ctx executingCore
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6))
          tid ke = some fault)
    (hDrop : syscallDropsFault syscallId fault = true) :
    ∃ post : SystemState,
      syscallDispatchFromAbi ctx executingCore syscallId x0 x1 x2 x3 x4 x5
          x6 elr spsr spEl0 x30 st = Except.ok (.resumes, post) ∧
      (∀ t, Architecture.readReturnFrame post t =
        Architecture.readReturnFrame (cancelReceiveBusyReply ctx executingCore
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) t) := by
  refine ⟨_, syscallDispatchFromAbi_invokeFault_dropped ctx executingCore syscallId
    x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st tid ke fault hCur hNI hSyscall hCap hDrop, ?_⟩
  intro t
  obtain ⟨L, hL⟩ := recordDroppedFault_frame ctx executingCore
    (seamOperationCode (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid)
    tid x0 fault (cancelReceiveBusyReply ctx executingCore
      (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6))
  rw [hL]
  rfl

/-- **A dropped fault of a recording syscall lands in the ledger**: the
record names the caller, its domain, the invoked operation, the operand word
and, as its reason, seL4's failed lookup carrying the fault's lookup fault. -/
theorem syscallDispatchFromAbi_invokeFault_dropped_records
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st : SystemState) (tid : SeLe4n.ThreadId) (ke : KernelError) (sid : SyscallId)
    (capAddress : UInt64) (inRecv : Bool) (lf : LookupFault)
    (hCur : (st.scheduler.currentOnCore executingCore) = some tid)
    (hNI : SeLe4n.Kernel.isIdleThreadId tid = false)
    (hDecode : SyscallId.ofNat? (seamOperationCode
      (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid).toNat = some sid)
    (hRecords : refusalSeamClass sid = .records)
    (hSyscall :
      syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        = Except.error ke)
    (hCap : syscallCapFaultAt ctx SeLe4n.arm64DefaultLayout
        (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        (cancelReceiveBusyReply ctx executingCore
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6))
          tid ke = some (.capFault capAddress inRecv lf))
    (hDrop : syscallDropsFault syscallId (.capFault capAddress inRecv lf) = true) :
    syscallDispatchFromAbi ctx executingCore syscallId x0 x1 x2 x3 x4 x5
        x6 elr spsr spEl0 x30 st =
      Except.ok (.resumes,
        { cancelReceiveBusyReply ctx executingCore
            (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) with
          declassificationRefusals :=
            recordRefusal (cancelReceiveBusyReply ctx executingCore
                (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)).declassificationRefusals
              { originatingCore := executingCore
                subject := tid
                subjectDomain := (liftLegacyContext ctx).threadDomainOf tid
                syscall := sid
                reason := .failedLookup false lf
                requestedTarget := SeLe4n.CPtr.ofNat x0.toNat
                refusedReceiver := none } }) := by
  rw [syscallDispatchFromAbi_invokeFault_dropped ctx executingCore syscallId
    x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st tid ke _ hCur hNI hSyscall hCap hDrop,
    recordDroppedFault_capFault]
  simp [recordSyscallRefusal, hDecode, hRecords, KernelError.isInternal, KernelError.toDiscriminant,
    KernelError.kernelErrorAbiBound]

/-- **The registers a resumed caller returns with are the ones it trapped
with**: the spill writes the trapped `x0`-`x5` into the caller's saved
context, so its staged return frame reads them back
(`Architecture.readReturnFrame`), and a `.resumes` outcome stages nothing over
them (`stageCallerReturn_resumes`). -/
theorem syscallDispatchFromAbi_resumes_frame (st : SystemState) (tid : SeLe4n.ThreadId)
    (syscallId : UInt32) (x0 x1 x2 x3 x4 x5 x6 : UInt64) (tcb : TCB)
    (hInv : st.objects.invExt) (hT : st.getTcb? tid = some tcb) :
    Architecture.readReturnFrame (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid =
      { x0 := x0, x1 := x1, x2 := x2, x3 := x3, x4 := x4, x5 := x5 } := by
  rw [writeFfiRegistersToTcb_eq_updateTcb]
  unfold Architecture.readReturnFrame
  rw [SystemState.updateTcb_getTcb?_self _ _ _ hInv, hT]
  simp [ffiRegisterSpill, SeLe4n.RegisterFile.gpr, SeLe4n.word_writeReg, SeLe4n.arm64DefaultLayout]

/-- WS-RA RA.B.4 (`syscallDispatchFromAbi_error_stages_no_frame`): on
every error arm the returned state carries **no return-frame write**.  The
error frame exists only in the returned *outcome*, computed at the boundary
from the `KernelError` (`Architecture.errorFrame`), never staged.

**Restated at SM9.B.9, and deliberately not weakened.**  The two pre-dispatch
rejections still return the pre-state itself; an entry rejection now returns
the argument-spilled state *plus* the attributed refusal record, so "returns
exactly the spilled state" would be false.  The property that mattered is not
state identity but that no TCB's return frame moved, and that is now the second
conjunct — `readReturnFrame` at the caller is literally unchanged across the
ledger write.  Stating it that way keeps the theorem true of the transition the
boundary actually runs, rather than of one it no longer performs.  **WS-SX
SX1.2**: the spilled state is first given the error's fifth payload word, in
the caller's IPC buffer `msg[4]`, on a five-word payload with a buffer
(`Architecture.recordErrorOverflow`, seL4's `setMR` past the four inline
registers); that write is to user memory, and no return frame moves with it. -/
theorem syscallDispatchFromAbi_error_stages_no_frame
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st : SystemState) (tid : SeLe4n.ThreadId) (ke : KernelError)
    (hCur : (st.scheduler.currentOnCore executingCore) = some tid)
    (hNI : SeLe4n.Kernel.isIdleThreadId tid = false)
    (hSyscall :
      syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        = Except.error ke)
    (hKe : ke.isInternal = false)
    (hNoCapFault : syscallCapFaultAt ctx SeLe4n.arm64DefaultLayout
        (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        (cancelReceiveBusyReply ctx executingCore
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid ke = none)
    (hCall : syscallId = Syscall.call.number.toUInt32) :
    (syscallDispatchFromAbi ctx executingCore syscallId x0 x1 x2 x3 x4 x5
        x6 elr spsr spEl0 x30 st).map (·.2)
      = Except.ok (recordSyscallRefusal ctx executingCore (seamOperationCode (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid) tid ke x0
          (Architecture.recordErrorOverflow
            (cancelReceiveBusyReply ctx executingCore
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid ke)) ∧
    Architecture.readReturnFrame
        (recordSyscallRefusal ctx executingCore (seamOperationCode (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid) tid ke x0
          (Architecture.recordErrorOverflow
            (cancelReceiveBusyReply ctx executingCore
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid ke)) tid
      = Architecture.readReturnFrame
          (cancelReceiveBusyReply ctx executingCore
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid := by
  refine ⟨?_, by
    rw [recordSyscallRefusal_readReturnFrame_eq ctx executingCore _ tid ke x0 _ tid,
      Architecture.readReturnFrame_recordErrorOverflow]⟩
  rw [syscallDispatchFromAbi_error_of_syscallEntryChecked_error ctx executingCore
    syscallId x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st tid ke hCur hNI hSyscall hKe hNoCapFault hCall]
  rfl

/-- WS-SM SM9.B.9 (**the caller learns exactly what it learned before**): on
the refusal arm the outcome handed back is the error frame computed from `ke`
alone — it mentions neither the ledger nor its occupancy.

This is the acceptance item the plan states as *"no distinguishable record of
the `auditLogCapacityExceeded` reason"* for the caller.  The record **does**
carry that reason, because it is the only durable evidence that an authorized
downgrade hit the trail's capacity bound and a monitor needs it; what must not
happen is that the *refused caller* can resolve it, and it cannot: the outcome
is `Architecture.errorFrameFor` of the error and the caller's own IPC buffer,
exactly as before the ledger existed, and
`recordRefusal` is total so the ledger contributes no error of its own.  The
occupancy channel is therefore closed by the ledger's read gate rather than by
discarding the evidence. -/
theorem refusalLedger_write_is_caller_invisible
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st : SystemState) (tid : SeLe4n.ThreadId) (ke : KernelError)
    (hCur : (st.scheduler.currentOnCore executingCore) = some tid)
    (hNI : SeLe4n.Kernel.isIdleThreadId tid = false)
    (hSyscall :
      syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        = Except.error ke)
    (hKe : ke.isInternal = false)
    (hNoCapFault : syscallCapFaultAt ctx SeLe4n.arm64DefaultLayout
        (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        (cancelReceiveBusyReply ctx executingCore
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid ke = none)
    (hCall : syscallId = Syscall.call.number.toUInt32) :
    (syscallDispatchFromAbi ctx executingCore syscallId x0 x1 x2 x3 x4 x5
        x6 elr spsr spEl0 x30 st).map (·.1)
      = Except.ok (.returns (Architecture.errorFrameFor
        (cancelReceiveBusyReply ctx executingCore
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid ke)) := by
  rw [syscallDispatchFromAbi_error_of_syscallEntryChecked_error ctx executingCore
    syscallId x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st tid ke hCur hNI hSyscall hKe hNoCapFault hCall]
  rfl

/-- WS-SM SM9.B.9 (**the seam records, end to end**): a refused declassification
lands an attributed record in the committed state's ledger.

Stated at the boundary rather than at `recordSyscallRefusal`, because the
boundary is what the hardware calls: the composition of "the error arm commits a
state" with "that state carries the record" is the property SM8.C's registered
gap said could not be had. -/
theorem syscallDispatchFromAbi_records_refusal
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st : SystemState) (tid : SeLe4n.ThreadId) (ke : KernelError) (sid : SyscallId)
    (hCur : (st.scheduler.currentOnCore executingCore) = some tid)
    (hNI : SeLe4n.Kernel.isIdleThreadId tid = false)
    (hDecode : SyscallId.ofNat? (seamOperationCode (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid).toNat = some sid)
    (hRecords : refusalSeamClass sid = .records)
    (hSyscall :
      syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        = Except.error ke)
    (hKe : ke.isInternal = false)
    (hNoCapFault : syscallCapFaultAt ctx SeLe4n.arm64DefaultLayout
        (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        (cancelReceiveBusyReply ctx executingCore
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid ke = none)
    (hCall : syscallId = Syscall.call.number.toUInt32) :
    ∃ post : SystemState,
      (syscallDispatchFromAbi ctx executingCore syscallId x0 x1 x2 x3 x4 x5
        x6 elr spsr spEl0 x30 st).map (·.2) = Except.ok post ∧
      post.declassificationRefusals.recent.get
          (cancelReceiveBusyReply ctx executingCore
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)).declassificationRefusals.nextSlot
        = some { originatingCore := executingCore
                 subject := tid
                 subjectDomain := (liftLegacyContext ctx).threadDomainOf tid
                 syscall := sid
                 reason := ke
                 requestedTarget := SeLe4n.CPtr.ofNat x0.toNat
                 refusedReceiver := none } := by
  refine ⟨recordSyscallRefusal ctx executingCore (seamOperationCode (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid) tid ke x0
      (Architecture.recordErrorOverflow
        (cancelReceiveBusyReply ctx executingCore
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid ke), ?_, ?_⟩
  · rw [syscallDispatchFromAbi_error_of_syscallEntryChecked_error ctx executingCore
      syscallId x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st tid ke hCur hNI hSyscall hKe hNoCapFault hCall]
    rfl
  · rw [recordSyscallRefusal_records ctx executingCore _ tid ke x0 _ sid hDecode hRecords hKe]
    simp only [Architecture.recordErrorOverflow_declassificationRefusals]
    exact recordRefusal_writes_selected_slot _ _

/-- WS-SM SM9.B.9 (**the load-bearing negative**): a refused *exempt* syscall
leaves the ledger exactly as it was.

Without it the ledger would be a general syscall-failure log, which is not what
the plan scopes and not what the ring is sized for: ordinary refusals — a
`.send` to a full endpoint queue, a bad capability — would evict the policy
exceptions a monitor is looking for, and any subject could clear the evidence
by issuing 32 failing syscalls.  The committed state is the spilled state with
only the error's fifth payload word written to the caller's buffer, which keeps
the ledger (`Architecture.recordErrorOverflow_declassificationRefusals`). -/
theorem syscallDispatchFromAbi_exempt_refusal_frames_ledger
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st : SystemState) (tid : SeLe4n.ThreadId) (ke : KernelError) (sid : SyscallId)
    (hCur : (st.scheduler.currentOnCore executingCore) = some tid)
    (hNI : SeLe4n.Kernel.isIdleThreadId tid = false)
    (hDecode : SyscallId.ofNat? (seamOperationCode (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6) tid).toNat = some sid)
    (hExempt : refusalSeamClass sid = .exempt)
    (hSyscall :
      syscallEntryChecked ctx SeLe4n.arm64DefaultLayout executingCore 32
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        = Except.error ke)
    (hKe : ke.isInternal = false)
    (hNoCapFault : syscallCapFaultAt ctx SeLe4n.arm64DefaultLayout
        (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)
        (cancelReceiveBusyReply ctx executingCore
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid ke = none)
    (hCall : syscallId = Syscall.call.number.toUInt32) :
    (syscallDispatchFromAbi ctx executingCore syscallId x0 x1 x2 x3 x4 x5
        x6 elr spsr spEl0 x30 st).map (·.2)
      = Except.ok (Architecture.recordErrorOverflow
          (cancelReceiveBusyReply ctx executingCore
          (writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6)) tid ke) := by
  rw [syscallDispatchFromAbi_error_of_syscallEntryChecked_error ctx executingCore
    syscallId x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st tid ke hCur hNI hSyscall hKe hNoCapFault hCall,
    recordSyscallRefusal_exempt ctx executingCore _ tid ke x0 _ sid hDecode hExempt]
  rfl

/-- WS-RC R2.B.5: When the scheduler has no current thread, the FFI
    surfaces `.illegalState` without invoking `syscallEntryChecked`.

This is the FFI's defence against being called outside a syscall
context (e.g., during early boot before the scheduler has elected a
thread).  No state is mutated. -/
theorem syscallDispatchFromAbi_illegalState_when_no_current
    (ctx : LabelingContext)
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 : UInt64)
    (st : SystemState)
    (hCur : (st.scheduler.currentOnCore executingCore) = none) :
    syscallDispatchFromAbi ctx executingCore syscallId x0 x1 x2 x3 x4 x5 x6 elr spsr spEl0 x30 st
      = Except.ok (.returns (Architecture.errorFrame .illegalState false), st) := by
  unfold syscallDispatchFromAbi
  simp [hCur]

/-- WS-RC R2.B.5: `writeFfiRegistersToTcb` reduces to the original
    state when the target object is not a TCB (or absent).  The
    `syscallEntryChecked` path then immediately surfaces
    `.objectNotFound` or `.illegalState` per its own preconditions.

The proof is a definitional unfolding — the `match` arm for
non-TCB / missing objects returns `st` unchanged. -/
theorem writeFfiRegistersToTcb_id_when_not_tcb
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (syscallId : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 : UInt64)
    (hNotTcb : ∀ tcb : TCB, st.objects[tid.toObjId]? ≠ some (.tcb tcb)) :
    writeFfiRegistersToTcb st tid syscallId x0 x1 x2 x3 x4 x5 x6 = st := by
  have hNone : st.getTcb? tid = none := by
    unfold SystemState.getTcb?
    cases h : st.objects[tid.toObjId]? with
    | none => rfl
    | some obj =>
      cases obj with
      | tcb tcb =>
        exact absurd h (hNotTcb tcb)
      | endpoint _ => rfl
      | notification _ => rfl
      | cnode _ => rfl
      | vspaceRoot _ => rfl
      | untyped _ => rfl
      | schedContext _ => rfl
      | reply _ | frame _ | pageTable _ | asidPool _ => rfl
  unfold writeFfiRegistersToTcb
  exact SystemState.updateTcb_eq_self_of_none hNone _

/-- WS-RC R2.B.5: `readReturnValue` is total — it reads `0` whenever
    the target object is not a TCB (or absent).  Used by callers that
    need to reason about the post-error encoded UInt64 without having
    to case-split on TCB presence. -/
theorem readReturnValue_zero_when_not_tcb
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hNotTcb : ∀ tcb : TCB, st.objects[tid.toObjId]? ≠ some (.tcb tcb)) :
    readReturnValue st tid = 0 := by
  unfold readReturnValue SystemState.getTcb?
  cases h : st.objects[tid.toObjId]? with
  | none => rfl
  | some obj =>
    cases obj with
    | tcb tcb =>
      exact absurd h (hNotTcb tcb)
    | endpoint _ => rfl
    | notification _ => rfl
    | cnode _ => rfl
    | vspaceRoot _ => rfl
    | untyped _ => rfl
    | schedContext _ => rfl
    | reply _ | frame _ | pageTable _ | asidPool _ => rfl

end SeLe4n.Platform.FFI
