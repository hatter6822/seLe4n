-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Platform.Sim.Contract
import SeLe4n.Platform.FFI
import SeLe4n.Platform.RPi5.Contract
import SeLe4n.Platform.RPi5.VSpaceBoot
import SeLe4n.Kernel.Architecture.CacheModel
import SeLe4n.Kernel.Architecture.ExceptionModel
import SeLe4n.Kernel.Architecture.TimerModel
-- AG6-C/AG6-D: the ARMv8 `VSpaceBackend` instance and its refinement proof,
-- integrated into no execution path (`SELE4N_SPEC.md` §8.15.1, item 4:
-- "test-anchored, not production-imported") and, until `v0.35.76`, in no
-- library root either -- built by `tests/WxDefenseSuite.lean` alone, which put
-- it outside every Tier 1 census's environment.  Staged so that CI builds it on
-- every PR and the censuses see it; §8.15.1's roadmap item 3 (the RPi5
-- `VSpaceBackend` selection) is what would promote it.
import SeLe4n.Kernel.Architecture.VSpaceARMv8
-- AN9-C / AN9-A / AN9-B: hardware-binding closure modules
import SeLe4n.Kernel.Architecture.BarrierComposition
import SeLe4n.Kernel.Architecture.TlbCacheComposition
-- AN12-B (Theme 4.4): SMP-latent single-core assumption inventory
import SeLe4n.Kernel.Concurrency.Assumptions
-- WS-SM SM0.C (closes SMP-H3): build-time `@`-references for every
-- `smpLatentInventory` entry's `identifier` and `sourceTheorem` so a
-- renamed underlying symbol fails the build instead of silently
-- leaving a dangling inventory entry.  This is the post-AN12-B
-- "audit-by-source-read" pattern's structural replacement.
import SeLe4n.Kernel.Concurrency.Anchors
-- WS-SM SM0.E/SM0.F/SM0.H/SM0.I: foundational typed-identifier modules
-- pulled into Staged so the SM0 build closure is one unit.  No runtime
-- behavior change at SM0; SM1..SM10 wire these into kernel transitions.
import SeLe4n.Kernel.Concurrency.Types
import SeLe4n.Kernel.Concurrency.Locks
import SeLe4n.Kernel.Concurrency.Locks.Kind
import SeLe4n.Kernel.Concurrency.Sgi
-- WS-SM SM1.B.5: typed FFI wrapper for `ffi_current_core_id`.  Pulled
-- into Staged so CI builds the bridge (CoreId-typed wrapper around the
-- Rust per-CPU base) on every push.  Reachability: production import
-- closure runs through here even before per-core scheduler state lands
-- at SM5.
-- WS-SM SM5.C.5: per-core reschedule kernel entry — the receiver seam of
-- the cross-core wake protocol (`@[export lean_per_core_reschedule]`,
-- resolved by the Rust `.reschedule` SGI handler
-- `trap.rs::reschedule_sgi_handler`) and the definitional body of the
-- secondary bring-up entry.  Pulled into Staged so CI builds the seam and
-- keeps the C-callable wrapper emitted on every push.
import SeLe4n.Kernel.PerCoreRescheduleEntry
-- WS-SM SM1.C.6 / SM5.C.5: secondary-core kernel entry.  Pulled into
-- Staged so CI verifies the `@[export lean_secondary_kernel_main]`
-- attribute keeps emitting a C-callable wrapper that the Rust HAL's
-- `rust_secondary_main` (smp.rs Step 5, inside
-- `kernel_entry::with_kernel_entry`, before `enable_irq`) resolves at
-- link time.  The SM1.C `pure ()` placeholder body is replaced: bring-up
-- is definitionally the core's first reschedule
-- (`secondaryKernelMain_eq_perCoreRescheduleEntry`).
import SeLe4n.Kernel.SecondaryEntry
-- WS-SM SM1.E.4: typed `tlbiForSharing` FFI wrapper.
-- PRODUCTION since SM7.B: `SyscallDispatchEntry.completeShootdownRounds`
-- (the live shootdown round's initiator-local broadcast TLBI) consumes
-- it, so the module is in the `SeLe4n.lean` closure.  The import stays
-- here for graph continuity (the promoted `TlbShootdown` precedent
-- below); the module no longer appears in the staged allowlist.
import SeLe4n.Kernel.Architecture.TlbiForSharing
-- WS-SM SM7.A: TLB shootdown descriptor + per-core pending/ack state
-- (TlbShootdownDescriptor, TlbShootdownState, enqueueShootdown /
-- drainShootdowns / acknowledgeShootdown / beginShootdownRound, the
-- maxPendingPerCore capacity bound + preservation theorems).
-- PRODUCTION since the SM7.A completion cut: `Model/State.lean` mounts
-- the state as `SystemState.tlbShootdown`, so the module is in the
-- `SeLe4n.lean` closure.  The import stays here for graph continuity
-- (mirroring the promoted `Locks.RwLock` / `MemoryModel` precedent);
-- the module no longer appears in the staged allowlist.
import SeLe4n.Kernel.Architecture.TlbShootdown
-- WS-SM SM2.A: abstract memory model for verified lock primitives.
-- Pulled into Staged so CI builds the operational ARMv8.1-A LSE memory
-- model (MemoryOrder, MemoryEvent, MemoryTrace, synchronizesWith,
-- happensBefore + partial-order theorems) on every push.  Reachability:
-- staged at SM2.A; SM2.B (TicketLock) and SM2.C (RwLock) are the first
-- runtime exercisers.
import SeLe4n.Kernel.Concurrency.MemoryModel
-- WS-SM SM2.B: abstract TicketLock specification.  Pulled into Staged so
-- CI builds the operational TicketLock spec (TicketLockState, applyOp,
-- promotePending, releaseAndPromote, the 8-conjunct wf invariant, plus
-- the substantive theorems mutex / FIFO / bounded-wait / RA-pairing /
-- reachability / determinism / wf-preservation closure-form) on every
-- push.  Reachability: staged at SM2.B; SM3 per-object lock proofs are
-- the first runtime exercisers.
import SeLe4n.Kernel.Concurrency.Locks.TicketLock
-- WS-SM SM2.C: abstract RwLock specification.  Pulled into Staged so CI
-- builds the operational RwLock spec (RwLockState, AccessMode, RwLockOp,
-- applyOp, promoteWaitersOnWriterRelease, promoteWaitersIfReadersEmpty,
-- the 5-conjunct wf invariant, plus the substantive theorems writer-
-- readers-exclusion / reader-multiplicity / FIFO admission / bounded-
-- wait / RA-pairing / reader-batching / no-writer-starvation / wf-
-- preservation / determinism / closure-form / bit-packed encoding).
-- Reachability: staged at SM2.C; SM3 per-object lock proofs are the
-- first runtime exercisers.
import SeLe4n.Kernel.Concurrency.Locks.RwLock
-- WS-SM SM2.C.20: refinement bridge between the Lean abstract state
-- and the CAS-retry lock's bit-packed AtomicU64 (`rw_lock.rs`).
-- Documents that lock's FIFO divergence and exports the simulation φ
-- (`rwLockSim`).  The *deployed* lock's bridge is the next import.
import SeLe4n.Kernel.Concurrency.Locks.ReleaseBudgetTiming
import SeLe4n.Kernel.Concurrency.Locks.RwLockRefinement
-- WS-RR RR6.4 … RR6.9: QueuedRwLock refinement bridge between the Lean
-- abstract state and the *deployed* ticket lock's four atomic words.
-- Unlike `rwLockSim`, `queuedSim` represents the abstract `waiters`
-- queue (as the half-open ticket interval), so FIFO admission is a
-- theorem here rather than a documented divergence.
import SeLe4n.Kernel.Concurrency.Locks.QueuedRwLockRefinement
-- WS-SM SM2.D: TicketLock refinement bridge between the Lean abstract
-- state and the Rust two-u64 concrete representation.  Defines
-- `ticketLockSim` and exports the F-01 anchor theorem
-- `rust_ticketLock_refines_lean` for the SM2.D.7 lockPrimitives
-- aggregator.
import SeLe4n.Kernel.Concurrency.Locks.TicketLockRefinement
import SeLe4n.Kernel.Concurrency.Locks.Refinement
-- WS-SM SM2.D: typed lock FFI wrappers + RAII combinators.  Wraps the
-- raw `Platform.FFI.ffi*` lock declarations into typed Lean APIs
-- (`TicketLockHandle`, `RwLockHandle`, `withTicketLock`, `withReadLock`,
-- `withWriteLock`).  Reachability: staged at SM2.D; SM3+ per-object
-- locks are the first runtime exercisers.
import SeLe4n.Kernel.Concurrency.LockBridge
-- WS-SM SM2.D.7: lock-primitive theorem inventory.  Aggregates the
-- substantive SM2 theorems, with a `lockPrimitives_count` size
-- witness.  Used by the cross-language symmetry script
-- `scripts/check_lock_ffi_symmetry.sh`.
import SeLe4n.Kernel.Concurrency.LockPrimitives
-- WS-RR RR0.6: the SMP completion-phase theorem manifest.  One entry per
-- WS-SM SM0..SM10, each phase naming the theorem inventories that phase
-- owns; `smpInventoriedTheoremCount` is the sum over those entries, and
-- each entry's declared count is proved equal to the real inventory
-- lengths.  This is the SM10 theorem marker the release-closure plan
-- listed as a hand-summed literal — the sum that ran SM8 -> SM10 with no
-- SM9 term.  `SmpCompletionPhase.all` + `smpPhaseTheoremManifest_covers_all`
-- make an omitted phase fail elaboration; the Tier-0 gate
-- `scripts/generate_smp_theorem_manifest.py --check` makes an unclaimed
-- inventory fail the build lane.
import SeLe4n.Kernel.Concurrency.PhaseTheoremManifest
-- WS-SM SM3.B + SM3.C + SM3.D + SM3.E: LockSet + per-transition lockSet
-- declarations + the canonical sort and ordered/complete/canonical theorems +
-- LockId.fromObject / LockId.lookup projection layer +
-- per-transition lockSet_consistent theorems + 72-theorem SM3.B inventory
-- + SM3.C `withLockSet` 2PL combinator + per-object acquire/release
-- primitives + `lockSetHeld` predicate + 2PL discipline theorems
-- (`lockSet_acquired_in_order`, `lockSet_released_in_reverse`,
-- `lockSet_atomic_under_2pl`, `withLockSet_invariant_preserved`) + SM3.C.11
-- dynamic PIP-chain-walk machinery + 51-theorem SM3.C inventory + SM3.D
-- deadlock-freedom (`deadlockFreedom_under_2pl_and_ordering`,
-- `waitGraph_acyclic_under_2pl`, `boundedWait_under_2pl`) + 66-theorem
-- SM3.D inventory + SM3.E serializability (`serializability_under_2pl`
-- Theorem 2.1.10, `conflictGraph_acyclic`, `strictly_2pl_preserved`,
-- the SM3.E.5 commutativity lemmas, `singleCore_proof_preservation`
-- Corollary 2.1.11) + 111-theorem SM3.E inventory.
-- Staged at SM3.C/D/E; SM5+ per-core scheduler integration is the first
-- runtime exerciser.  Reachability: every `@[export]` body in the
-- future SM3.C.9 migration wraps its kernel-transition action in
-- `withLockSet (lockSet_τ args)`, threading the SM3.B canonical sort
-- through `acquireAll` and the reverse through `releaseAll`.
import SeLe4n.Kernel.Concurrency.LockSet
-- WS-RR RR7.18: size bounds for the STATE-RESOLVED lock footprints — the sets
-- RR7.12's bracket actually acquires, as opposed to the argument-taking bases
-- `lockSetTransitions_within_bound` covers.  Staged rather than stated beside
-- each footprint because the bounds cite `Locks/Deadlock.lean`, whose WCRT and
-- deadlock models no kernel image links.
import SeLe4n.Kernel.Concurrency.Locks.ResolvedFootprintBounds
-- WS-RR RR7.41's walk-interior CSpace footprint, staged at `v0.35.76` for the
-- reason the RR7.18 bounds above are: its conflict theorem
-- (`cspaceWalk_conflicts_with_delete`) is stated against SM3.E's
-- `ktiSharesConflictingLock`, so its chain runs through `Locks/Serializability`
-- -> `Locks/Deadlock`, which no kernel image links.  Its header claimed
-- PRODUCTION from `v0.34.90` while no library root imported it, and the
-- store-access census's domain reconciliation found it.  A proof links into no
-- image and CI builds it here on every PR; the live seam consumes it nowhere --
-- `abiEntryGate` refuses a multi-level walk and the root-only footprint is
-- complete (`v0.34.91`).
import SeLe4n.Kernel.Capability.CSpaceWalkFootprint
-- WS-SM SM4.C: per-core scheduler invariant migration.  Lifts every
-- per-core scheduler invariant predicate to an explicit `(c : CoreId)`
-- parameter (plan §5.3/§5.6), exports the aggregate
-- `schedulerInvariant_perCore` (SM4.C.29) + `schedulerInvariant_smp`, the
-- boot-core bridges to the live `schedulerInvariantBundle*` surface, the
-- per-core / idle-core frame lemmas, the cross-core pairwise-independence
-- theorem (SM4.C.30), and the single-core-preservation-lifts-to-SMP
-- skeleton.  Reachability: staged at SM4.C; SM5's per-core scheduler
-- operations are the first runtime exerciser (which will move it
-- production-reached).
import SeLe4n.Kernel.Scheduler.Invariant.PerCore
-- WS-SM SM4.C audit-pass-4: per-operation per-core preservation theorems
-- for the 5 boot-core scheduler operations that have a single-core
-- `schedulerInvariantBundleFull` preservation theorem (`schedule`,
-- `handleYield`, `timerTick`, `switchDomain`, `scheduleDomain`), plus a
-- base-aggregate bridge for `chooseThread`.  Composes existing single-
-- core preservation theorems with the SM4.C SMP-preservation skeleton.
import SeLe4n.Kernel.Scheduler.Invariant.PerCorePreservation
-- WS-SM SM5.I: per-core invariant suite (WS-SM SM5
-- §5 SM5.I, §6.1).  Assembles the SM4.C/SM4.D per-core predicates into the
-- coherent suite and proves SM5.I.8 — preservation by every SM5 per-core
-- transition — via the `schedulerInvariantStructural_perCore` / `_smp` safety
-- invariant (the four register-bank-independent, transition-stable conjuncts:
-- queueCurrentConsistent ∧ currentThreadValid ∧ runnableThreadsAreTCBs ∧
-- runQueueWellFormed) and the per-arbitrary-core SMP-preservation engine
-- `schedulerInvariantStructural_smp_of_establish_and_frame`.  Transitions
-- proven to preserve `schedulerInvariantStructural_smp`: advanceDomainOnCore,
-- enqueueRunnableOnCore, wakeThread, scheduleEffectiveOnCore / scheduleOrIdleOnCore,
-- switchToThreadOnCore, handleRescheduleSgiOnCore, storeIdleThreadOnCore,
-- replenishOnCore, decrementDomainTimeOnCore.  Plus the suite index (SM5.I.1–I.7,
-- I.9) bridging the structural core to the full SM4.C aggregate and the SM4.D
-- cross-subsystem suite.  Every theorem depends only on the standard
-- foundational axioms.  SM5's live per-core run loop is the first runtime
-- exerciser (which will move it production-reached).
import SeLe4n.Kernel.Scheduler.Invariant.PerCoreInvariantSuite
-- KSC-1 PR B: the reschedule flags cover the commit diff (the relation, its
-- composition laws, the bridge to `computeCrossCoreSgis`, and the primitive
-- and key-hook coverage lemmas).  Staged until PR C's seams consume it.
import SeLe4n.Kernel.Scheduler.Invariant.ReschedulePendingCoverage
import SeLe4n.Kernel.Scheduler.Invariant.ReschedulePendingSchedulingPoints
import SeLe4n.Kernel.ReschedulePendingArms.Capability
import SeLe4n.Kernel.ReschedulePendingArms.Scheduling
import SeLe4n.Kernel.ReschedulePendingArms.Cancellation
import SeLe4n.Kernel.ReschedulePendingArms.Lifecycle
import SeLe4n.Kernel.ReschedulePendingArms.Ipc
import SeLe4n.Kernel.ReschedulePendingArms.Dispatch
import SeLe4n.Kernel.ReschedulePendingArms.Entry
import SeLe4n.Kernel.ReschedulePendingArms.Tick
import SeLe4n.Kernel.KernelRecords.Frame
import SeLe4n.Kernel.KernelRecords.Scheduling
import SeLe4n.Kernel.KernelRecords.Tails
import SeLe4n.Kernel.KernelRecords.IpcPrimitives
import SeLe4n.Kernel.KernelRecords.CapabilityPrimitives
import SeLe4n.Kernel.KernelRecords.IpcSend
import SeLe4n.Kernel.KernelRecords.Donation
import SeLe4n.Kernel.KernelRecords.IpcReceive
import SeLe4n.Kernel.KernelRecords.IpcCall
import SeLe4n.Kernel.KernelRecords.IpcReply
import SeLe4n.Kernel.KernelRecords.IpcNotification
import SeLe4n.Kernel.KernelRecords.Fault
import SeLe4n.Kernel.KernelRecords.Cancellation
import SeLe4n.Kernel.KernelRecords.ThreadLifecycle
import SeLe4n.Kernel.KernelRecords.Thread
import SeLe4n.Kernel.KernelRecords.Capability
import SeLe4n.Kernel.KernelRecords.SchedulingArms
import SeLe4n.Kernel.KernelRecords.Timer
import SeLe4n.Kernel.KernelRecords.Audit
import SeLe4n.Kernel.KernelRecords.Boot
import SeLe4n.Kernel.KernelRecords.Finalise
import SeLe4n.Kernel.KernelRecords.Delete
import SeLe4n.Kernel.KernelRecords.VSpace
import SeLe4n.Kernel.KernelRecords.SetSpace
import SeLe4n.Kernel.KernelRecords.Retype
import SeLe4n.Kernel.KernelRecords.LifecycleWaiters
import SeLe4n.Kernel.KernelRecords.IpcStages
import SeLe4n.Kernel.KernelRecords.Dispatch
import SeLe4n.Kernel.KernelRecords.Entry
import SeLe4n.Kernel.KernelRecords.SyscallEntry
import SeLe4n.Kernel.ContextLenders.Stage
import SeLe4n.Kernel.ContextLenders.Entry
import SeLe4n.Kernel.ContextLenders.Timer
import SeLe4n.Kernel.ContextLenders.Interrupt
import SeLe4n.Kernel.ContextLenders.Call
import SeLe4n.Kernel.ContextLenders.Fault
import SeLe4n.Kernel.ContextLenders.Notification
import SeLe4n.Kernel.ContextLenders.Cancel
import SeLe4n.Kernel.ContextLenders.Receive
import SeLe4n.Kernel.ContextLenders.Reply
import SeLe4n.Kernel.ContextLenders.Dispatch
import SeLe4n.Kernel.ContextLenders.ReplyRecv
import SeLe4n.Kernel.ContextLenders.Capability
import SeLe4n.Kernel.ContextLenders.SyscallDispatch
import SeLe4n.Kernel.ContextLenders.CapabilityOnly
import SeLe4n.Kernel.ContextLenders.CapabilityDispatch
import SeLe4n.Kernel.ContextLenders.SyscallEntry
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Dispatch
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Entry
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.YieldLinkedNotResident
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.CurrentNotResidentElsewhere
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.EntryContextMatches
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.RemoteSave
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.SavedRegisters
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.BlockedNotResident
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.SyscallReadiness
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.ResidentsHaveTcbs
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.SavedRegistersFrame
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.SavedRegistersFinalise
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.SavedRegistersCapabilityDispatch
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.SavedRegistersSendNotification
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.SavedRegistersCallReply
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.SavedRegistersDispatch
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.OffCoreContextMatches
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.TimerContextMatches
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.ExecutingBankFrame
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.ExecutingBankDispatch
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.ExecutingContextMatches
-- WS-SM SM5.I: the per-core invariant suite theorem inventory — a 39-entry typed
-- inventory (3 categories: structural / preservation / suite) with the `pcist!`
-- compile-time identifier-validation macro + per-category count witnesses +
-- partition-sum + kernel-sound Nodup-on-identifiers/descriptions; mirrors the
-- SM5.E `PerCoreIdleInventory`.  A renamed/removed SM5.I theorem fails this
-- module's elaboration.
import SeLe4n.Kernel.Scheduler.Invariant.PerCoreInvariantSuiteInventory
-- WS-SM SM4.D: cross-subsystem per-core invariant migration (plan §5.4).
-- The capstone `CrossSubsystemPerCore` transitively imports the four
-- per-subsystem per-core slices: `IPC.Invariant.PerCore` (the twelve
-- IPC↔scheduler coherence predicates lifted to `(c : CoreId)` forms +
-- the genuine `∀ c` SMP aggregates), `Capability.Invariant.PerCore`
-- (`cleanupNoStaleSchedRef` SMP "no stale ref on any core"),
-- `Architecture.InvariantPerCore` (`registerDecodeConsistent` per-core),
-- and `InformationFlow.ProjectionPerCore` (the six scheduler-reading IF-M1
-- projections + `projectStateOnCore` + per-core observability frame
-- lemmas).  It exports `crossSubsystemInvariant_perCore` (the per-core
-- master invariant) and `crossSubsystemSchedulerContract_perCore` (the
-- SM4.D capstone bundle), with boot-core bridges to the live single-core
-- surface.  Reachability: staged at SM4.D; SM5's per-core scheduler is
-- the first runtime exerciser (which will move them production-reached).
import SeLe4n.Kernel.CrossSubsystemPerCore
-- WS-SM SM4.D audit-pass-2: per-operation cross-subsystem SMP-preservation.
-- Connects the per-core / ∀c SMP invariant predicates to the kernel's
-- transitions: `…_holds_if_idle` idle-discharge lemmas, the generic
-- single-core→SMP lifters, and 11 concrete per-operation preservation theorems
-- (8 IPC ops → `ipcSchedulerContractPredicates_smp`, 2 architecture ops →
-- `registerDecodeConsistent_smp`, `timerTick` → schedContext↔run-queue),
-- each reusing the existing single-core preservation verbatim.  SM5's
-- per-core scheduler is the first runtime exerciser.
import SeLe4n.Kernel.CrossSubsystemPerCorePreservation
-- WS-SM SM4.D audit-pass-3: the one Platform-layer scheduler-reader found by
-- the exhaustive audit — `registerContextStableCheck` (RPi5 runtime contract)
-- — lifted to the per-core `registerContextStableCheckOnCore` + boot-core
-- bridge + idle/default witnesses.  Platform/RPi5 is adjacent to SM4.D's six
-- subsystems; this completes the "every SchedulerState-reading def has a
-- per-core form" coverage.  SM5's per-core platform bring-up consumes it.
import SeLe4n.Platform.RPi5.RuntimeContractPerCore
-- WS-SM SM5.A: per-core `chooseThread` (plan
-- WS-SM SM5 §3.1, §5).  The selection function
-- `chooseThreadOnCore` itself is production-reached (the legacy
-- `chooseThread` delegates to it, SM5.A.5); this module collects the
-- forward-looking SM5.A theorems: the `LockKey.runQueue` arm + the cross-domain
-- `LockKey` (object-lock ⊕ run-queue, plan §4.4 order) + the complete
-- two-domain `chooseThreadOnCoreLockSet` (SM5.A.2), the per-core-independence frame +
-- corollaries (SM5.A.3), idle-fallback completeness
-- (`chooseThreadOnCore_ok_of_runnableTCBs` / `_none_no_eligible` /
-- `_some_of_eligible`, SM5.A.4), selection soundness
-- (`chooseThreadOnCore_some_mem_runQueueOnCore`, SM5.A.6), and the
-- decidability witnesses (SM5.A.7).  Reachability: staged at SM5.A; SM5.B's
-- per-core `switchToThread` (which dispatches the chosen thread) is the
-- first runtime exerciser (which will move it production-reached).
import SeLe4n.Kernel.Scheduler.Operations.PerCoreChooseThread
-- WS-SM SM5.B: per-core `switchToThread` (plan
-- WS-SM SM5 §3.2, §5).  The context-switch transition
-- `switchToThreadOnCore` itself (with `preemptCurrentOnCore` / the
-- `affinityAdmitsCore` gate) is in production `Scheduler.Operations.Selection`;
-- this module collects the forward-looking SM5.B theorems: the cross-domain
-- `switchToThreadOnCoreLockSet` (object-store + run-queue write locks, plan
-- §4.4 order; SM5.B.2), the switch-semantics theorems
-- (`switchToThreadOnCore_sets_current` SM5.B.1, `_preempts_previous` SM5.B.3,
-- `_rejects_remote` SM5.B.4, `_runQueueOnCore_excludes_current` SM5.B.5), the
-- cross-core-independence frame (`_independent_of_other_core`, SM5.B.6), and
-- the totality + decidability witnesses (SM5.B.8).  Reachability: staged at
-- SM5.B; SM5.C's cross-core wake / SGI dispatch loop is the first runtime
-- exerciser (wiring `switchToThreadOnCore` + the runtime `withLockSet`
-- acquisition over `switchToThreadOnCoreLockSet`).
import SeLe4n.Kernel.Scheduler.Operations.PerCoreSwitchToThread
-- WS-SM SM5.C: cross-core wake via SGI (WS-SM SM5
-- §3.3, §4.4, §5).  The wake transitions (`enqueueRunnableOnCore`,
-- `determineTargetCore`, `wakeThread`, `handleRescheduleSgiOnCore`,
-- `setThreadCpuAffinity`) are production defs in `Scheduler.Operations.Selection`;
-- this module collects the forward-looking SM5.C theorems: the wake / SGI-handler
-- cross-domain lock-sets (SM5.C.3), the boot-default `determineTargetCore` routing
-- (SM5.C.9), the `enqueueRunnableOnCore` preservation/membership/make-ready/frame
-- lemmas (SM5.C.1), the wake-semantics theorems (`wakeThread_emits_sgi_if_remote`
-- SM5.C.4, `wakeThread_target_runQueue_contains` SM5.C.10, `wakeThread_lossless`
-- SM5.C.6), the SGI-handler theorems (SM5.C.5), the SGI delivery latency bound
-- (SM5.C.11), and the `setThreadCpuAffinity` characterisations (SM5.C.8).
-- Reachability: staged at SM5.C; SM5.D's per-core timer tick (whose cross-core
-- CBS-replenish wake calls `wakeThread`) is the first runtime exerciser.
import SeLe4n.Kernel.Scheduler.Operations.PerCoreWake
-- WS-SM SM5.C: the cross-core-wake theorem inventory (83-entry typed
-- aggregator with `ccwt!` compile-time identifier validation + per-category
-- counts + partition-sum + Nodup witnesses), mirroring the per-object-lock /
-- lock-set / deadlock / serializability inventories.  A renamed / removed SM5.C
-- theorem fails the inventory's elaboration here.
import SeLe4n.Kernel.Scheduler.Operations.CrossCoreWakeInventory
-- WS-SM SM5.D: the per-core timer-tick theorem surface — the SM5.D.3 cross-domain
-- lock-set (`timerTickOnCoreLockSet` over the `LockKey` extended with the
-- replenish-queue domain) + WCRT bound, SM5.D.6 domain rotation, SM5.D.4 CBS
-- replenishment + cross-core wake (`cbsReplenish_can_wake_remote_core`), SM5.D.5
-- budget tick + the IPC-timeout objects-`invExt` preservation chain, and the
-- SM5.D.2 `timerTickOnCore` headlines (advances-per-core / preempts-local /
-- clears-lastTimeoutErrors / preserves-currentThreadInActiveDomainOnCore) +
-- objects-`invExt` preservation + SM5.D.8 decidability (domain rotation is the
-- separate atomic `scheduleDomainOnCore`, not the budget-only tick).  The
-- production transitions are in `Scheduler.Operations.Core`; SM5.I's per-core
-- scheduler-tick driver is the first runtime exerciser.
import SeLe4n.Kernel.Scheduler.Operations.PerCoreTimerTick
-- WS-SM SM5.I: the verified per-core run-loop step (`perCoreTimerTickStep`) the
-- per-core timer-tick kernel entry drives — a pure decision core over the verified
-- `timerTickOnCore` transition (fail-closed reductions + objects-`invExt` /
-- current-thread-validity preservation), the SM5.F pattern's verified core.
import SeLe4n.Kernel.Scheduler.Operations.PerCoreRunLoop
-- WS-SM SM5.D.1 / SM5.I: the per-core timer-tick kernel entry seam
-- (`@[export lean_per_core_timer_tick]`) the Rust per-core CNTP ISR
-- (`timer::per_core_timer_tick_isr`) resolves against.  SM5.I rewires it from the
-- SM5.D `pure ()` placeholder into the live driver: atomically run
-- `perCoreTimerTickStep` against the kernel state, then fire the cross-core SGIs.
import SeLe4n.Kernel.PerCoreTimerEntry
-- WS-SM SM5.D: the 101-entry per-core-timer theorem inventory (7 categories:
-- lockSet/domain/replenish/budget/tick/preservation/decidability) with the `pctt!`
-- compile-time identifier-validation macro + per-category count + partition-sum +
-- Nodup witnesses; mirrors `CrossCoreWakeInventory`.  A renamed/removed SM5.D theorem fails
-- this module's elaboration.
import SeLe4n.Kernel.Scheduler.Operations.PerCoreTimerInventory
-- WS-SM SM5.E: the per-core idle-thread theorem surface — SM5.E.5
-- `idleThread_priority_zero` + field lemmas, the SM5.E.3 `storeIdleThreadOnCore`
-- store primitive (frames / `invExt` + runnable-are-TCBs preservation; the idle
-- thread is on no run queue, seL4's posture), the SM5.E.6 keystone
-- `scheduleEffectiveOnCore_current_isSome` (a scheduling point always leaves a
-- current thread when the idle thread is dispatchable, discharged on the
-- production boot state), and the SM5.E.4 `idleThread_core_locality`
-- (affinity-based + frame companion).  The idle *TCB* and its identities live in
-- `Kernel/Scheduler/IdleThread.lean` and the store primitive
-- `storeIdleThreadOnCore` in the production module
-- `Kernel/Scheduler/Operations/IdleStore.lean` (v0.35.68: it is what the
-- boot runs), which this module consumes; SM5.I's per-core dispatch loop is
-- the first runtime exerciser.
import SeLe4n.Kernel.Scheduler.Operations.PerCoreIdle
-- WS-SM SM5.E: the per-core idle-aware dispatcher (`scheduleOrIdleOnCore`, the
-- SM5.I dispatch-loop seed) establishment theorems — the headline
-- `scheduleOrIdleOnCore_runs_idle` (idle is dispatched in a production transition
-- when nothing else is runnable) + the soundness surface (currentThreadValid /
-- queueCurrentConsistent / objects-invExt / runQueueWellFormed), composing the
-- SM5.D `scheduleEffectiveOnCore` establishment surface with the idle-dispatch
-- case.  The production defs (`idleDispatchableOnCore` / `dispatchIdleOnCore` /
-- `scheduleOrIdleOnCore`) live in `Scheduler.Operations.Core`.
import SeLe4n.Kernel.Scheduler.Operations.PerCoreDispatch
-- WS-SM SM5.E: the per-core-idle theorem inventory (categories field / store /
-- preservation / lockSet / noStall / locality / dispatch) with the `pcit!`
-- compile-time identifier-validation macro + per-category count + partition-sum +
-- Nodup witnesses; mirrors `PerCoreTimerInventory`.  A renamed/removed SM5.E
-- theorem fails this module's elaboration.
import SeLe4n.Kernel.Scheduler.Operations.PerCoreIdleInventory
-- WS-SM SM5.F: the per-core priority-inheritance theorem surface — SM5.F.1
-- `computeMaxWaiterPriorityOnCore` (per-core waiter slice) + the per-core ≤ global
-- decomposition, SM5.F.2 `updatePipBoostOnCore` (per-core bucket migration) +
-- `pipBoostWithWake` cross-core PIP wake (emits `.reschedule` iff remote + material),
-- SM5.F.3 `pipBoost_perCore_consistent`, SM5.F.4 `propagatePipChainCrossCore`
-- (donation chain across cores), SM5.F.5/.6 `restoreToReadyOnCore` /
-- `restoreToReadyWithWake` (per-core resume PIP recompute + cross-core resume wake),
-- SM5.F.7 `blockingGraphOnCore_consistent` + SM5.F.8 `blockingAcyclic_perCore`, and
-- SM5.F.9 `priorityInheritance_perCore_witness`.  The per-core PIP *transition* defs
-- (`computeMaxWaiterPriorityOnCore` / `updatePipBoostOnCore` / `pipBoostWithWake` /
-- `propagatePipChainCrossCore` in `Scheduler.PriorityInheritance.*`, `restoreToReadyOnCore`
-- / `restoreToReadyWithWake` in `Lifecycle.Suspend`) are production-reached; SM5.I's
-- runtime dispatch (wiring `pipBoostWithWake` / `restoreToReadyWithWake` into the live
-- donation / timeout / resume paths) is the first runtime exerciser.
-- WS-SM SM5.F: the per-core-PIP theorem inventory (categories compute / updateBoost /
-- consistent / wake / chain / resume / blockingGraph / witness) with the `ppit!`
-- compile-time identifier-validation macro + per-category count + partition-sum +
-- Nodup witnesses; mirrors `PerCoreIdleInventory`.  A renamed/removed SM5.F theorem
-- fails this module's elaboration.
import SeLe4n.Kernel.Scheduler.PriorityInheritance.PerCoreInventory
-- WS-SM SM5.G: the per-core domain-scheduling theorem surface — SM5.G.2
-- `advanceDomainOnCore` (pure per-core domain rotation) + frame lemmas + single-step
-- index/domain/time formulas + the `advanceDomainOnCoreN` iteration and cyclic
-- theorem `advanceDomainOnCore_cyclic`, SM5.G.2 bridge
-- `switchDomainOnCore_activeDomain_eq_advanceDomainOnCore` (the production switch's
-- domain effect IS this rotation), SM5.G.3 `activeDomainOnCore_isInDomainSchedule`
-- establishment / SMP preservation / the plan §3.7 Theorem 3.7.1 membership form,
-- SM5.G.4 `chooseThreadOnCore_respects_activeDomain`, and SM5.G.5 cross-core domain
-- independence + the `advanceDomainOnCoreLockSet` footprint.  `advanceDomainOnCore`
-- is forward-looking (the live tick path rotates via `scheduleDomainOnCore` →
-- `switchDomainOnCore`); SM5.I's per-core run loop is the first runtime exerciser.
import SeLe4n.Kernel.Scheduler.Operations.PerCoreDomain
-- WS-SM SM5.G: the per-core-domain theorem inventory (categories rotation / cyclic /
-- bridge / domainSchedule / respects / independence) with the `pcdt!` compile-time
-- identifier-validation macro + per-category count + partition-sum + Nodup witnesses;
-- mirrors `PerCoreIdleInventory`.  A renamed/removed SM5.G theorem fails this
-- module's elaboration.
import SeLe4n.Kernel.Scheduler.Operations.PerCoreDomainInventory
-- WS-SM SM5.H: per-core CBS (Constant Bandwidth Server) theorem surface — SM5.H.2
-- `replenishOnCore` (the per-core CBS replenishment-scheduling primitive) + frames,
-- SM5.H.3 / SM5.H.6 / SM5.H.5 `replenishOnCore` validity / pipeline-order / affinity
-- preservation, SM5.H.4 `migrateSchedContextReplenishment` (SchedContext replenishment
-- migration on affinity change) + `setThreadCpuAffinityWithMigration` + the headline
-- restoration `schedContextMigration_consistent`, SM5.H.5 the plan §3.8 Theorem 3.8.1
-- affinity invariant `replenishQueueAffinityConsistentOnCore`, and SM5.H.7 the aggregate
-- `perCoreCbsInvariant` + CBS budget-bound accounting.  `replenishOnCore` / the migration
-- are forward-looking (the live per-core CBS path is the SM5.D `timerTickOnCore`; the
-- affinity-migration `tcbSetAffinity` syscall is SM5.I+); SM5.I's per-core run loop is the
-- first runtime exerciser.
import SeLe4n.Kernel.Scheduler.Operations.PerCoreCbs
-- WS-SM SM5.H: the per-core-CBS theorem inventory (categories predicate / replenish /
-- preservation / migration / affinityWrite / consistency / budget) with the `pccbst!`
-- compile-time identifier-validation macro + per-category count + partition-sum + Nodup
-- witnesses; mirrors `PerCoreDomainInventory`.  A renamed/removed SM5.H theorem fails this
-- module's elaboration.
import SeLe4n.Kernel.Scheduler.Operations.PerCoreCbsInventory
-- WS-SM SM5.I: the live per-core timer tick preserves `perCoreCbsInvariant` —
-- `timerTickOnCore_preserves_replenishQueueValidOnCore` (validity, unconditional),
-- `timerTickOnCore_preserves_replenishmentPipelineOrderOnCore` (pipeline-order,
-- unconditional since WS-ZA ZA6.4), the full `timerTickOnCore_machine_timer_eq` machine chain (the
-- tick never advances the global timer).  The SM5.I per-core run loop is the
-- runtime exerciser.
import SeLe4n.Kernel.Scheduler.Operations.PerCoreTickCbsPreservation
-- WS-SM SM5.I (affinity discharge): the live per-core timer tick preserves
-- replenish-queue affinity-consistency.  Strengthens the perCoreCbsInvariant
-- aggregate (timerTickOnCore_preserves_perCoreCbsInvariant_discharged) — every phase
-- proven: the carried entries via the prepared/budget/schedule frames, the
-- exhausting tick's new entry from currentBoundHomedOnCore (WS-ZA ZA6.3).
import SeLe4n.Kernel.Scheduler.Operations.PerCoreTickCbsAffinity
-- WS-SM SM5.J: WCRT under fine locks (WS-SM SM5 §3.9,
-- §5 SM5.J).  Bounds the per-core scheduler operations' worst-case response time
-- under per-object RW fine locks, extending the R5 domain-rotation / band-exhaustion
-- `wcrtBound` with the SMP lock-contention dimension: SM5.J.1 `WCRT_lockSet` (the
-- §3.9 `max-lock-set-size · (coreCount−1) · WCRT_per_lock` cost), SM5.J.2 the plan
-- §3.9 Theorem 3.9.1 `wcrt_bound_rpi5_smp` (RPi5 `coreCount = 4 ⟹ × 3`) + the
-- combined `WCRT_smp` (+ the v0.31.64 completion: the execution-sensitive bridge
-- `kernelWait_le_WCRT_lockSet_of_length_eq`, the config-free `wcrt_bound_smp`, the
-- cycle-commensurate `WCRT_smp_cycles`, and `WCRT_lockSet_mode_independent`),
-- SM5.J.3 the per-operation bounds (chooseThread / switch / wake / timerTick /
-- replenish + advanceDomain / SGI handler / complete tick), and SM5.J.4
-- no-thread-starves-under-SMP liveness — the genuine 3-way `no_starvation_under_smp`
-- capstone: `schedulerNoStall_smp` ∀-core non-stall (discharged on the boot
-- state by `bootFromPlatformCheckedWithIdleThreads_idleDispatchableOnCore`), the eventually-scheduled
-- keystone `thread_eventually_scheduled_onCore` (via the production per-core R5
-- generalisation `Liveness.bounded_scheduling_latency_exists_onCore`), and
-- `boundedKernelWait_smp` no-unbounded-inversion.  The per-core op footprints are
-- production-reached; SM5.I's live per-core run loop is the runtime exerciser that
-- acquires them under `withLockSet`.
import SeLe4n.Kernel.Scheduler.Operations.PerCoreWcrt
-- WS-SM SM5.J: the WCRT-under-fine-locks theorem inventory — a 42-entry typed
-- inventory (5 categories: lockSetWcrt / rpi5Bound / perOp / executionBridge /
-- liveness) with the `pcwt!` compile-time identifier-validation macro +
-- per-category count witnesses + partition-sum + kernel-sound
-- Nodup-on-identifiers/descriptions; mirrors the SM5.G `PerCoreDomainInventory`.
-- A renamed/removed SM5.J theorem fails this module's elaboration.
import SeLe4n.Kernel.Scheduler.Operations.PerCoreWcrtInventory
-- WS-SM SM6.A: cross-core endpoint call — the `endpointCallOnCore` transition
-- (the single-core `endpointCall` rendezvous lifted to an explicit executing
-- core, routing the receiver wake through the SM5.C cross-core `wakeThread` and
-- blocking the caller via the per-core `removeRunnableOnCore`), the
-- `lockSet_endpointCallWithCaps` footprint, the path-reduction lemmas, and the
-- SM6.A theorems: lock-set correctness (.2/.8), donation-chain extension (.5),
-- 2PL atomicity (.9), the cross-core wake SGI emission (Thm 3.2.1, .3), per-core
-- caller blocking (.4), and reply-state allocation (.6).  Staged until the SM5.I
-- FFI seam wires `endpointCallOnCore` into the live syscall dispatch under the
-- `withLockSet` acquisition over `lockSet_endpointCall`.
import SeLe4n.Kernel.IPC.CrossCore.EndpointCall
-- WS-SM SM6.A.7: the cross-core endpoint-call non-interference slice —
-- `endpointCallOnCore_call_path_NI` (a high-principal cross-core call is
-- invisible to a low observer), composed from the new per-core scheduler-step
-- projection-preservation lemmas (`enqueueRunnableOnCore_preserves_projection` /
-- `removeRunnableOnCore_preserves_projection` / `wakeThread_preserves_projection`).
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallNI
-- WS-SM SM6.A.7: per-core / ∀-core non-interference — `endpointCallOnCore_call_path_NI_smp`
-- (a high cross-core call is `lowEquivalent_smp` pre/post: invisible to a low
-- observer on *every* core, not just the boot core), built on a machine-register
-- frame family for the object steps + per-core run-queue/current projection
-- lemmas (the high wake/deschedule edits are observer-filtered).
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallNiPerCore
-- WS-SM SM6.A.1: cross-core endpoint-call IPC invariant preservation —
-- `endpointCallOnCore` preserves `objects.invExt` and the `ipcInvariant`
-- notification well-formedness, via the wake keystone
-- (`enqueueRunnableOnCore_objectsAgreeOffRunLinks_of_ready`: the receiver wake's
-- `ipcState := .ready` write is a no-op on the already-ready rendezvous
-- receiver, and its other writes are run-queue links) composed with the
-- single-core per-step preservation lemmas.
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallInvariant
-- WS-SM SM6.A: cross-core endpoint call — WithCaps + donation + live FFI seam.
-- `endpointCallWithCapsOnCore` (cross-core endpointCallWithCaps), the full
-- `endpointCallCrossCoreDispatch` (.call semantics across cores: WithCaps +
-- applyCallDonation passive-server SchedContext donation + PIP propagation,
-- surfacing the SGI), and the reference `endpointCallCrossCoreEntry` BaseIO driver
-- (read currentCoreId, commit via modifyGetKernelState, fire the surfaced SGI via
-- emitWakeSgi).  The former 2-arg `@[export lean_endpoint_call_cross_core]` C seam
-- was removed (PR #820 review #4 — empty-context footgun); the live cross-core
-- `.call` is the full-context `syscallDispatchCrossCoreEntry` in
-- `SyscallDispatchEntry` (now production).  The pure dispatch ops the driver layers
-- over (`endpointCallWithCapsOnCore`, `endpointCallCrossCoreDispatch`, and the
-- info-flow-checked `endpointCallCrossCoreDispatchChecked`) live below the API
-- layer in `EndpointCallDispatch` and back the live `.call` arm.
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallDispatch
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallEntry
-- WS-SM SM6.B: the cross-core notification transitions `NotificationSignal` /
-- `NotificationInvariant` are now **production** (reached from `API` via the live
-- bound-aware `.notificationSignal` dispatch), and the bound-notification stack
-- (`Operations.NotificationBind`, `CrossCore.NotificationBind{,Dispatch}`) is
-- production too — so they are *not* listed here.  Only the non-interference
-- proof module remains staged:
-- WS-SM SM6.B.7: cross-core notification non-interference —
-- `notificationSignalOnCore_signal_path_NI{,_smp}` (signal) and
-- `notificationWaitOnCore_block_path_NI{,_smp}` (wait), boot-core `projectState`
-- + per-core / ∀-core `lowEquivalent_smp` (invisible on *every* core), built on
-- the per-core `storeObject` / `storeTcbIpcState` projection lemmas composed with
-- the SM6.A per-core wake/store/deschedule projection family.
import SeLe4n.Kernel.IPC.CrossCore.NotificationSignalNI
-- WS-SM SM6.C: the cross-core reply transitions `EndpointReply` /
-- `EndpointReplyInvariant` / `EndpointReplyDispatch` are now **production**
-- (reached from `API` via the live `.reply` / `.replyRecv` cross-core dispatch),
-- so they are *not* listed here.  Only the non-interference proof module remains
-- staged:
-- WS-SM SM6.C.8: cross-core reply non-interference —
-- `endpointReplyOnCore_reply_path_NI{,_smp}`, boot-core `projectState` + per-core
-- / ∀-core `lowEquivalent_smp` (a high reply waking a high caller is invisible on
-- *every* core), built on the SM6.A per-core wake/store projection family.
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyNI
-- WS-SM SM6.E: cross-core cancellation non-interference —
-- `descheduleThread_cancellation_NI{,_smp}` +
-- `cancelIpcBlockingOnCore_{,ready_}cancellation_NI{,_smp}` +
-- the ∀-core replenish-queue / migration projection frames.  Every SM6.E-new state
-- effect (placement deschedule, exact link-core purge, replenishment
-- migration) is discharged substantively; the composites consume the
-- single-core teardown/return projection obligations, which the suspend's
-- step-stated theorem (`suspendThreadOnCore_preserves_projection`) discharges.
import SeLe4n.Kernel.IPC.CrossCore.CancellationNI
-- WS-RR RR2.6 / RR2.11: the two live cross-core dispatch chains preserve
-- `ipcInvariantFull` — `endpointCallCrossCoreDispatch` (WithCaps → SchedContext
-- donation → priority-inheritance walk) and `endpointReplyCrossCoreDispatch`
-- (delivery → donation return → PIP reversion).  Also carries the chain walk's
-- own bundle theorem (`propagatePipChainCrossCore_preserves_ipcInvariantFull`),
-- which nothing had before, and the per-core donation return's.  Staged with the
-- cross-core call/reply invariant surfaces it composes.
import SeLe4n.Kernel.IPC.CrossCore.DispatchInvariant
import SeLe4n.Kernel.IPC.Invariant.DispatchPayoff
-- WS-SX SX4: a busy reply's holder cancel keeps `ipcInvariantFull` and leaves
-- the reply free, so the receive's reply resolution refuses nothing after the
-- cancel it commits first.  Staged with the run-queue readiness facts it reads.
import SeLe4n.Kernel.IPC.Invariant.ReplyHolderCancelBundle
-- WS-RR RR3.13/RR3.14: the pre-state side of the de-threaded IPC bundle family
-- -- `ipcReachable` (the state-shaped preconditions, with the boot state proved
-- to satisfy them so the bundle is inhabited rather than vacuous) plus the
-- derivations that turn the running-caller and queue-tail preconditions from
-- assumptions into consequences of `ipcInvariantFull` itself.  Consumed since
-- RR3.23-25 by the staged payoff tier in `IPC.Invariant.DispatchPayoff`
-- (imported above -- each quiescence pack's `reachable` field); still nothing
-- *production* imports it: `API.lean`'s production payoff takes its invariant
-- hypotheses directly rather than through the pack.
import SeLe4n.Kernel.IPC.Invariant.Reachability
-- WS-ZA ZA5.4 part 23: a final delete's finalisation (`finaliseFinalObject`:
-- seL4's `cancelAllIPC`, `unbindMaybeNotification`, `cancelAllSignals`) keeps
-- `ipcReachable`, and is invisible to an observer who sees neither the object
-- nor any thread waiting on it or bound to it.  Staged with `Reachability`.
import SeLe4n.Kernel.IPC.Invariant.CancelAllReachability
import SeLe4n.Kernel.InformationFlow.Invariant.FinaliseProjection
-- WS-ZA ZA5.4 part 25 (restated by ZA6.34): a finalised thread's reply-waiter
-- walk orphans every caller waiting on it (`finaliseThreadOrphanWaiters_endsAll`).
import SeLe4n.Kernel.IPC.Invariant.FinaliseWaiterCompletion
-- WS-ZA ZA5.4 part 34: the thread finalisation's pre-state admission carries to
-- every state a later step runs on (`finaliseThreadCancel_carries`), so
-- `finaliseThread_quiesces` reads it once, on the pre-state.
import SeLe4n.Kernel.IPC.Invariant.FinaliseAdmissionCarried
import SeLe4n.Kernel.IPC.Invariant.FinaliseRetirable
-- WS-ZA ZA5.4 part 29: the reachable state rides the whole delete chain with
-- the bundle the delete carries (`reachableDeleteBundle`): the slot delete, the
-- teardown, the finalisation, the retire, the set-space copy and the loops.
import SeLe4n.Kernel.IPC.Invariant.DeleteReachability
-- WS-SX SX53.3 part 2: the delete loop's restarts end: every stopped run of
-- the delete loop commits a state below the one it was handed, in a
-- well-founded order (`deleteMeasureLt`), over the finalisation's frame
-- (`IPC.Invariant.FinalisedThreadsKept`).  Staged with the reachable-delete
-- bundle its carrier reads.
import SeLe4n.Kernel.Capability.Invariant.Preservation.DeleteProgress
-- WS-SM SM8.A: the per-core observable state — the SMP information-flow
-- observer `(c, L)` (plan Definition 3.1.1) and the state it observes
-- (`ObservableState.onCore`, Definition 3.2.1), layered on the SM4.D
-- per-core projections.  Supplies the shared/per-core field partition with
-- its totality tripwire (`ObservableState.ext_fragments`), the decidable
-- slice + its strictness witnesses, the boot-core-free read-set
-- characterisation `onCore_perCore_independence` (the cross-core frames the
-- SM8.B non-interference proofs consume), and clearance monotonicity
-- `onCore_label_monotone`.  Reachability: staged at SM8.A; SM8.B's
-- `crossCoreNonInterference` is the first consumer.
import SeLe4n.Kernel.InformationFlow.ObservableStatePerCore
-- WS-SM SM8.B: per-core non-interference — `crossCoreNonInterference` (plan
-- Theorem 3.3.1), `nonInterference_perCore` (the single-core NI surface
-- generalised to every core), the thirty-five per-operation lifts with their
-- boot-core confinement lemmas *derived* rather than assumed (which discharges
-- the SM4.C / SM4.D `hOtherIdle` obligation for those operations),
-- `niStepCoverage_perCore`, non-interference under the SM3 two-phase-locking
-- bracket, and `crossCoreLeakage_bounded`.  Reachability: staged at SM8.B;
-- SM8.C's per-core declassification audit is the next consumer.
import SeLe4n.Kernel.InformationFlow.NonInterferencePerCore
-- WS-ZA ZA6.30: the per-core scheduler steps inside the non-interference step
-- relation — the tick, the release drain, the exhausting and yield charges,
-- `yieldOnCore`, the consumed-time activation, `seL4_SchedContext_YieldTo`, the
-- reschedule SGI, the reschedule entry, the secondary-core entry and the
-- residency settle (`PerCoreNonInterferenceStep`, `niStepCoverage_perCore_count`).
import SeLe4n.Kernel.InformationFlow.PerCoreSchedulerNonInterference
-- WS-SX SX52: the per-core priority operations under the projection, their
-- reschedule discharged from the hidden scheduling point it reads.
import SeLe4n.Kernel.InformationFlow.PriorityNonInterference
-- WS-SX SX52: the notification bind and unbind arms under the projection.
import SeLe4n.Kernel.InformationFlow.NotificationBindNonInterference
-- WS-SX SX52: seven dispatch arms with no projection theorem, over their step.
import SeLe4n.Kernel.InformationFlow.CapabilityArmNonInterference
-- WS-SX SX52: dispatch arms lifted from an inner or pre-SMP operation's
-- projection theorem to the operation the arm calls.
import SeLe4n.Kernel.InformationFlow.OperationLiftNonInterference
-- WS-SX SX52: the suspend and the restart, over the operations the
-- `.tcbSuspend` and `.tcbResume` arms call.
import SeLe4n.Kernel.InformationFlow.SuspendResumeNonInterference
-- WS-SX SX52: the finalising delete, the step the `.cspaceDelete`, `.cspaceRevoke`
-- and `.tcbSetSpace` arms run, over its operation.
import SeLe4n.Kernel.InformationFlow.FinalisingDeleteNonInterference
-- WS-SX SX52: the receive arm (the busy reply's cancel, then seL4-MCS
-- `receiveIPC`), over its operation.
import SeLe4n.Kernel.InformationFlow.ReceiveNonInterference
-- WS-SX SX52: the call arm (the checked cross-core call, then the woken
-- receiver's staged delivery), over its operation.
import SeLe4n.Kernel.InformationFlow.CallNonInterference
-- WS-SX SX52: the reply arm (the checked reply transfer: the fault reply, or
-- the cross-core reply with its donation return, inheritance revert and
-- capability transfer), over its operation.
import SeLe4n.Kernel.InformationFlow.ReplyNonInterference
-- WS-SX SX52: the declassify, audit-drain, context-consumed, context-unbind and
-- frame-map arms, over their operations.
import SeLe4n.Kernel.InformationFlow.ArmOperationNonInterference
-- WS-SX SX52: the retype arm (the window, carve by carve) and the send arm
-- (the checked cross-core send, the stash clear and the staged delivery),
-- over their operations.
import SeLe4n.Kernel.InformationFlow.RetypeNonInterference
import SeLe4n.Kernel.InformationFlow.SendNonInterference
-- WS-SX SX52: the reply-receive arm (the reply step, the receive leg, the
-- post-receive donation and the priority hand-off), over its operation.
import SeLe4n.Kernel.InformationFlow.ReplyRecvNonInterference
-- WS-SX SX9.1: two runs, one write: the pair lemmas for the notification
-- lend's five writes (`rewriteObject_lowEquivalent_pair` and its siblings).
import SeLe4n.Kernel.InformationFlow.LowEquivalencePairs
import SeLe4n.Kernel.InformationFlow.NotificationLendTwoRun
-- WS-SM SM8.B: the SMP enforcement boundary (`enforcementBoundaryPerCore`, the
-- canonical 38 entries plus the 2PL bracket) with its completeness witness, the
-- seven-entry accepted covert-channel inventory as data (CC-1 … CC-7, each
-- carrying the theorem that fixes its model-visible status), the per-core
-- endpoint-policy restriction, and the bridge from the release-grade
-- single-core dispatch non-interference witnesses to the per-core statement.
import SeLe4n.Kernel.InformationFlow.CovertChannelPerCore
-- WS-SM SM8.B: non-interference at the transitions that genuinely write a
-- *remote* core.  `NonInterferencePerCore`'s thirty-five lifts are all confined
-- to the boot core, so `crossCoreNonInterference`'s interesting direction had no
-- instantiation at a real cross-core transition; this module supplies nineteen, over
-- pre-state-computed write sets (`observableSlotsConfinedToCores`, including the
-- two-element set an endpoint call needs) and a reusable home-core frame layer.
-- Strictly stronger than the SM6 per-core NI results on the per-core half: those
-- require the woken thread to be non-observable, these hold for a fully visible
-- one.  Reachability: staged at SM8.B; SM8.C is the next consumer.
import SeLe4n.Kernel.InformationFlow.NonInterferenceCrossCore
-- WS-SM SM8.C: the per-core declassification audit.  The one path allowed to
-- move information *down* the lattice, made SMP-faithful: the audited producer
-- `declassifyStoreOnCore` (the pre-SM8.C `DeclassificationEvent` had no writer
-- at all), the attributed entry point `declassifyStoreFromCore` (source domain
-- read off the executing core's running subject, not accepted from the caller),
-- the per-core audit views with their exact partition, cross-core chains with a
-- decidable laundering detector, `authorizationBasis_perCore`, and the eight
-- cross-core declassification rules as data with dependently-typed evidence.
-- Reachability: staged at SM8.C; SM8.D / SM8.E closure is the next consumer.
import SeLe4n.Kernel.InformationFlow.DeclassificationPerCore
-- WS-SM SM8.D: information flow under fine locks.  What an observer, and what
-- an integrity policy, can learn from the per-object lock words the SM3
-- two-phase-locking bracket writes.  `KernelObject.eraseLock` and the factoring
-- `projectKernelObject_setLock` (the observer's view is a function of an
-- object's lock-*erased* content, so no part of any observer's view on any core
-- reads the field); `lockWritesOnly` and its acquire / release / fold / bracket
-- instances; reader multiplicity and writer exclusion unobservable, at the
-- SM2.C reachable witnesses; the CC-5 timing channel bounded
-- (`lockContention_delay_bounded` composing the SM2.C wait-depth and
-- admission-step bounds, then an alphabet and a trace capacity in the shape
-- SM8.B.9 gave CC-1); Biba integrity under per-core locks in both integrity
-- directions; and the secure-information-flow witness for a 2PL-bracketed live
-- syscall entry, with the fail-closed statement sharpened to `lockWritesOnly`.
-- Reachability: staged at SM8.D; SM3.C.9's `withLockSet` migration at the
-- `@[export]` bodies is the runtime exerciser, SM8.E the next consumer.
import SeLe4n.Kernel.InformationFlow.FineLockFlow
import SeLe4n.Kernel.IPC.Invariant.FaultPreservation
import SeLe4n.Kernel.InformationFlow.FaultFlow
import SeLe4n.Kernel.QueueLabels.Stage
import SeLe4n.Kernel.QueueLabels.NotificationLinks
import SeLe4n.Kernel.QueueLabels.Ipc
import SeLe4n.Kernel.QueueLabels.Fault
import SeLe4n.Kernel.QueueLabels.IpcReply
import SeLe4n.Kernel.QueueLabels.IpcReplyRecv
import SeLe4n.Kernel.QueueLabels.Cancellation
import SeLe4n.Kernel.QueueLabels.ThreadLifecycle
import SeLe4n.Kernel.QueueLabels.IpcNotification
import SeLe4n.Kernel.QueueLabels.Finalise
import SeLe4n.Kernel.QueueLabels.Timer
import SeLe4n.Kernel.QueueLabels.Capability
import SeLe4n.Kernel.QueueLabels.Dispatch
import SeLe4n.Kernel.QueueLabels.Entry
-- WS-SM SM6.A: the cross-core-aware syscall dispatch entry —
-- `syscallDispatchCrossCoreEntry` (`@[export lean_syscall_dispatch_cross_core]`).
-- Runs the verified `syscallDispatchFromAbi` atomically via `modifyGetKernelState`,
-- then fires a cross-core `.reschedule` SGI at each remote core whose reschedule
-- flag the step raised (KSC-1: `rescheduleSgisFromFlags` + `fireCrossCoreSgis`).
-- The syscall analogue of `perCoreTimerTickEntry`.  Staged until the
-- per-core dispatch seam threads the executing core into the pure dispatch so the
-- Rust trap handler can switch over from the boot-pinned `syscall_dispatch_inner`.

/-!
# AN7-D.6 (PLT-M07) — Staged-modules build graph

This meta-module pulls the staged (production-unreachable) modules into
the dependency graph so that `lake build SeLe4n.Platform.Staged` (and,
via `scripts/test_tier1_build.sh`, every CI run) forces each one to
compile.  Without this wiring, the staged modules are orphans — they are
not reached from `Main.lean` or from any production kernel chain, so a
regression that breaks them would go undetected until the workstream
that consumes them arrives.  (The module began at AN7-D.6 with seven
platform-binding modules and has grown with every staged workstream
slice since.)

The authoritative inventory of **staged-only** modules (reachable from
this anchor but not from `SeLe4n.lean`) is
`scripts/staged_module_allowlist.txt` — one line per module with its
category and rationale, held exactly equal to the live import graph by
`scripts/check_production_staging_partition.sh` on every push.  This
docstring deliberately does **not** duplicate that list: an earlier
enumerated snapshot here (frozen at the SM2.C cut) drifted further from
the allowlist with every phase, so the SM7.A completion cut replaced it
with this pointer.  Note the anchor's import list above is a *superset*
of the allowlist — modules promoted to production (e.g.
`Locks.RwLock`, `MemoryModel`, `Architecture.TlbShootdown`) keep their
imports here for graph continuity but leave the allowlist.

Per the plan (AN9-J will transition most of these from "SMP-latent" to
"SMP-implemented, runtime-gated by smp_enabled=false at v1.0.0"), the
module remains present as a confirmation inventory rather than a
pending-work surface.  See `docs/spec/SELE4N_SPEC.md` §8.15 for the
activation roadmap.

Every imported module carries its own
`-- STATUS: staged for H3 hardware binding` header comment at the top of
its file (PLT-M07 requirement); this module plus the CI hygiene check
guarantees they all continue to compile.
-/

namespace SeLe4n.Platform.Staged

end SeLe4n.Platform.Staged
