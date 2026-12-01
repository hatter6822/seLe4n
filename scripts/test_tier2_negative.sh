#!/usr/bin/env bash
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck disable=SC1091
source "${SCRIPT_DIR}/test_lib.sh"

parse_common_args "$@"
cd "${REPO_ROOT}"

ensure_lake_available

# Build every suite executable this tier runs in one Lake invocation before
# running any of them.  Each `lake exe` below still builds its own target when
# it is out of date, so nothing about what is checked changes — only that the
# suite compilations run on every core at once instead of one at a time,
# each behind the previous suite's run (test-performance audit, v0.34.47:
# ~167 s of the tier was that serial compilation on a four-core runner).
# The target list is read off this script's own `lake exe` lines, so a suite
# added below is prebuilt without a second list to keep in step.
suite_exes=()
while read -r exe; do suite_exes+=("${exe}"); done < <(
  grep -oE '^run_check_with_timeout "TRACE" lake exe [[:alnum:]_]+' \
    "${BASH_SOURCE[0]}" | awk '{print $5}')

# Every exported kernel entry compiles to a dispatch over the routed arms
# (`SeLe4n/Kernel/RoutedArms/`), never to an inlined kernel: the check reads the
# exports off the code view, generates their modules' C (no compilation) and
# holds each export's C function to budget.
run_check "BUILD" python3 "${SCRIPT_DIR}/check_kernel_entry_c_function_size.py"

# A suite that calls an `@[inline]` kernel entry directly gets the entry
# inlined into the calling C function at every call site;
# the suites call `SeLe4n.Testing.DispatchEntryCalls` instead.  The check
# generates every suite's C (no compilation) and holds each function to budget
# before the build below hands that C to clang.
run_check "BUILD" python3 "${SCRIPT_DIR}/check_suite_c_function_size.py" "${suite_exes[@]}"

run_check "BUILD" lake build "${suite_exes[@]}"

# `negative_state_suite`, `information_flow_suite` and `robin_hood_suite` ran
# through the Lean *interpreter* (`lake env lean --run`) from the day the first
# of them blew clang's `-fbracket-depth`; the thin-dispatcher pattern CLAUDE.md
# records ended that, and **WS-RR RR7.35** (register finding 78) then made the
# three compile in this tier's prebuild so the hazard is checked rather than
# routed around.  What the interpreter runs still cost was re-elaborating each
# suite on every run -- 24 s for `InformationFlowSuite` and 5 s for
# `NegativeStateSuite`, a third of this tier -- to reach a `main` whose compiled
# form runs in half a second (test-performance audit, v0.35.159).  They run as
# the executables the prebuild already made, exactly as every other suite here
# does: the verdict lines are the same, and the derivation above covers them
# like any other `lake exe` line, so RR7.35's "compiled too" needs no second
# list.
run_check_with_timeout "TRACE" lake exe negative_state_suite
run_check_with_timeout "TRACE" lake exe operation_chain_suite
run_check_with_timeout "TRACE" lake exe information_flow_suite
run_check_with_timeout "TRACE" lake exe robin_hood_suite
# R8-D (I-M04): Execute frozen/radix test suites that were compiled but never run.
# Q4: Radix tree O(1) operations (lookup, insert, erase, fold, toList).
run_check_with_timeout "TRACE" lake exe radix_tree_suite
# Q5: FrozenMap, FrozenSet, FrozenSystemState.
run_check_with_timeout "TRACE" lake exe frozen_state_suite
# Q6: Freeze correctness proofs (lookup equivalence, radix equivalence).
run_check_with_timeout "TRACE" lake exe freeze_proof_suite
# Q7: Frozen kernel operations.
run_check_with_timeout "TRACE" lake exe frozen_ops_suite
# Q9-A: Two-Phase Architecture integration tests (builder→freeze→execution).
run_check_with_timeout "TRACE" lake exe two_phase_arch_suite
# D1: Thread suspension/resumption tests.
run_check_with_timeout "TRACE" lake exe suspend_resume_suite
# D2: Priority management tests.
run_check_with_timeout "TRACE" lake exe priority_management_suite
# D3: IPC buffer configuration tests.
run_check_with_timeout "TRACE" lake exe ipc_buffer_suite
# D4: Priority Inheritance Protocol test suite.
run_check_with_timeout "TRACE" lake exe priority_inheritance_suite
# D5: Bounded latency / liveness surface anchor tests.
run_check_with_timeout "TRACE" lake exe liveness_suite
# T-03/AC6-A: Dedicated RegisterDecode + SyscallArgDecode test suite.
run_check_with_timeout "TRACE" lake exe decoding_suite
# AG9-E: Badge overflow hardware validation test suite.
run_check_with_timeout "TRACE" lake exe badge_overflow_suite
# AK3-A.8 (A-C01 CRITICAL): AsidPool rollover regression suite.
run_check_with_timeout "TRACE" lake exe asid_pool_suite
# AK3-C.5 + AK3-L: InterruptDispatch regression suite.
run_check_with_timeout "TRACE" lake exe interrupt_dispatch_suite
# AK3-B: W^X four-layer defense regression suite.
run_check_with_timeout "TRACE" lake exe wx_defense_suite
# AK3-E + AK3-J: decode validation regression suite.
run_check_with_timeout "TRACE" lake exe decode_validation_suite
# AK4-G (R-ABI-C01): End-to-end ABI round-trip suite —
# simulates Rust encoder, verifies Lean decode succeeds for all 5-arg syscalls.
run_check_with_timeout "TRACE" lake exe abi_roundtrip_suite
# WS-SX SX8.1: the seL4 conformance table (one row per syscall and per
# invocation label, sourced from seL4 17.0.0) checked against the decode, the
# selection and the return.  See `tests/Sel4ConformanceSuite.lean`.
run_check_with_timeout "TRACE" lake exe sel4_conformance_suite
# AK7 (foundational model): 33 regression tests covering AK7-A..AK7-K.
run_check_with_timeout "TRACE" lake exe model_integrity_suite
# AK9 (platform / boot / DTB / MMIO): 21 regression tests covering AK9-A..AK9-H.
run_check_with_timeout "TRACE" lake exe ak9_platform_suite
# AN9 (hardware-binding closure): 23 regression tests covering AN9-A..AN9-J
# (includes audit-fix substantive proofs for D1, A1, B1).
run_check_with_timeout "TRACE" lake exe an9_hardware_binding_suite
# AN10 (AK7 cascade closure): 17 regression tests covering AN10-A/B/C/D —
# typed-helper kind discrimination, ValidObjId/ValidThreadId/ValidSchedContextId
# sentinel rejection, storeObjectKindChecked cross-kind rejection, and
# typed-helper / raw-match equivalence.
run_check_with_timeout "TRACE" lake exe an10_cascade_suite
# AN11-A (H-20): KernelError variant cross-syscall coverage matrix.
# 41 rows pinning the production error path → expected variant mapping.
# A regression that drops or remaps an error variant fails the matching row.
run_check_with_timeout "TRACE" lake exe kernel_error_matrix_suite
# AN11-E.1 (TST-M01): AK8 sub-item runtime coverage — 13 tests covering
# AK8-E/F/G/H/I (every AK8 sub-item with a runtime-observable surface).
run_check_with_timeout "TRACE" lake exe ak8_coverage_suite
# WS-RC R2.C (DEEP-TEST-03): hardware syscall dispatch FFI bridge regression
# suite — exercises `suspendThreadInner`, `syscallDispatchInner`,
# `KernelError → UInt32`, encoded-UInt64 contract, and the kernel-state
# IO.Ref bootstrap.  See `tests/SyscallDispatchSuite.lean`.
run_check_with_timeout "TRACE" lake exe syscall_dispatch_suite
# WS-RA RA.E.1 — syscall return ABI suite: the observable-failure witnesses
# (a successful syscall's cap pointer decoding as a KernelError, the
# signal-before-wait badge loss, the encodeOk bit-63 aliasing).  The
# PRE-MIGRATION assertions pin the defect and are inverted by the flip PR.
# See `tests/SyscallReturnAbiSuite.lean`.
run_check_with_timeout "TRACE" lake exe syscall_return_abi_suite

# WS-BP BP2.2: the kernel's Rust Lean runtime is held to upstream's by a shared
# fixture.  This suite runs on upstream's runtime and checks every line of
# `tests/fixtures/lean_runtime_conformance.expected` is what upstream computes;
# `lean_runtime::conformance` in the HAL recomputes the same lines with the
# kernel's runtime.  See `tests/LeanRuntimeConformanceSuite.lean`.
run_check_with_timeout "TRACE" lake exe lean_runtime_conformance_suite
# WS-SM SM0.S — Foundations test suite for the SM0 typed identifiers
# (CoreId, SharingDomain, SgiKind, LockKind, LockId, BklState) plus the
# AN12-B inventory hardening + ArchAssumption 6-way machinery.  Runtime
# assertions (~41) plus surface-anchor `#check`s of every public symbol.
run_check_with_timeout "TRACE" lake exe smp_foundations_suite
# WS-SM SM2.A.12 — Memory model test suite for the SM2.A abstract memory
# model (MemoryOrder, AtomicLocation, MemoryEvent, MemoryTrace,
# wellFormed, eventPos, synchronizesWith, sequencedBefore, happensBefore,
# and the four partial-order theorems).  Runtime assertions (~36) plus
# surface-anchor `#check`s of every public symbol.
run_check_with_timeout "TRACE" lake exe memory_model_suite
# WS-SM SM2.B — TicketLock test suite for the SM2.B abstract TicketLock
# spec (TicketLockState, applyOp, promotePending, releaseAndPromote, all
# 8 wf invariants, plus the substantive theorems mutex / FIFO /
# bounded-wait / RA-pairing / reachability / determinism / closure-form
# aliases).  Runtime assertions (~35) plus surface-anchor `#check`s of
# every public symbol.
run_check_with_timeout "TRACE" lake exe ticket_lock_suite
# WS-SM SM2.C — RwLock test suite for the SM2.C abstract RwLock spec
# (RwLockState, AccessMode, RwLockOp, applyOp,
# promoteWaitersOnWriterRelease, promoteWaitersIfReadersEmpty, all 5 wf
# invariants, plus the substantive theorems writer-readers-exclusion /
# reader-multiplicity / FIFO admission / bounded-wait / RA-pairing /
# reader-batching / no-writer-starvation / wf-preservation / determinism
# / closure-form aliases / bit-packed encoding / refinement bridge).
# Runtime assertions (~40) plus surface-anchor `#check`s of every public
# symbol.
run_check_with_timeout "TRACE" lake exe rw_lock_suite

# WS-SM SM2.C-defer D-1..D-4: deferred-completion test suite.
# Runtime assertions for the Execution / Reachable infrastructure,
# writerWaitDepth, append/drop theorems, head-promotion claims, and
# the concrete event model.  See WS-SM SM2.C-defer.
run_check_with_timeout "TRACE" lake exe rw_lock_deferred_suite

# WS-SM SM2.D.6 — Verified-lock-primitive surface anchor suite.
# Surface anchors + decidable examples + runtime structural
# assertions for the SM2.D LockBridge typed handles, FFI wrappers,
# RAII combinators, and the SM2.D.7 22-theorem aggregator.
run_check_with_timeout "TRACE" lake exe smp_surface_anchors

# WS-SM SM2.D.3 — LockBridge RAII combinator suite.  Decidable
# examples + runtime structural assertions for the RAII pattern
# (acquire-action-release sequencing) plus the smart-constructor
# round-trips and the peek decoder algebra.
run_check_with_timeout "TRACE" lake exe lock_bridge_suite

# WS-SM SM3.B — LockSet regression suite.  Exercises the SM3.B
# `LockSet` type, per-syscall `lockSet_<τ>`
# declarations, the `lockAcquireSequence` canonical sort and
# ordered/complete/canonical theorems, `permittedKinds` plus the
# per-transition `lockSet_consistent_<τ>` theorems, the audit-pass-5
# `pipChainStart_<τ>` PIP chain-walk start markers (6 as of WS-OD
# OD3.14's receive-arm and delegated-replyRecv walks, on top of SM6.E's
# `pipChainStart_tcbSuspend`), the audit-pass-6
# `tcbSetPriority`/`tcbSetMCPriority`/`tcbSetIPCBuffer`/`serviceRegister`
# footprint extensions (SC + VSpaceRoot + endpoint locks), and the
# 113-entry inventory aggregator (with the `chainStart` category).
run_check_with_timeout "TRACE" lake exe lock_set_suite

# WS-SM SM3.D — deadlock-freedom regression suite.  Exercises the SM3.D
# abstract `KernelExecution` model, the 2PL + ordering hypotheses + the
# `ladder_of_2pl_and_order` invariant, the SM3.D.3 `lockOrder_strict`
# (LockId strict-order helpers), the SM3.D.1/D.4 `noDeadlock` +
# `deadlockFreedom_under_2pl_and_ordering` (Theorem 2.1.9), the SM3.D.5
# wait-graph acyclicity (`waitGraph_acyclic_under_2pl` + the
# `noDeadlock_of_waitGraph_acyclic` coherence corollary), the SM3.D.6
# `boundedWait_under_2pl` bound, the §7 grounding bridge
# (`execution_satisfies_hypotheses_of_all_prefix`), and the 37-theorem
# SM3.D inventory.  Includes a non-vacuity witness: a genuine 2-core
# deadlock fixture that necessarily violates the ordering hypothesis.
run_check_with_timeout "TRACE" lake exe deadlock_freedom_suite

# WS-SM SM3.E — serializability regression suite.  Exercises the SM3.E
# `KernelTransitionInstance` schedule model, the SM3.E.1 conflict relation +
# `conflictOrder`, the SM3.E.4 `strictly_2pl_preserved` discipline, the SM3.E.5
# commutativity lemmas (read-only + disjoint-subsystem structural, write/write
# observational `objStoreEquiv`), the SM3.E.3 conflict-graph acyclicity
# (`conflictGraph_acyclic`) + the commit-sort serialization order +
# `serializability_under_2pl` (Theorem 2.1.10) + the read-only non-vacuity
# witness, the SM3.E.6 `singleCore_proof_preservation` (Corollary 2.1.11), and
# the 111-theorem SM3.E inventory.
run_check_with_timeout "TRACE" lake exe serializability_suite

# WS-SM SM4.A — per-core Vector bootstrap regression suite.  Exercises the
# SM4.A.1/A.2 `SeLe4n.PerCoreVector` helper surface (the get_eq_getElem bridge plus
# the six lemmas get_set_eq / get_set_ne / length / replicate_get / ext /
# nodup_of_finRange) on concrete vectors, the SM4.A.3 Array-backed runtime
# check, the SM4.A.4 RPi5 coreCount=4 pinning, the SM4.A.5 single-core +
# 4-core simulation bindings, and the SM4.A.6/A.7/A.8 CoreId / bootCoreId /
# allCores recap.
run_check_with_timeout "TRACE" lake exe per_core_vector_suite

# WS-SM SM4.B foundation suite — runtime mirror of the seven per-core
# SchedulerState accessors (SM4.B.8), the default-state per-core
# initialisation theorem (SM4.B.9), and per-core extensionality (SM4.B.10).
run_check_with_timeout "TRACE" lake exe per_core_scheduler_state_suite

# WS-SM SM4.C — per-core scheduler invariant migration regression suite.
# Exercises the SM4.C per-core predicate forms, the 16 boot-core bridges
# (each `Iff.rfl`), the `schedulerInvariant_perCore` aggregate (SM4.C.29) +
# `schedulerInvariant_smp` + `aggregateForall`, the per-conjunct
# projections, the live-surface bundle bridges
# (`schedulerInvariantBundleFull/Extended_to_perCore_bootCore`), the
# default-state theorem on every core, the frame / idle-frame / three
# cross-core independence corollaries, the SM4.C.30 pairwise theorem, and
# the single-core-preservation-lifts-to-SMP skeleton.  Runtime asserts the
# decidable foundations + theorem applicability.
run_check_with_timeout "TRACE" lake exe scheduler_invariant_per_core_suite

# WS-SM SM4.C audit-pass-4 — per-operation per-core preservation suite.
# Surface anchors + elaboration-time witness for the 5 per-op per-core
# preservation theorems composing existing single-core preservation with
# the SM4.C SMP-preservation skeleton.
run_check_with_timeout "TRACE" lake exe scheduler_invariant_per_core_preservation_suite

# WS-SM SM4.D — cross-subsystem per-core invariant migration suite.
# Surface anchors + elaboration-time witnesses + runtime assertions for the
# per-core IPC↔scheduler coherence predicates, the capability no-stale-ref
# retype precondition, the architecture register-decode consistency, the
# IF-M1 per-core projections (incl. value-level decidable checks on the
# default state), and the cross-subsystem capstone aggregates.
run_check_with_timeout "TRACE" lake exe cross_subsystem_per_core_suite

# WS-SM SM5.A — per-core chooseThread suite.  Surface anchors +
# elaboration-time theorem-application witnesses + the six SM5.A.8 runtime
# selection scenarios (empty/idle-fallback, single in-domain, highest-
# priority, out-of-domain skip, per-core independence, selection soundness)
# evaluating the real `chooseThreadOnCore` computation, plus the SM5.A.2
# lock-set witnesses.
run_check_with_timeout "TRACE" lake exe smp_scheduler_selection_suite

# WS-SM SM5.B — per-core switchToThread suite.  25 runtime assertions over the
# real `switchToThreadOnCore` computation: the SM5.B.9 switch scenarios
# (sets-current, dequeue-on-dispatch, preempt-previous, reject-remote,
# admit-unbound / admit-matching-affinity, cross-core independence, non-TCB
# error path), the SM5.B.2 cross-domain lock-set witnesses, and the SM5.B.4
# affinity-admits algebra.
run_check_with_timeout "TRACE" lake exe smp_switch_to_thread_suite

# WS-SM SM5.C — Cross-core wake via SGI.  Exercises the real `wakeThread` /
# `enqueueRunnableOnCore` / `handleRescheduleSgiOnCore` / `setThreadCpuAffinity`
# computations: determine-target affinity routing, enqueue + make-ready, local
# vs remote wake (SGI emission), the full wake→SGI→handle round-trip, the
# affinity-control op, the SM5.C.3 lock-set witnesses, and the SM5.C.11
# SGI-delivery latency bound.
run_check_with_timeout "TRACE" lake exe smp_wake_suite

# WS-SM SM5.D — per-core timer tick.  Runtime assertions for the SM5.D.10 tick
# scenarios: the SM5.D.3 lock-set + SM5.D.7 WCRT bound, SM5.D.6 domain decrement +
# rotation, SM5.D.5 budget-tick preemption, SM5.D.2/.9 idle tick +
# lastTimeoutErrors clearing, SM5.D.4 CBS replenishment, and the SM5.D.1 per-core
# timer-entry seam.
run_check_with_timeout "TRACE" lake exe smp_timer_suite

# WS-SM SM5.E — per-core idle threads.  Runtime assertions for the SM5.E
# scenarios: SM5.E.1/.2/.5 idle field facts (priority 0, cpuAffinity = some c,
# distinct ids), SM5.E.6 no stall (the store queues nothing; an empty core's
# scheduling point runs its idle thread from the selection fallback), SM5.E.5
# a runnable user thread is dispatched instead of idle (no starvation),
# SM5.E.4 per-core idle locality (frame + affinity + cross-core), and the SM5.E
# theorem-inventory partition counts.
run_check_with_timeout "TRACE" lake exe smp_idle_suite

# WS-SM SM5.F — per-core priority inheritance.  Runtime assertions on a concrete
# cross-core blocking scenario (a server bound to a remote core with a
# high-priority waiter on the boot core): SM5.F.1 per-core ≤ global decomposition
# (computeMaxWaiterPriorityOnCore), SM5.F.2 cross-core PIP wake SGI emission
# (pipBoostWithWake — remote material vs local), SM5.F.7 per-core blocking-graph
# slice + consistency (blockingServerOnCore), SM5.F.6 cross-core resume wake
# (restoreToReadyWithWake), and the SM5.F theorem-inventory partition counts.
run_check_with_timeout "TRACE" lake exe smp_pip_suite

# KSC-1 (reschedule-SGI accumulator, PR A) — the reschedule-pending flag is
# inert until PR C switches the seams; this suite pins it to the live diff
# (`computeCrossCoreSgis`): flags raised ⊇ cores the diff names (= for exact
# writers), scheduling points clear only their own core, no writer lowers a
# flag.
run_check_with_timeout "TRACE" lake exe reschedule_pending_suite

# WS-SM SM5.G — per-core domain scheduling.  Runtime assertions for the SM5.G.6
# domain-rotation scenarios on concrete domain-schedule fixtures: single-domain
# no-op, multi-domain rotation (domain + index + time), cyclic return-to-start
# (advanceDomainOnCore_cyclic), post-rotation in-domain membership (Thm 3.7.1),
# selection respecting the active-domain barrier (chooseThreadOnCore_respects_activeDomain),
# cross-core domain independence, plus the SM5.G.5 lock-set witnesses and the SM5.G
# theorem-inventory partition counts.
run_check_with_timeout "TRACE" lake exe smp_domain_suite

# WS-SM SM5.H — per-core CBS.  Runtime assertions for the SM5.H.8 cross-core CBS
# scenarios on concrete CBS fixtures: per-core replenishment scheduling
# (replenishOnCore), the cross-core SchedContext replenishment migration
# (migrateSchedContextReplenishment — entries genuinely move between cores), the
# affinity-change-with-migration composite (setThreadCpuAffinityWithMigration), the
# refill accounting (a charge keeps the refill total and the refills bounded), the
# affinity-consistency witnesses, and the SM5.H theorem-inventory partition counts.
run_check_with_timeout "TRACE" lake exe smp_cbs_suite

# WS-SM SM5.I — Per-core invariant suite runtime checks.  Exercises the actual
# transition computation on concrete fixtures: the structural-invariant safety
# facts on the freshly-booted system, the advanceDomainOnCore frame + the
# enqueueRunnableOnCore wake maintaining runnable-are-TCBs with sibling-core
# framing, and the SM5.I theorem-inventory partition counts.
run_check_with_timeout "TRACE" lake exe smp_invariant_suite

# WS-SM SM5.J — WCRT-under-fine-locks runtime checks.  Exercises the actual
# WCRT_lockSet / WCRT_smp computations on concrete per-core op footprints: the
# per-op exact lock-WCRT values (chooseThread = 2·3·tCs, timerTick = 3·3·tCs,
# replenish = 1·3·tCs), the RPi5 maxLockSetSize·3·tCs bound + the typical-syscall
# < 1 ms tick-budget fit, the combined WCRT_smp decomposition + monotonicity, the
# per-core idle no-stall on an idle-enqueued fixture, and the SM5.J inventory counts.
run_check_with_timeout "TRACE" lake exe smp_wcrt_suite

# WS-SM SM5.K.1 — Aggregate SMP per-core scheduler runtime checks (the acceptance-
# gate 4-thread/4-core workload).  Exercises the full SM5 per-core scheduler surface
# on a single deterministic fixture: per-core selection (each core runs its own bound
# thread), cross-core independence, affinity admission, cross-core wake SGI routing,
# per-core switch (set current / reject remote), per-core WCRT bounds, the idle
# no-stall, and the deterministic 4-core scheduling trace verified byte-for-byte
# against tests/fixtures/smp_4core_scheduler.expected.
run_check_with_timeout "TRACE" lake exe smp_scheduler_suite

# WS-SM SM6.A — Cross-core endpoint call runtime checks.  Exercises the actual
# endpointCallOnCore / removeRunnableOnCore / lockSet_endpointCall computations:
# the SM6.A.2/.5/.8 lock-set footprint (kinds permitted, keys nodup, donation
# extension, WithCaps dest-CNode), the SM6.A.1/.4 per-core caller blocking
# (removeRunnableOnCore bridge + descheduling + sibling-core locality), the
# SM6.A.1 no-receiver path (blockedOnCall, no SGI), and the SM6.A.3 local vs
# remote rendezvous SGI emission (remote receiver wakes onto its home core).
run_check_with_timeout "TRACE" lake exe smp_cross_core_call_suite

# WS-SM SM6.B — Cross-core notification runtime checks.  Exercises the actual
# notificationSignalOnCore / notificationWaitOnCore / lockSet_notificationSignal
# computations: the SM6.B.1/.6 lock-set footprint + binding membership (the
# notification and woken-waiter TCB write locks both declared), the SM6.B.2
# no-waiter badge merge (no SGI) and local vs remote signal SGI emission (the
# cross-core wake routed to the waiter's home core), the SM6.B.3 multi-waiter
# discipline (one wake per signal, woken head removed, remaining waiters preserved
# NoDup), and the SM6.B.1/.4 per-core caller blocking on notificationWait.
run_check_with_timeout "TRACE" lake exe smp_cross_core_notification_suite

# WS-SM SM6.C — Cross-core reply runtime checks.  Exercises the actual
# endpointReplyOnCore / endpointReplyRecvOnCore / endpointReplyCrossCoreDispatch /
# lockSet_endpointReply computations: the SM6.C.1/.6 lock-set footprint +
# caller-TCB write-lock membership (the reply-state lifecycle write), the SM6.C.4
# payload delivery to the right TCB (the original caller, not the replier), the
# SM6.C.2 local vs remote caller-wake SGI emission (cross-core wake routed to the
# caller's home core), the SM6.C.7 reply-replay barrier + confused-deputy
# rejection, the SM6.C.5 replyRecv combined op, the SM6.C.3 donation-chain
# lock-set extension, and the SM6.C.9 PIP-reversion chain-length bound.
run_check_with_timeout "TRACE" lake exe smp_cross_core_reply_suite

# WS-SM SM6.E cross-core cancellation: exercises the cancelIpcBlockingOnCore /
# cancelDonationArmOnCore / lockSet_cancelIpcBlocking computations on the SM6.E
# scenarios — cancelling endpoint- / notification- / reply-blocked victims
# homed on a remote core, the actively-running remote victim's `.reschedule`
# SGI (vs the local / not-current no-SGI duals), the per-core bound-donation
# replenish-queue purge on the victim's home core, the donated
# return-to-owner arm, the dispatcher `.unbound` identity + ghost-victim
# fail-closed paths, and the `withLockSet` bracket's operational atomicity.
run_check_with_timeout "TRACE" lake exe smp_cancellation_suite

# WS-SM SM6.F.1/.4 — Aggregate cross-core IPC runtime checks (the acceptance-gate
# 2-thread cross-core IPC + 4-thread SMP rendezvous deliverables).  Composes the
# SM6.A/SM6.C transitions with the SM5 per-core scheduler (SGI handler dispatch)
# into end-to-end round trips on a deterministic 4-thread/4-core fixture: the
# 2-thread call/reply round trip (call SGI → handler dispatch → reply SGI →
# handler dispatch, payload delivered both ways), the interleaved 4-thread
# rendezvous (cross-pair framing + payload isolation), the cross-core
# send/receive rendezvous, client-first ordering, the server replyRecv
# steady-state loop, fail-closed error paths, the state-resolved 2PL lock-set
# footprints, live-dispatch coherence, and the deterministic 4-core IPC trace
# verified byte-for-byte against tests/fixtures/smp_ipc_4core.expected (SM6.F.4).
run_check_with_timeout "TRACE" lake exe smp_ipc_suite

# WS-RR RR4.26 — Fault-handling runtime checks.  The RR4 fault path end to end
# on a deterministic 4-core fixture: the wire format's round trip over every
# fault kind (with the contextual words at their seL4 message-register
# indices), the ESR classification `trap.rs` mirrors over all 64 EC values,
# handler resolution and its send-and-grant rights gate (with both negatives —
# no handler, and a resolvable one refused on rights), cross-core delivery with
# its `.reschedule` SGI and the handler's decode of the received fault, the
# fail-closed suspends, reply-based resume and reply-based restart with the
# RR4.16 register writeback, and the RR4.19 negative: a faulted thread is not
# dispatchable on any core.  §9 verifies the 4-core fault trace byte-for-byte
# against tests/fixtures/fault_handling_4core.expected (RR4.27).
run_check_with_timeout "TRACE" lake exe fault_handling_suite

# WS-SM SM6.F.2 — Aggregate cross-core notification runtime checks.  Composes the
# SM6.B transitions with the SM5 per-core scheduler (SGI handler dispatch) into
# end-to-end signal/wait flows on a deterministic 4-core fixture: the wait →
# cross-core signal → SGI → handler-dispatch round trip, the multi-waiter drain
# (each waiter woken to its own home core, per-waiter badge isolation), badge
# accumulation (bor merge) + the non-blocking consume, the remote bound-TCB
# delivery round trip (bind / signal-bound / endpoint dequeue / SGI / dispatch),
# the bind/unbind lifecycle, fail-closed error paths, cross-core independence
# framing, and the state-resolved 2PL lock-set footprints.
run_check_with_timeout "TRACE" lake exe smp_notification_suite

# WS-SM SM7.A — TLB shootdown descriptor + state runtime checks (the SM7.E.1
# SmpTlbShootdownSuite seed).  Exercises the SM7.A state layer on the 4-core
# topology: TlbShootdownDescriptor operand round-trips (vae1 / vale1 / aside1 /
# vmalle1 + initiator attribution), the quiescent boot state, FIFO
# enqueueShootdown + cross-core framing, the fail-closed maxPendingPerCore
# capacity bound (16-deep fill, 17th rejection, drain-restores-capacity), the
# exhaustive drainShootdowns, the acknowledgment round lifecycle
# (beginShootdownRound initiator-only start, per-target acknowledgeShootdown,
# monotonicity, fold-to-allAcked), a full 4-core state-level shootdown round
# trip ending quiescent, and — from the v0.32.73 completion cut — the
# enqueueShootdownOrCoalesce overflow collapse, the generic round-composition
# capstone computed on live data, the ShootdownQueueLockId total-order walk,
# and the SystemState.tlbShootdown mount checks.  From SM7.E: the four-core
# concurrent-unmap storm (four rounds in flight on a real page-table-backed
# state, visit-order independence of the live catch-up fold, backpressure to
# the 16-deep bound and past it into the coalescing collapse, and a mixed-
# operand storm), the cross-cluster mock (the `.outer` round is state-identical
# to `.inner`; a cluster-local IS broadcast leaves the remote cluster stale
# while the explicit-ack round does not), and the deterministic 4-core
# shootdown trace verified byte-for-byte against
# tests/fixtures/smp_tlb_shootdown.expected (SM7.E.6).
run_check_with_timeout "TRACE" lake exe smp_tlb_shootdown_suite

# WS-SM SM7.D: cache maintenance broadcast suite — the instruction-cache
# broadcast (`IC IALLUIS` / `IC IVAU`) vs the PE-local `IC IALLU` reach
# hazard, the operand encoding + effect algebra, the per-core accessors and
# cold boot cache, the data-cache-at-PoC system-wide reach (no target set),
# the DMA scope tripwire, `icacheCoherent_perCore` (the 14th
# `proofLayerInvariantBundle` conjunct) computed on a real page-table-backed
# state — including the non-vacuity witness that a cached line whose mapping
# was removed FAILS the checker — the live `.vspaceUnmap` seam (targeted
# IVAU on an executable unmap, provable inertness on a non-executable one) and
# the carve's live cache record (a frame carve records its zeroing write; a
# kernel-object carve records none), plus —
# from SM7.E — the cross-cluster reach mock: `icBroadcastReach` narrowed to one
# mock cluster leaves the other cluster's lines resident (the hazard a
# multi-cluster port must close with an SGI-based protocol), while the
# composed per-cluster broadcasts equal the single full-reach one.
run_check_with_timeout "TRACE" lake exe smp_cache_maintenance_suite

# PR #845 review (P1) — VSpace capability binding.  Regression coverage for the
# confused-deputy defect: `syscallLookupCap` checked only that the caller held
# *a* capability carrying the required right, never that the capability named
# the address space being operated on, so a thread holding a writable capability
# to any object (its own TCB) could unmap pages in an arbitrary address space.
# Every scenario drives the live `dispatchSyscallChecked` path, since the defect lived
# in dispatch and only dispatch can witness it.
run_check_with_timeout "TRACE" lake exe vspace_capability_binding_suite

# WS-SM SM8.A — per-core observable state.  Computes the SMP information-flow
# observer's view `(core, label)` on a four-thread / four-core fixture under a
# non-trivial labeling (core 0 runs low threads, core 1 runs high ones) and
# decides every decidable claim: fixture non-vacuity, the boot-core bridge to
# the live `projectState`, the shared / per-core field partition (per-core
# components restricted to their core, shared components identical on every
# core), the decidable slice with its two strictness witnesses, per-core
# independence under cross-core current / run-queue / domain / register-bank
# writes and the read-set-excluded fields (replenishment queue, machine timer)
# — including the load-bearing negative that the SAME write on the observer's
# own core IS visible — clearance monotonicity with per-component strictness
# (current, run queue, object index, IRQ routing, object visibility),
# per-core scheduling transparency (accepted covert channel CC-1, one copy per
# core), and the cross-core invisibility of a purely high remote reshuffle.
run_check_with_timeout "TRACE" lake exe smp_information_flow_suite

# The state-hold gate (WS-SX SX39, D51, D68): over the compiled IR of the
# committing exports' call graph, every call that passes the state at a
# destructive position while the caller keeps it live, compared both ways with
# the pinned list `SeLe4n/Testing/StateHoldPins.lean` (a new hold fails, a
# stale entry fails), every closure application decided by its mono argument
# types, by flow or by liveness or the gate fails, every IR construct with a
# rule, and its planted witnesses (`SeLe4n/Testing/StateHoldWitnesses.lean`),
# one per rule, each reported.  It reads the
# kernel environment from the reachability census's `.olean`, built in Tier 1.
run_check_with_timeout "TRACE" lake exe state_hold_gate

# The compiled-reach gate (WS-SX SX40, D70): every compiled IR declaration of
# the kernel image's modules is reached from the image's roots (its `@[export]`
# and `[init]` declarations), is an `@[inline]` copy or a compiler-derived copy,
# or is pinned in `scripts/compiled_reach_pins.json` as reached only from the
# executables' and libraries' roots (`lakefile.toml`) or by nothing, compared
# both ways (shrink-only), with its planted witnesses; and every symbol the
# HAL's `extern "C"` declarations name, its own assembly's aside, is a reached
# declaration's, an image module's initializer or a class-(2) root's.
run_check_with_timeout "TRACE" python3 "${SCRIPT_DIR}/check_compiled_reach.py"

# The theorem-liveness gate (WS-SX SX46, D74): every hand-written theorem of
# the kernel library outside the frozen stack is reached, along the reference
# graph the built environment records (`getUsedConstants`), from a root taken
# from code alone -- every non-theorem constant, instance and `@[csimp]`
# lemma, the `SeLe4n.Testing` censuses, `Main`, what each test module names
# (its constants and its `.ilean`), and the declarations a positive tier anchor
# matches -- or is pinned in `scripts/theorem_liveness_pins.txt` with its
# reason, compared both ways (shrink-only), with its planted witnesses.
run_check_with_timeout "TRACE" python3 "${SCRIPT_DIR}/check_theorem_liveness.py"

finalize_report
