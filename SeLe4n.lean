-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Prelude
import SeLe4n.Machine
import SeLe4n.Model.Object
import SeLe4n.Model.State
import SeLe4n.Kernel.API
import SeLe4n.Kernel.CNodeSlotsKept
import SeLe4n.Kernel.Scheduler.ReturnedContextDrop
import SeLe4n.Kernel.ReplyStepCNodeSlotsKept
import SeLe4n.Kernel.ReplyRecvReceiveAfterReply
import SeLe4n.Kernel.RefusalCarryingReplyRecvAfterReply
-- WS-RR RR8.10: the cancellation's arm-complete IPC bundle and its cross-core
-- lift.  Its three arm theorems live in three different modules, so the
-- composite has no natural home among them; putting it in the production import
-- closure is what keeps it inside every Tier 1 census's derived domain (the
-- `v0.35.60` lesson: a module outside the root is exempt from most of this
-- tree's defences by omission rather than by decision).
import SeLe4n.Kernel.IPC.Invariant.CancellationBundle
-- WS-ZA ZA4.6: the reply-waiter queues are kept consistent by every transition
-- that links or unlinks a waiter and by each live IPC arm around it.  No kernel
-- module consumes these theorems, so the root is what keeps them built.
import SeLe4n.Kernel.IPC.CrossCore.ReplyWaitersDispatch
-- WS-SX SX30: the caller's answer commutes with the receive side's writes, the
-- toolkit the `.replyRecv` composite's answer-first equality is proved with.
-- No kernel module consumes it yet, so the root is what keeps it built.
import SeLe4n.Kernel.IPC.CrossCore.AnswerCommute
-- WS-SX SX31: the rest of the toolkit, the answer slots commuting with the
-- whole receive leg (its body, the cap transfer and the context return).
import SeLe4n.Kernel.IPC.CrossCore.ReceiveAnswerCommute
-- WS-SX SX31: the tail's frame (what the stage reads off the caller) and the
-- post-receive donation's commutation with the answer.
import SeLe4n.Kernel.IPC.CrossCore.ReceiveAnswerFrame
-- WS-SX SX32 (D58): the receive tail commutes with the physical-write log.
import SeLe4n.Kernel.IPC.CrossCore.ReceiveLedgerCommute
-- WS-SX SX31: the composite with the answer in the reply step equals the
-- composite as defined (consumed by the definition switch).
import SeLe4n.Kernel.IPC.CrossCore.ReplyRecvAnswerFirst
import SeLe4n.Kernel.Architecture.VSpaceBackend
import SeLe4n.Kernel.Architecture.TlbModel
import SeLe4n.Kernel.Architecture.RegisterDecode
-- WS-RA: the syscall return convention (ReturnShape / SyscallReturnFrame /
-- SyscallOutcome / the offset error label) — the return-direction dual of
-- RegisterDecode / SyscallArgDecode.
import SeLe4n.Kernel.Architecture.SyscallReturn
import SeLe4n.Kernel.Architecture.TrapFrameSaveInvariant
-- WS-BP BP7.5: a switch resumes the incoming thread with the frame its TCB
-- holds, so the timeout and cancellation frames RR7.14 stages are delivered.
import SeLe4n.Kernel.Scheduler.Operations.ResumeDelivery
import SeLe4n.Platform.Contract
import SeLe4n.Platform.Boot
import SeLe4n.Platform.Boot.RootServerCoverage
import SeLe4n.Platform.Boot.BootTableCoverage
import SeLe4n.Platform.Boot.BootPipelineTables
import SeLe4n.Platform.FFI
import SeLe4n.Platform.Sim.Contract
import SeLe4n.Platform.RPi5.Contract
-- WS-BP BP3: the RPi5 deployment the hardware boot installs — the root task,
-- the untrusted domain's initial thread, their untypeds and IRQ table — with
-- every gate of the checked boot discharged by evaluation.  In the production
-- closure because the boot seam (BP4.1) boots it.
import SeLe4n.Platform.RPi5.Deployment
-- WS-BP BP4.1: the hardware boot entry, `lean_kernel_main` — in the production
-- root so the symbol is in the archive the image links.
import SeLe4n.Platform.RPi5.KernelMain
-- WS-BP BP8.1: the QEMU `virt` binding, its deployment and its hardware boot
-- entry, `lean_kernel_main_qemu_virt` — in the production root so the symbol
-- is in the archive the `board_qemu_virt` image links.
import SeLe4n.Platform.QemuVirt.KernelMain
-- WS-SM SM6.A (live cross-core `.call` completion): the cross-core syscall
-- dispatch entry `syscallDispatchCrossCoreEntry`
-- (`@[export lean_syscall_dispatch_cross_core]`) — the live seam the Rust SVC
-- handler resolves against, which fires the diff-recovered cross-core
-- `.reschedule` SGIs.  Pulls its closure (`Concurrency.Runtime`,
-- `Scheduler.PriorityInheritance.PerCore`) into the production library so the
-- `@[export]` symbol is emitted into the kernel image.
import SeLe4n.Kernel.SyscallDispatchEntry
-- WS-RR RR5.15: the other three state-committing kernel entries, promoted into
-- the production library for exactly the reason `SyscallDispatchEntry` was.
-- `kernel_entry.rs` tabulates five Lean entries that commit kernel state and
-- declares each as a hard `extern "C"` symbol; only one was production-reachable,
-- so `lake build SeLe4n:static` emitted a single `T lean_*` entry symbol and a
-- linked image would have failed to resolve the other three — the three whose
-- Rust seams the SM10.1 image needs on every secondary core.  Their modules were
-- staged-only, reachable from `Platform.Staged` and nothing else.
--
-- The `@[export]` symbol is emitted iff the defining module is in this library's
-- import closure, so promotion is the whole fix; `scripts/check_kernel_entry_exports.sh`
-- (RR5.16) verifies each symbol against the built archive rather than against
-- this import list, so a future regression is caught by object code.
--
-- WS-SM SM5.I: the per-core timer-tick entry `perCoreTimerTickEntry`
-- (`@[export lean_per_core_timer_tick]`) — the driver `timer::per_core_timer_tick_isr`
-- resolves against, committing `perCoreTimerTickStep` through
-- `modifyGetKernelState` and firing the recovered cross-core `.reschedule` SGIs.
import SeLe4n.Kernel.PerCoreTimerEntry
-- WS-SM SM5.C.5: the per-core reschedule entry `perCoreRescheduleEntry`
-- (`@[export lean_per_core_reschedule]`) — the receiver seam of the cross-core
-- wake protocol, resolved by `trap.rs::reschedule_sgi_handler` (SGI INTID 0).
import SeLe4n.Kernel.PerCoreRescheduleEntry
-- WS-SM SM1.C.6 / SM5.C.5: the secondary-core bring-up entry
-- `secondaryKernelMain` (`@[export lean_secondary_kernel_main]`), called by
-- `smp::rust_secondary_main` inside the kernel-entry bracket before `enable_irq`.
-- Definitionally the core's first reschedule
-- (`secondaryKernelMain_eq_perCoreRescheduleEntry`).
import SeLe4n.Kernel.SecondaryEntry
-- WS-SM SM6.D: the per-core IPC invariant bundle (`ipcInvariantFull_perCore`,
-- the four named per-core conjuncts, exact-decomposition bridges) and its
-- per-operation preservation layer (send/receive/call/reply/replyRecv/
-- signal/wait preserve every core's bundle view; per-core
-- `passiveServerIdle` frame family with no idle-core assumption).  Pulled
-- into the production library so the SM6.D theorem surface is
-- production-reachable (the cross-core `endpointCallOnCore` mirror lives in
-- the staged `IPC.CrossCore.EndpointCallInvariant`).
import SeLe4n.Kernel.IPC.Invariant.PerCoreBundle
import SeLe4n.Kernel.IPC.Invariant.PerCoreBundlePreservation
-- WS-SM SM6.D (completion): pointwise-lookup congruences for every
-- `ipcInvariantFull` conjunct + the `OffSchedulerAgrees` relation and its
-- step congruences — the transfer layer that carries the single-core
-- whole-bundle theorems across the cross-core scheduler substitutions.
-- (Consumed by the production `NotificationInvariant` /
-- `EndpointReplyInvariant` whole-bundle closures; imported here explicitly
-- so the congruence surface is directly production-anchored.)
import SeLe4n.Kernel.IPC.Invariant.LookupCongruence
-- WS-SM SM6.E: cancellation across cores — the `descheduleThread` per-core
-- deschedule primitive (the SM5.C `wakeThread` dual), the cross-core
-- cancellation composite `cancelIpcBlockingOnCore`, the per-core donation
-- cancellation (`cancelBoundDonationOnCore` / `cancelDonationOnCore`), the
-- `lockSet_cancelIpcBlocking` / `lockSet_cancelDonation` footprints with
-- suspend-footprint coverage, the 2PL atomicity theorems, and the flagship
-- `cancellation_cross_core_correct`.  Pulled into the production library so
-- the SM6.E theorem surface is production-reachable ahead of the live
-- `.tcbSuspend` cross-core dispatch wiring (the phase's tracked follow-on).
import SeLe4n.Kernel.IPC.CrossCore.Cancellation
-- WS-RR RR7.22 (residual): the cancellation sweep's queue shape — the
-- `dualQueueSystemInvariant` carriage across `removeFromAllEndpointQueues`
-- followed by the field clear, together with the one queue-shape fact
-- `ipcInvariantFull` does not entail (`sweptThreadBoundaryCoherent`, stated
-- rather than assumed, the way RR7.22 stated `splicePredecessorBlocked`).
import SeLe4n.Kernel.Lifecycle.Invariant.CancellationQueueShape
import SeLe4n.Kernel.Lifecycle.Invariant.CancellationNotificationShape
import SeLe4n.Kernel.Lifecycle.Invariant.CancellationReplyShape
-- `v0.35.166` (WS-RR RR8.12, register row 63): the destroy path's reservation
-- theorems.  `lifecyclePreRetypeCleanup` preserves the SM5.H replenish-affinity
-- invariant — the composite `v0.35.164` and `v0.35.165` each left owed, since
-- each gave an *arm* its theorem and the frames the program over them needs were
-- `private` in a module downstream of both the cleanup and the retype wrapper.
-- It sits below the two `Cancellation*Shape` modules above (which is the only
-- layer that sees every frame it composes) and above nothing.
import SeLe4n.Kernel.Lifecycle.Invariant.CleanupReservation
-- `v0.35.167` (WS-RR RR8.12 Cut C3b-i): the three TCB-control arms' resolved
-- scheduler-domain footprints.  A resolved footprint is `schedFootprintOfCores`
-- of its arm's own SM8.B write set, and it names `SchedLockId`, which is declared
-- in `Scheduler/Operations/PerCoreChooseThread.lean` — a module every one of
-- these arms' transition modules sits *above*.  So the footprints cannot live
-- beside their transitions the way the IPC arms' do, and a central production
-- module is where they go; the object domain reached the same shape at
-- `Concurrency/Locks/LockSetTransitions.lean`.  Nothing in this root imports it,
-- so without this line it would be outside every Tier 1 census's environment —
-- the `v0.35.76` finding one file smaller.
import SeLe4n.Kernel.SyscallSchedFootprint
-- WS-SX SX8.3: the notification link's two-way agreement and its preservation by
-- each writer of either word; no transition module imports it, so it is rooted
-- here to sit inside every Tier 1 census's environment.
import SeLe4n.Kernel.SchedContext.Invariant.NotificationLinkAgree
-- WS-SX SX8 (D27): the transport relations of the lender invariant
-- `contextLendersLabelsEqual`; rooted here to sit inside every Tier 1 census's environment.
import SeLe4n.Kernel.SchedContext.Invariant.ContextLenders
import SeLe4n.Kernel.IPC.Invariant.ContextLenderRemovals
import SeLe4n.Kernel.IPC.Invariant.ContextLenderPops
import SeLe4n.Kernel.IPC.Invariant.ContextLenderSites
import SeLe4n.Kernel.IPC.Invariant.ContextLenderLinks
-- WS-LS LS2.5: the per-transition scheduler footprints, each beside its
-- transition, and the constructor every one of them is an instance of.
import SeLe4n.Kernel.Scheduler.SchedFootprint
import SeLe4n.Kernel.Lifecycle.ResumeFootprint
import SeLe4n.Kernel.SchedContext.PriorityControlFootprint
import SeLe4n.Kernel.Scheduler.Operations.AffinityFootprint
import SeLe4n.Kernel.SchedContext.SchedContextFootprint
import SeLe4n.Kernel.Lifecycle.Operations.CleanupFootprint
import SeLe4n.Kernel.IPC.CrossCore.SuspendFootprint
-- WS-LS LS2.3: the syscall seam's footprint coverage — the declared
-- footprint covers every object-store and scheduler write the seam performs
-- (`syscallDispatchCrossCoreStep_coversWrites`), built over the production per-arm
-- containment (`SyscallSchedContainment`) and slot confinement
-- (`SlotConfinement.*`), so the bracket's `hCover` is discharged at the seam
-- rather than assumed.
import SeLe4n.Kernel.SyscallSeamCoverage
-- WS-SM SM7.B: the TLB shootdown protocol — `tlbShootdownLocal` /
-- `tlbShootdownBroadcast` / `handleTlbShootdownReqOnCore`, the round
-- composition with its quiescence capstone, Theorem 3.3.1
-- (`tlbShootdownBroadcast_invalidatesAllCores`), the caller-facing
-- shootdown-aware kernel operations (unmap / remap / ASID flush /
-- ASID allocate), the initiator-side synchronization + termination +
-- timeout theorems (`shootdownAck_release_acquire`,
-- `shootdown_wait_loop_terminates`, `shootdown_timeout_handling`), and
-- the round's cross-domain lock-set (`TlbShootdownLockId`,
-- `lockSet_tlbShootdown_correct`).  Protocol + Wait reach production
-- through `Kernel.API` (the SM7.B.9 dispatch arms) already; the
-- explicit imports anchor the Wait + LockSet theorem surfaces the way
-- the SM6.D/SM6.E entries above do.
import SeLe4n.Kernel.Architecture.TlbShootdownProtocol
import SeLe4n.Kernel.Architecture.TlbShootdownWait
import SeLe4n.Kernel.Architecture.TlbShootdownLockSet
-- WS-SM SM7.C: the per-core TLB model (perCoreTlb accessors + ops +
-- tlbInvalidationConsistent_perCore, the 13th proofLayerInvariantBundle
-- conjunct) — mounted on `SystemState.perCoreTlb`.
import SeLe4n.Kernel.Architecture.PerCoreTlbModel
import SeLe4n.Kernel.Architecture.TableReferences
import SeLe4n.Kernel.Architecture.MappingCoverage
-- WS-SM SM7.D: the per-core **instruction-cache** model — the cache-side
-- companion of `PerCoreTlbModel`.  `IC IALLU` reaches only the executing PE,
-- so the kernel must issue the inner-shareable broadcast variant
-- (`icInvalidateBroadcast`) whenever it retires an executable mapping or
-- re-purposes memory; `icacheCoherent_perCore` (every cached line still has a
-- live executable mapping) is the 14th `proofLayerInvariantBundle` conjunct.
-- Also carries the SM7.D.2 data-cache-at-PoC reach theorems and the SM7.D.3
-- DMA scope tripwire.
import SeLe4n.Kernel.Architecture.PerCoreCacheModel
-- WS-SM SM7.B (SM1.E.4 promotion): the typed `tlbiForSharing` FFI
-- dispatcher — the shootdown round's runtime TLBI emitter
-- (`SyscallDispatchEntry.completeShootdownRounds` is the first runtime
-- exerciser, closing the SM1.E "staged until SM7" note).
import SeLe4n.Kernel.Architecture.TlbiForSharing
-- WS-RR RR2.5 / RR2.14: the invariant surfaces the live IPC paths needed and
-- did not have — the SchedContext donation primitives' own preservation
-- theorems (`IPC.Invariant.DonationPreservation`: the store walk, the
-- `donationReadAgreement` it establishes, the whole-bundle theorems for
-- `applyCallDonation{,OnCore}` / `applyReplyDonation`, and §8's
-- priority-inheritance chain-walk bundle), the capability transfer's
-- (`IPC.Invariant.CapTransferBundle`), and the live `.reply` dispatch chain's
-- (`IPC.CrossCore.EndpointReplyDispatchInvariant`).  All three are
-- production-clean.  Of the two dispatch chains only the `.call` chain's bundle
-- (`IPC.CrossCore.DispatchInvariant`) reads the staged cross-core call surface
-- and is staged with it, anchored from `Platform.Staged`.
import SeLe4n.Kernel.IPC.Invariant.DonationPreservation
import SeLe4n.Kernel.IPC.Invariant.CapTransferBundle
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyDispatchInvariant
-- **WS-RR RR8.16**: the blocked-sender flow fact across the two blocking
-- dispatches (`IPC.Invariant.BlockedSenderPreservation`).  The per-transition
-- lift the `v0.35.126` register row named as owed: `blockedSenderLabelsEqual`
-- is carried by `endpointSendCrossCoreDispatchChecked` and
-- `endpointCallCrossCoreDispatchChecked`, each under its own `endpointFlowGate`,
-- with the `ipcState` frames every step of both composites needs.  It is its own
-- module rather than either arm's, because the two dispatches' invariant modules
-- are `EndpointSendInvariant` (whose subject is the send alone) and the staged
-- `DispatchInvariant` — the shape `SyscallSchedContainment` and
-- `IPC.Invariant.CancellationBundle` already have.  Production-clean.
import SeLe4n.Kernel.IPC.Invariant.BlockedSenderPreservation
-- WS-ZA ZA4.5: the run-queue link agreement carried through the syscall arms
-- (`IPC.Invariant.RunQueueAgreement.{Endpoint,Capability,Ipc,Scheduling}`:
-- each arm, the scheduling point, the tick and retype a `RunQueueStage`).
-- Production-clean.  Their composition over the syscall dispatch and every
-- committing entry (`Dispatch`, `Entry`) imports the staged reschedule-flag
-- arms and so is staged with them (`Platform.Staged`).
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Ipc
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Scheduling
-- WS-RR (bind/unbind affinity closure): the replenish-queue invariant surface
-- for the two live arms that create and destroy a SchedContext's binding —
-- the orphan-freedom invariant (`replenishQueueEntriesBound_smp`), the
-- `schedContextBind` / `schedContextUnbind{,OnCore}` preservation theorems for
-- it and for `replenishQueueAffinityConsistent_smp`, and their object-store
-- invariant carriers.  Production-clean.
import SeLe4n.Kernel.SchedContext.BindingAffinity
-- WS-RR RR4: the fault-IPC path — the `Fault` type and wire format
-- (`Kernel.Architecture.Fault`), handler resolution and the fail-closed
-- dispositions (`Kernel.IPC.Operations.Fault`), the cross-core delivery and
-- reply (`Kernel.IPC.CrossCore.Fault`), the RR4.19 progress theorem
-- (`Kernel.IPC.Invariant.FaultProgress`) and the C-callable seam the Rust trap
-- handler resolves against (`lean_handle_fault` /
-- `lean_classify_synchronous_exception`).  One import: the entry's transitive
-- closure is the whole production fault surface.
import SeLe4n.Kernel.FaultEntry
-- **WS-ZA ZA6.32**: the device-interrupt entry (`lean_handle_interrupt`), the
-- seam `trap.rs::handle_irq_per_core` resolves against for a shared peripheral
-- interrupt: seL4's `handleInterrupt` on the executing core, in ZA3.1's form.
import SeLe4n.Kernel.InterruptEntry
-- **WS-RR RR8.16** (`v0.35.200`): the fault path's *cross-subsystem* bundles —
-- `faultDeliverOnCore` and `faultReplyOnCore` preserve the base SMP scheduler
-- invariant and the capability invariant bundle, composed from the live `.call`
-- and `.reply` chains' own lifts.  Separate from the staged
-- `IPC.Invariant.FaultPreservation`, which holds the same path's
-- `ipcInvariantFull` surface and is staged for the call chain's staged
-- `ipcInvariantFull` bundle: every theorem here reads production facts only, so
-- staging it would put it out of reach of the production consumers that need it.
import SeLe4n.Kernel.IPC.Invariant.FaultBundlePreservation
-- **The frozen execution surface is production** (`v0.35.60`).  It was outside
-- both library roots and in no staged allowlist, built only by its own
-- `lean_exe` — which put it outside the *derived* domain of five of the six
-- Tier 1 censuses and outside the production/staging partition gate entirely.
-- That is this tree's own *a recognised set is not a derived set* rule at the
-- scale of a subsystem, and it cost five after-the-fact corrections
-- (`v0.35.12`, `v0.35.38`, `v0.35.47`, `v0.35.52`, `v0.35.58`), each found by a
-- later cut rather than by a gate, on a surface that carries the **live**
-- `TCB`, `Reply`, `SchedContext` and `IntrusiveQueue` records and mirrors the
-- reply and cancellation spines.
--
-- Two imports reach all five modules: `Agreement` pulls `Operations` → `Core`
-- and the live `Kernel.API` it is refined against, `Invariant` pulls
-- `Commutativity` → `Operations`.  The dependency runs frozen → production and
-- never the reverse, so this closes no cycle.
import SeLe4n.Kernel.FrozenOps.Agreement
import SeLe4n.Kernel.FrozenOps.Invariant
-- **The one remaining re-export hub that no build target reached** (`v0.35.60`).
-- Measured while promoting `FrozenOps`: of the 331 files the published
-- `readme_sync.production_*` metric counts as production, 251 are in this root's
-- closure and the rest are reached by `Platform.Staged`, a Tier 1 census or a
-- `lean_exe` — all but `SeLe4n.Kernel.RadixTree`, a hub with zero in-tree
-- consumers that nothing compiled.  Its three re-exports were therefore never
-- checked as a unit, so a re-export naming a renamed or deleted submodule would
-- have been invisible.  The submodules are already in this closure; this import
-- adds only the hub, which is the point -- a file outside every build target is
-- checked by nothing, which is the `FrozenOps` finding one file smaller.
import SeLe4n.Kernel.RadixTree
-- **Five more files outside both library roots** (`v0.35.76`).  The
-- store-access census's Tier 1 reconciliation
-- (`SeLe4n/Testing/StoreReadClassificationCensus.lean`) started refusing a row
-- in a module its environment does not contain, and its first run named
-- `Scheduler/PriorityInheritance/ChainFootprint.lean`.  Measured with the two
-- roots as the criterion -- the criterion every Tier 1 census's environment
-- actually uses, where the `v0.35.60` count above accepted a `lean_exe` as
-- reach -- five non-test modules were outside both.  Three come here: the
-- `Scheduler/PriorityInheritance` hub and the `FrozenOps` hub (RadixTree's
-- shape again, each reached by test suites alone, so a re-export naming a
-- deleted submodule was checked as a unit by nothing in CI -- their
-- submodules are already in this closure); and `ChainFootprint`, whose RR7.40
-- header says PRODUCTION and which no root imported, so its only staged
-- dependency (`Concurrency/Locks/DynamicChainExtension`, every import of which
-- was already here) is promoted with it.  The other two --
-- `Architecture/VSpaceARMv8` and `Capability/CSpaceWalkFootprint` -- are staged
-- instead; `Platform/Staged.lean` says why each cannot be here.
import SeLe4n.Kernel.Scheduler.PriorityInheritance
import SeLe4n.Kernel.FrozenOps
import SeLe4n.Kernel.Scheduler.PriorityInheritance.ChainFootprint
-- **Every live mapping is recorded** (WS-ZA ZA5.4 part 37): the address-space
-- arms' and the reset's preservation of `SystemState.liveMappingsRecorded`, over
-- the arms' definitions in `Kernel.API`, which no kernel module downstream of
-- the API imports.
import SeLe4n.Kernel.MappingRecordPreservation
import SeLe4n.Kernel.MappingCoveragePreservation
import SeLe4n.Kernel.MappingCoverageLifecycle
-- The table links agree with the installed tables' entries (WS-SX SX53.3 part
-- 3.3): kept by the table install, the table unmap and the finalisation's detach.
import SeLe4n.Kernel.TableEntryDetach
import SeLe4n.Kernel.TableEntryLifecycle
import SeLe4n.Kernel.LeafTableFootprint
-- The stages (`Kernel.MappingRecordStage.*`, WS-ZA ZA5.4 parts 38 and 40): every
-- arm's steps, the dispatchers and the kernel entries keep the mappings
-- recorded.  The entries' module imports every other stage module.
import SeLe4n.Kernel.MappingRecordStage.Entry
