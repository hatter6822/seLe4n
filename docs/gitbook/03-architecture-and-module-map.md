# Architecture and Module Map

## 1. Layered model structure

seLe4n uses a layered architecture so semantic changes can be reviewed and proved incrementally.

1. **Foundations (`Prelude`, `Machine`)**
   - core type aliases and error/state monad shape,
   - abstract machine state helpers used by kernel transitions.

2. **Typed object/state model (`Model/Object`, `Model/State`)**
   - kernel object universe and lifecycle-relevant object fields,
   - global object store, scheduler state, typed lookup/store helpers,
   - shared error taxonomy (`KernelError`, including explicit illegal-state/authority lifecycle branches).

3. **Kernel transition subsystems (`Kernel/Scheduler`, `Kernel/Capability`, `Kernel/IPC`, `Kernel/Lifecycle`, `Kernel/Service`, `Kernel/SchedContext`)**
   - executable transition definitions,
   - local invariants and transition-preservation theorem entrypoints,
   - SchedContext subsystem (WS-Z): CBS budget engine, replenishment queue, scheduling context types, capability-controlled thread binding, timeout endpoints, SchedContext donation for passive servers.

4. **Architecture boundary (`Kernel/Architecture`)**
   - architecture assumptions, VSpace address-space semantics, adapter entrypoints,
   - VSpace invariant bundles and round-trip correctness proofs.

5. **Information-flow layer (`Kernel/InformationFlow`)**
   - security labels and policy lattice,
   - observer projection and low-equivalence relation,
   - enforcement hooks wired into kernel operations,
   - non-interference preservation theorems.

6. **Cross-subsystem composition (`Kernel/Capability/Invariant` + IPC links)**
   - milestone bundles and composed preservation theorem surfaces.

7. **Executable integration (`Main.lean`)**
   - scenario trace demonstrating composed behavior under current milestone stage.

## 2. Module responsibilities by file

> **Freshness note**: the per-file inventory below records the pre-SMP tree
> in detail and stays accurate for those files; the filesystem and
> [`docs/codebase_map.json`](../../docs/codebase_map.json) are the
> authoritative, machine-generated file list (the tree changes faster than
> this chapter can track). The WS-SM/WS-RA-era surface is summarized in the
> "SMP-era subsystems" section directly below and detailed in chapter 12.

### SMP-era subsystems (WS-SM / WS-RA, v0.31.x–v0.33.x)

Directory-level map of the surface added after this chapter's per-file
inventory was written:

- `SeLe4n/Kernel/Concurrency/` — SMP foundations: `Types.lean` (`CoreId`,
  `numCores`, `SharingDomain`), `MemoryModel.lean`, `Locks/` (verified
  `TicketLock` and `RwLock`, with the RwLock state types alone in
  `RwLockState.lean` so the object model need not import the lock proofs,
  plus a refinement bridge per lock kind —
  `TicketLockRefinement.lean`, `RwLockRefinement.lean` for the CAS-retry
  lock, and `QueuedRwLockRefinement.lean` for the **deployed** ticket-FIFO
  `QueuedRwLock`; `Kind.lean` lock hierarchy levels
  0–9, `LockSet` two-phase locking, `Deadlock.lean`/`Serializability.lean`
  with their inventories), `Sgi.lean`, `Runtime.lean` (live entry seams),
  `Anchors.lean`.
- `SeLe4n/Kernel/Scheduler/Operations/PerCore*.lean` — the SM5 per-core
  scheduler: selection, switch, wake, timer tick, idle, PIP, domain, CBS
  (`PerCoreCbs`), WCRT (`PerCoreWcrt`), plus
  `Scheduler/Invariant/PerCore*.lean` and
  `Scheduler/PriorityInheritance/PerCore.lean`.
- `SeLe4n/Kernel/IPC/CrossCore/` + `IPC/Invariant/PerCoreBundle*.lean` —
  SM6 cross-core IPC: endpoint call/reply, notification signal,
  cancellation, and the `ipcInvariantFull_perCore` bundle.
- `SeLe4n/Kernel/Architecture/` SMP additions — `TlbShootdown*.lean`
  (SM7 protocol, Theorem 3.3.1), `PerCoreTlbModel.lean`,
  `PerCoreCacheModel.lean`, `TlbiForSharing.lean`, `SyscallReturn.lean` (WS-RA return frame),
  `IpcBufferRead.lean`.
- `SeLe4n/Kernel/InformationFlow/` SMP additions — `*PerCore.lean`
  (SM8 observable state, non-interference, declassification, covert
  channels), `FineLockFlow.lean` (SM8.D + `UncoveredLockDomain`
  registry), `AuditRecord.lean`/`AuditRead.lean` (SM8.C/SM9.A trail +
  reader), `RefusalRecord.lean` (SM9.B), `DeclassifiedSignal.lean`
  (SM9.C), `Taint.lean`/`TaintPropagation.lean` (SM9.D causal
  provenance).
- `SeLe4n/Kernel/SyscallDispatchEntry.lean`, `SecondaryEntry.lean`,
  `PerCoreTimerEntry.lean`, `FaultEntry.lean` (WS-RR RR4) — the live
  `@[export]` dispatch/boot/timer/fault seams the Rust HAL resolves against.
  `FaultEntry.lean` carries three: `lean_handle_fault` (spill the trap frame's
  fault window, build the fault, run `faultDeliverOnCoreChecked` against the
  live kernel state, derive the cross-core SGIs from the state diff — and inert
  unless the frame came from EL0, since the PR #887 review round: a
  kernel-origin exception is never delivered), `lean_handle_unknown_syscall`
  (same round: the same step for a syscall number outside `SyscallId`,
  delivered as an `unknownSyscall` fault) and
  `lean_classify_synchronous_exception`, which makes
  the Lean model the place an `ESR_EL1` value becomes an exception class on a
  ready core — `trap.rs` calls it instead of running its own `esr_ec` match,
  so the routing decision and the delivered fault's kind cannot disagree; a
  core whose Lean runtime is not yet initialized classifies through the Rust
  mirror pinned to the same table (PR #887 review round 2), because the
  readiness contract admits no Lean-emitted symbol before the runtime is up,
  pure or not.  Since the third round the gate has to *dominate* the upcall,
  and a syscall whose capability lookup fails is delivered as a `capFault`
  from the SVC seam (`Platform/FFI.lean`'s `syscallCapFaultOf`) on every
  syscall the refusal ledger does not record, rather than returned as an
  error; a not-ready core that takes an EL0 abort halts
  (`halt_abort_before_lean_ready`) rather than returning a frame into the
  faulting instruction.
- `SeLe4n/Kernel/FrozenOps/` — the frozen operations, covering the
  syscalls `frozenOpCoverage` lists (pinned by `frozenOpCoverage_count`); `SeLe4n/Kernel/CrossSubsystem.lean` +
  `CrossSubsystemPerCore*.lean` — cross-subsystem invariants.
- `SeLe4n/Platform/` — `FFI.lean` (66 `@[extern]` declarations counted on the comment-free code view, the Lean ↔
  Rust bridge), `DeviceTree.lean` (FDT parsing), `Boot.lean`,
  `Staged.lean` (CI build anchor for staged modules),
  `RPi5/{MmioAdapter,VSpaceBoot,ProofHooks,RuntimeContractPerCore}.lean`.

### Foundations

- `SeLe4n/Prelude.lean`
  - object/thread IDs and kernel monad contract used globally,
  - `Hashable`, `EquivBEq`, `LawfulBEq`, `LawfulHashable` instances for all 16 typed identifiers (13 in Prelude + `RegName`/`RegValue` in Machine + `CdtNodeId` in Structures; WS-G1, WS-H14a, WS-J1-A, WS-J1-F),
  - `LawfulMonad` instance for `KernelM` with monad law proofs (WS-H14b),
  - identifier roundtrip lemmas (`toNat_ofNat`, `ofNat_toNat`) and injectivity proofs (WS-H14d),
  - sentinel predicate completion: `valid`, `valid_iff_not_reserved`, `sentinel_not_valid` (WS-H14f),
  - `OfNat` instances removed for type-safety enforcement (WS-H14e),
  - `Std.Data.HashMap` and `Std.Data.HashSet` imports.
- `SeLe4n/Machine.lean`
  - machine registers (`RegName`, `RegValue` — typed wrapper structures with
    `DecidableEq`, `Hashable`, `LawfulHashable`, `EquivBEq`, `LawfulBEq`,
    `Repr`, `ToString`, `ofNat`/`toNat`; migrated from `abbrev Nat` in WS-J1-A),
    memory abstraction, and pure update/read helpers,
  - `RegisterFile`: the thirty-five `UInt64` words of the ARM64 trap frame
    (`x0`–`x30`, `sp`, `pc`, `pstate`, `tpidr`) as fields, with `gpr`,
    `readReg`, `writeReg`, `word` / `ofWords` and their read-after-write,
    frame and round-trip lemmas (WS-CV CV1.1),
  - roundtrip/injectivity theorems for `RegName` and `RegValue`,
  - `MachineConfig` (register/address width, page size with `isPowerOfTwo`
    validation + correctness proof, ASID limit) and `MemoryRegion`/`MemoryKind`
    for platform memory map declaration.
  - `SyscallRegisterLayout` mapping hardware registers to syscall arguments,
    `arm64DefaultLayout` constant (x0=capPtr, x1=msgInfo, x2–x5=msgRegs,
    x7=syscallNum), `MachineConfig.registerCount` (WS-J1-B).
- `SeLe4n/Kernel/Architecture/RegisterDecode.lean`
  - total deterministic decode functions from raw register values to typed
    kernel references: `decodeCapPtr` (total), `decodeMsgInfo` (partial,
    validates bounds), `decodeSyscallId` (partial, validates syscall set),
    `validateRegBound` (architecture-specific register index bounds),
    `decodeSyscallArgs` (entry point combining all register reads),
  - encode helpers for round-trip proofs (`encodeCapPtr`, `encodeMsgInfo`,
    `encodeSyscallId`),
  - correctness theorems: round-trip (`decodeCapPtr_roundtrip`,
    `decodeSyscallId_roundtrip`), determinism (`decodeSyscallArgs_deterministic`),
    error exclusivity (`decodeSyscallId_error_iff`, `decodeMsgInfo_error_iff`),
    universal success (`decodeCapPtr_always_ok`), bounds iff-theorems
    (`validateRegBound_ok_iff`, `validateRegBound_error_iff`),
  - self-contained module: imports only `Model.State`, no kernel subsystem
    dependencies (WS-J1-B).
- `SeLe4n/Kernel/RobinHood/Core.lean` — formally verified Robin Hood hash table
  (WS-N1, v0.17.1): `RHEntry`/`RHTable` types, fuel-bounded `insertLoop`/`getLoop`/
  `findLoop`/`backshiftLoop`, `insert`/`get?`/`erase`/`fold`/`resize` operations,
  `empty_wf`/`insertLoop_preserves_len`/`backshiftLoop_preserves_len` proofs.
  Re-export hub: `SeLe4n/Kernel/RobinHood.lean`.
- `SeLe4n/Kernel/RobinHood/Invariant/` — invariant proofs (WS-N2, v0.17.2):
  `distCorrect`/`noDupKeys`/`probeChainDominant` preservation through all ops;
  lookup correctness (`get_after_insert_eq/ne`, `get_after_erase_eq/ne`). All 6
  TPI-D items complete, ~4,655 LoC, zero sorry.
  Re-export hub: `SeLe4n/Kernel/RobinHood/Invariant.lean`.
- `SeLe4n/Kernel/RobinHood/Bridge.lean` — kernel API bridge (WS-N3, v0.17.3):
  `Inhabited`/`BEq` typeclass instances, bridge lemmas (`getElem?_empty`,
  `size_insert_le`, `size_erase_le`, `mem_iff_isSome_getElem?`, `getElem?_eq_some_getElem`,
  `fold_eq_slots_foldl`), `filter` support with 2 size theorems, `ofList`
  constructor; lookups after an insert or erase use Lookup.lean's
  `get_after_insert_eq/ne` and `get_after_erase_eq/ne` (their bridge copies
  were deleted in WS-SX SX50). ~358 LoC in
  Bridge.lean + ~247 LoC additions to Lookup.lean. Zero sorry/axiom.
- `SeLe4n/Kernel/RadixTree/` — verified flat radix tree for CNode slots (WS-Q4, v0.17.10):
  - `Core.lean` — `extractBits` bit extraction helper, `CNodeRadix` structure
    with fixed-size `Array (Option Capability)`, O(1) lookup/insert/erase via
    direct array indexing (zero hashing), fold/toList/size operations.
  - `Invariant.lean` — 12+ correctness proofs: `lookup_insert_self/ne`,
    `lookup_erase_self/ne`, `lookup_empty`, `insert_idempotent`, WF preservation,
    guard/radix parameter invariance, `size_empty`, `fanout_eq_slots_size`.
  - `Bridge.lean` — `freezeCNodeSlots`: a CNode's slot array read as its
    frozen radix tree (`CNodeRadix.ofCNodeCells`), parameter preservation theorems.
  - Re-export hub: `SeLe4n/Kernel/RadixTree.lean`.
- `SeLe4n/Kernel/SchedContext/` — scheduling context subsystem (WS-Z, v0.23.0–v0.23.20):
  - `Types.lean` — `SchedContextId`, `Budget`, `Period`, `Bandwidth`, `ReplenishmentEntry`, `SchedContext`, `SchedContextBinding` (unbound/bound/donated), BEq instances.
  - `Budget.lean` — CBS budget operations: `consumeBudget`, replenishment scheduling/processing, `cbsBudgetCheck`, `admissionCheck`.
  - `ReplenishQueue.lean` — sorted replenishment queue: `insert`, `popDue`, `remove`, `hasDue` with `pairwiseSortedBy` invariant.
  - `Operations.lean` — `schedContextConfigure` (invoked on a per-core SchedControl capability), `schedContextBind`, `schedContextUnbind`.
  - `PriorityManagement.lean` — D2: `setPriorityOp`, `setMCPriorityOp`, MCP authority validation, run queue migration on priority change.
  - `Invariant/Defs.lean` — `budgetWithinBounds`, `replenishmentListWellFormed`, `schedContextWellFormed`, `replenishmentAmountsBounded`, preservation proofs, bandwidth theorems.
  - `Invariant/Preservation.lean` — operation-level preservation theorems for Z5 operations.
  - `Invariant/PriorityPreservation.lean` — D2: transport lemmas, `authority_nonEscalation` proofs for priority ops.
  - Re-export hubs: `SeLe4n/Kernel/SchedContext/Invariant.lean`, `SeLe4n/Kernel/SchedContext.lean`.
- `SeLe4n/Kernel/API.lean` — syscall entry point and dispatch (WS-J1-C; extended WS-K-C/K-D/K-E v0.16.2–v0.16.4):
  - `syscallEntryChecked` — top-level register-sourced, flow-checked user-space entry point
    (the unchecked, boot-pinned `syscallEntry` retired at `v0.37.22`),
  - `lookupThreadRegisterContext` — TCB register context extraction,
  - `dispatchSyscallChecked` — routes decoded arguments through `SyscallGate`/`syscallInvokeTyped`,
  - `dispatchWithCapChecked` — per-syscall routing, flow-checked; `dispatchWithCap` is
    its unchecked specification tier, kept because the checked tier's proofs are built
    from it — per-syscall routing for all `SyscallId` variants
    (13 base + IPC compound + SchedContext + TCB/notification + the SM9
    declassification/audit family); accepts `SyscallDecodeResult` (WS-K-C);
    IPC message body population from decoded registers via `extractMessageRegisters`
    (WS-K-E); SchedContext ops via `dispatchCapabilityOnly` (WS-Z5). *(WS-Q1:
    `ServiceConfig`-sourced policy for service start/stop removed — registry-only model.)*
  - `syscallRequiredRight` — total mapping from `SyscallId` to `AccessRight`,
  - `lookupThreadRegisterContext_state_unchanged`,
  - **the capability-held guarantee on the live, flow-checked path the hardware takes**
    (WS-RR RR7.3): `dispatchSyscallChecked_requires_right` and
    `syscallEntryChecked_implies_capability_held`, parameterized over the
    *executing* core rather than the boot core, through the one typed gate
    `syscallInvokeTyped` every arm takes: lookup, then the capability's type,
    then its right (`dispatchSyscallChecked_type_before_rights`,
    `dispatchSyscallChecked_right_after_type`; spec §8.10.5b).
    `…_of_pre_state` restates it on the state the caller trapped in, and
    `Platform.FFI.syscallDispatchFromAbi_implies_capability_held` carries it to
    the exported seam,
  - 12 delegation theorems (WS-K-C/K-D/K-E): 4 CSpace + 3 lifecycle/VSpace +
    2 service + 3 IPC message population,
  - `dispatchWithCapChecked_layer2_decode_pure` (WS-K-F); the entry's bundle preservation
    `syscallEntryChecked_preserves_proofLayerInvariantBundle`.

### Model

- `SeLe4n/Model/Object.lean` (re-export hub)
  - `Object/Types.lean` — capability rights/targets, TCB structure + IPC state +
    intrusive queue link hooks (`queuePrev`/`queuePPrev`/`queueNext`), endpoint
    protocol fields, Notification, UntypedObject, `SyscallId` inductive (34
    modeled syscalls — 13 at WS-J1 — with round-trip/injectivity proofs), `MessageInfo` structure
    (seL4 message-info bit-field layout), `SyscallDecodeResult` with `msgRegs : Array RegValue` field (WS-J1-B; extended WS-K-A v0.16.0).
  - `Object/Structures.lean` — CNode `RHTable Slot Capability` verified Robin Hood
    hash table slot store (WS-G5, WS-N4), VSpaceRoot `Std.HashMap VAddr (PAddr × PagePermissions)`
    mapping store with O(1) lookup/map/unmap and W^X enforcement (WS-G6/WS-H11),
    `CdtNodeId` typed wrapper with full instance suite (WS-J1-F),
    `KernelObject` discriminated union.
  - `Object/DerivationLinks.lean` — the slot links' agreement with the
    derivation tree (`LinksAgree`), root chains included, and the link views
    of each tree write; `Object/DerivationOrder.lean` — the tree's preorder
    (`TreeOrder`), seL4's mapping-database list, kept by every tree write
    (ZA5.4 part 15).

- `SeLe4n/Model/State.lean`
  - `SystemState` (machine + object store + scheduler + IRQ handlers),
  - `SchedulerState.runQueue : RunQueue` — priority-bucketed run queue with O(1) bucket-precomputed `remove` (WS-G4),
  - `lookupObject` / `storeObject` / `setCurrentThread`,
  - `rewriteObject` / `updateTcb` / `updateSchedContext` / `withObjectStored` — the
    proof-carrying in-place rewrite (bookkeeping-neutral by theorem) and the pure
    store (v0.35.64),
  - `getTcbWitnessed?` / `getSchedContextWitnessed?` — the typed lookups carrying
    their own equation, the witness every in-place rewrite consumes (v0.35.65),
  - typed CSpace lookup/ownership helpers and supporting lemmas.

- `SeLe4n/Model/Fault.lean` (WS-RR RR4, v0.34.44)
  - `Fault` — seL4's `seL4_Fault_t`: `vmFault` (address, FSR, prefetch flag),
    `capFault` (capability address, receive-phase flag, lookup failure),
    `unknownSyscall` (syscall number), `userException` (number, code).
  - `FaultContext` — the register snapshot a handler needs to diagnose and
    restart (`faultIP`, `sp`, `lr`, `spsr`, an 8-register GPR window).  `spsr`
    is **outbound only**: it is reported to the handler and never written back,
    the fail-closed side of seL4's `sanitiseRegister`.
  - `ThreadFault` — the pair carried on `TCB.pendingFault` (seL4's `tcbFault`).
  - It lives in `Model/` rather than `Architecture/` because the TCB carries it
    and `Object/Types.lean` cannot import an architecture module — the split
    seL4 makes between `shared_types.bf` and its arch fault encoders.

- `SeLe4n/Model/IntermediateState.lean` (Q3-A)
  - `IntermediateState` — builder-phase state wrapping `SystemState` with four
    invariant witnesses (`allTablesInvExt`, `perObjectSlotsInvariant`,
    `perObjectMappingsInvariant`, `objectTypeMetadataConsistent`).
  - `mkEmptyIntermediateState` — empty state constructor.

- `SeLe4n/Model/Builder.lean` (Q3-B)
  - 7 builder operations for invariant-preserving state construction:
    `registerIrq`, `registerService`, `createObject`, `insertCap`,
    `markRunnable`, `withTaint`, `mapPage`.

### Scheduler subsystem

- `SeLe4n/Kernel/Scheduler/Invariant.lean`
  - M1 component invariants and scheduler bundle alias.
- `SeLe4n/Kernel/Scheduler/Operations.lean` (re-export hub)
  - `Operations/Selection.lean` — EDF predicates, thread selection, candidate ordering.
  - `Operations/Core.lean` — core transitions (`schedule`, `handleYield`, `timerTick`).
  - `Operations/Preservation.lean` — scheduler invariant preservation theorems.
- `SeLe4n/Kernel/Scheduler/PriorityInheritance/` — D4: Priority Inheritance Protocol (WS-AB, v0.24.8–v0.25.0):
  - `BlockingGraph.lean` — blocking relation, chain walk, `blockingAcyclic`, chain depth bounded by `objectIndex.length`.
  - `Compute.lean` — `computeMaxWaiterPriority`.
  - `Propagate.lean` — `updatePipBoostOnCore` (and `updatePipBoost`, its boot-core instance since v0.35.66), `propagatePriorityInheritance`, `revertPriorityInheritance`.
  - `Preservation.lean` — 16 frame lemmas (scheduler, IPC, cross-subsystem).
  - `BoundedInversion.lean` — `pip_bounded_inversion`, `wcrt_parametric_bound`, determinism.
- `SeLe4n/Kernel/Scheduler/Liveness/` — D5: Bounded Latency Theorem (WS-AB, v0.25.0–v0.25.1):
  - `TraceModel.lean` — `SchedulerStep` inductive, `SchedulerTrace`, query predicates.
  - `TimerTick.lean` — budget monotonicity, preemption bounds.
  - `Replenishment.lean` — CBS replenishment timing bounds.
  - `Yield.lean` — yield/rotation semantics, FIFO progress bounds.
  - `BandExhaustion.lean` — priority-band exhaustion analysis.
  - `DomainRotation.lean` — domain rotation bounds.
  - `WCRT.lean` — `wcrtBound_unfold` / `bounded_scheduling_latency_exists`: WCRT = D×L\_max + N×(B+P), PIP enhancement.

### Capability subsystem

- `SeLe4n/Kernel/Capability/Operations.lean`
  - CSpace transitions (`lookup`, `insert`, `mint`, `delete`, the local same-CNode `revoke`, `copy`, `move`).
  - Slot-keyed CDT integration (the slot is the derivation node, as seL4's `cte_t`): copy/mint/transfer add an edge between slots, move carries the source's edges to the destination, and delete splices the slot out.
- `SeLe4n/Kernel/Capability/FrameFinalise.lean`
  - The finalising delete and revoke the syscall arms dispatch. **`SyscallId.cspaceRevoke` (WS-RR RR8.16, `v0.35.190`)** runs `cspaceRevokeCdtFinalising`, seL4's `cteRevoke` since `v0.36.111` (WS-ZA ZA5.3 part 8): a loop (the delete loop `deleteLoopK`'s revoke phase, via `cspaceRevokePerformAt`; preemptible since `v0.37.116`) that deletes and finalises the source's first CDT child until it has none. Its preservation is one argument over chains of finalising deletes (`FinalisingDeleteChain`, `cspaceRevokeCdtFinalising_closed`). The general revocation it replaced (`cspaceRevokeCdt`, its scaffold and its strict, streaming and transactional variants) was removed in the same change.
- `SeLe4n/Kernel/Capability/Invariant.lean` (re-export hub)
  - `Invariant/Defs.lean` — core invariant definitions, transfer theorems, depth consistency; AN4-F.4 `RetypeTarget` subtype + `cleanupHookDischarged` predicate; AN4-F.5 `CapabilityInvariantBundle` named-projection structure + bridge + `@[simp]` abbrevs.
  - `Invariant/Authority.lean` — authority reduction, attenuation, badge routing consistency.
  - `Invariant/Preservation.lean` — thin re-export hub after AN4-F.3 split (42 LOC).
  - `Invariant/Preservation/Insert.lean` — `cspaceLookupSlot` / `cspaceInsertSlot` / `cspaceMint` base preservation.
  - `Invariant/Preservation/Delete.lean` — `cspaceDeleteSlotCore` / `cspaceDeleteSlot` / `cspaceRevoke` base preservation.
  - `Invariant/Preservation/CopyMoveMutate.lean` — `cspaceCopy` / `cspaceMove` / `cspaceMintWithCdt` / `cspaceMutate` preservation.
  - `Invariant/Preservation/EndpointReplyAndLifecycle.lean` — `endpointReply` + `coreIpcInvariantBundle` preservation cluster (the in-place retype's left with it at `v0.36.125`).
  - `Invariant/Preservation/BadgeIpcCapsAndCdtMaps.lean` — Mint / Mutate badge preservation + `ipcTransferSingleCap` / `ipcUnwrapCaps` variants + CDT composition witnesses.
- **WS-N modules** (v0.17.0–v0.17.5, **PORTFOLIO COMPLETE**):
  - `SeLe4n/Kernel/RobinHood/Core.lean` — Robin Hood hash table types (`RHEntry`, `RHTable`), fuel-bounded operations (`insert`, `get?`, `erase`, `fold`, `resize`), `GetElem?`/`Membership` instances. 379 LoC. **N1 COMPLETED** (v0.17.1).
  - `SeLe4n/Kernel/RobinHood/Bridge.lean` — Kernel API bridge: `Inhabited`/`BEq` instances, 12 bridge lemmas, `filter`/`ofList` support. ~860 LoC. **N3 COMPLETED** (v0.17.3).
  - `SeLe4n/Kernel/RobinHood/Invariant/Defs.lean` — `distCorrect`/`noDupKeys`/`probeChainDominant` predicates, `invExt` bundle. 79 LoC.
  - `SeLe4n/Kernel/RobinHood/Invariant/Preservation.lean` — WF/distCorrect/noDupKeys/PCD preservation through all ops, modular arithmetic helpers, relaxedPCD framework. ~2,400 LoC.
  - `SeLe4n/Kernel/RobinHood/Invariant/Lookup.lean` — Lookup correctness: `get_after_insert_eq/ne`, `get_after_erase_eq/ne`. ~2,150 LoC.
  - `SeLe4n/Kernel/RobinHood/Invariant.lean` — Re-export hub. **N2 COMPLETED** (v0.17.2).
  - `SeLe4n/Kernel/RobinHood.lean` — Re-export hub.
  - `tests/RobinHoodSuite.lean` — 12 standalone + 6 integration tests. **N5 COMPLETED** (v0.17.5).
  - See [WS-N workstream plan](../dev_history/audits/AUDIT_v0.17.0_IPC_CAPABILITY_WORKSTREAM_PLAN.md) for full architecture and 122-subtask breakdown.
- **WS-Q4 modules** (v0.17.10, **Q4 COMPLETED**):
  - `SeLe4n/Kernel/RadixTree/Core.lean` — `extractBits` bit extraction, `CNodeRadix` flat radix array type, O(1) lookup/insert/erase, fold/toList/size. ~164 LoC.
  - `SeLe4n/Kernel/RadixTree/Invariant.lean` — 12+ correctness proofs: lookup roundtrip, WF preservation, parameter invariance. ~203 LoC.
  - `SeLe4n/Kernel/RadixTree/Bridge.lean` — `freezeCNodeSlots` (a CNode's slot array as its frozen radix tree), parameter preservation.
  - `SeLe4n/Kernel/RadixTree.lean` — Re-export hub.
- **WS-M audit** (v0.16.13–v0.17.0, **PORTFOLIO COMPLETE**): end-to-end audit identified 14 findings across Operations (740 LoC), Defs (741 LoC), Authority (634 LoC), and Preservation (1,383 LoC). Phase 1 (WS-M1, v0.16.14): proof strengthening — `resolveCapAddress_guard_match`, `cdtMintCompleteness`, `addEdge_preserves_edgeWellFounded_fresh`, `cspaceRevokeCdt_swallowed_error_consistent`. Phase 2 (WS-M2, v0.16.15): performance optimization — M2-A fused revoke (`revokeAndClearRefsState` single-pass), M2-B CDT `parentMap` index for O(1) `parentOf` lookup, M2-C reply lemma extraction and new field preservation lemmas for NI proofs; `parentMapConsistent` runtime check; findings M-P01/P02/P03/P05 resolved. Phase 3 (WS-M3, v0.16.17): IPC capability transfer completed — `CapTransferResult`/`CapTransferSummary` types, `ipcTransferSingleCap`/`ipcUnwrapCaps` operations with preservation proofs, `endpointSendDualWithCaps`/`endpointReceiveDualWithCaps`/`endpointCallWithCaps` wrappers, `decodeExtraCapAddrs`/`resolveExtraCaps` API wiring, `DerivationOp.ipcTransfer` CDT variant, IPC invariant preservation proofs for all wrappers, `ipcUnwrapCaps_preserves_capabilityInvariantBundle_noGrant`, 4 test scenarios (basic, no-grant, full-CNode, badge+cap combined). Resolves M-D01/M-T03 (L-T03). Phase 4 (WS-M4, v0.16.18): test coverage expansion — 8 new test scenarios addressing M-T01/M-T02. Phase 5 (WS-M5, v0.16.19–v0.17.0): streaming BFS optimization — `processRevokeNode` shared helper (DRY), `streamingRevokeBFS`/`cspaceRevokeCdtStreaming` operations, `processRevokeNode_preserves_capabilityInvariantBundle` shared proof, 4 test scenarios; resolves M-P04. See [workstream plan](../dev_history/audits/AUDIT_v0.16.13_CAPABILITY_SUBSYSTEM_WORKSTREAM_PLAN.md).

### IPC subsystem

- `SeLe4n/Kernel/IPC/Operations.lean` (re-export hub)
  - `Operations/Endpoint.lean` — core endpoint/notification transition ops.
  - `Operations/SchedulerLemmas.lean` — scheduler preservation + store lemmas.
- `SeLe4n/Kernel/IPC/DualQueue.lean` (re-export hub)
  - `DualQueue/Core.lean` — intrusive dual-queue operations (`sendDual`, `receiveDual`, `call`, `reply`, `replyRecv`),
    queue link infrastructure (`PopHead`, `Enqueue`, `RemoveDual`),
    `blockedOnCall` state for call/reply semantics (WS-H1),
    reply-target scoping in `endpointReply`/`endpointReplyRecv` (WS-H1/M-02).
  - `DualQueue/Transport.lean` — transport/preservation theorems for dual-queue operations.
- `SeLe4n/Kernel/IPC/Invariant.lean` (re-export hub)
  - `Invariant/Defs.lean` — endpoint + IPC invariant definitions,
    5-conjunct scheduler-coherence contract predicates (`ipcSchedulerContractPredicates`),
    notification well-formedness.
  - `Invariant/EndpointPreservation.lean` — endpoint preservation proofs.
  - `Invariant/CallReplyRecv.lean` — call/replyRecv compound preservation proofs.
  - `Invariant/NotificationPreservation.lean` — notification preservation proofs.
  - `Invariant/QueueNoDup.lean` — V3-K: no self-loops, send/receive head disjointness.
  - `Invariant/QueueMembership.lean` — V3-J: queue membership consistency proofs.
  - `Invariant/QueueNextBlocking.lean` — V3-J-cross: queueNext blocking consistency proofs.
  - `Invariant/Structural.lean` — `dualQueueSystemInvariant` with `intrusiveQueueWellFormed`,
    `tcbQueueLinkIntegrity` (WS-H5), `ipcStateQueueConsistent` (WS-L3),
    `ipcInvariantFull` composition theorems (9 conjuncts at WS-L3; 20 today,
    the first 15 forming `ipcInvariantCore` — `IPC/Invariant/Defs.lean`).

**WS-RR RR4 fault IPC** (v0.34.44) — a fault is delivered, never returned:

- `SeLe4n/Kernel/IPC/Operations/Fault.lean` (production) — `resolveFaultHandler`
  (the `TCB.faultHandler` CPtr resolved through the thread's own CSpace, gated
  on seL4's `sendFaultIPC` predicate — send, and grant **or** grant-reply),
  `faultMessage`, the `FaultDisposition` pair, and the state writes
  `recordPendingFault` / `faultSuspend` / `faultAbandon` / `applyFaultRestart`;
  §7 (PR #887 review round): `setThreadFaultHandlerOp` — seL4 `TCB_SetSpace`'s
  `fault_ep`, the field's only writer, validated through the *target's* CSpace at
  set time — and `retirePendingFaultForResume`, seL4's `restart` for a
  double-faulted thread, which the `.tcbResume` arm runs first.
- `SeLe4n/Kernel/IPC/CrossCore/Fault.lean` (production) — `faultDeliverOnCore`
  (and its `endpointFlowGate`-checked wrapper `faultDeliverOnCoreChecked`, §5,
  the arm the live fault entry calls), plus the reply seam
  `replyTransferOnCore` (§4) — seL4's `doReplyTransfer` branch on the answered
  thread's `pendingFault`, which both live `.reply` dispatch arms route through,
  because a fault handler answers with the ordinary reply syscall and nothing
  else.  `.replyRecv` does not route through it yet (registered debt, RR7).  The delivery composes the **live** `.call` chain
  (`endpointCallCrossCoreDispatch`) so a passive fault handler receives the
  faulting thread's SchedContext donation, and `faultReplyOnCore`, which
  composes the `.reply` chain and applies the decoded outcome.  There is
  deliberately no bootCore-pinned `faultDeliver`: it would be a *second* fault
  delivery that could diverge from the per-core one.
- `SeLe4n/Kernel/IPC/Invariant/FaultProgress.lean` (production) — the phase's
  flagship `faultDeliverOnCore_not_dispatchable`: after delivery the faulting
  thread is on no core's run queue and is no core's current thread, on **both**
  dispositions.
- `SeLe4n/Kernel/IPC/Invariant/FaultPreservation.lean` (staged with the `.call`
  chain's bundle) — `faultDeliverOnCore_preserves_ipcInvariantFull` and
  `faultReplyOnCore_preserves_ipcInvariantFull`, each under pre-state
  hypothesis packs in the RR3 de-threading discipline.
- `SeLe4n/Kernel/InformationFlow/FaultFlow.lean` (staged) — the
  non-interference half: the message-independence theorems (a fault message is
  a function of the faulting thread's *own* syndrome and register context and
  transfers no capabilities, so the `.grant` right its handler capability must
  carry is inert on it) and the projection lemmas that make a high thread's
  fault invisible to a low observer.  The flow **gate** is not here:
  `faultDeliverOnCoreChecked` is the arm `Kernel/FaultEntry.lean` calls, so it
  is production in `IPC/CrossCore/Fault.lean` §5 — a gate reachable only from a
  staged module is a gate the kernel does not apply.  Its denied arm takes the
  fail-closed suspend rather than an error return, which is why gating the live
  entry costs neither the RR4.19 progress theorem nor the IPC bundle.

**WS-L optimizations** (v0.16.9–v0.16.13): IPC hot-path performance — eliminated
4 redundant TCB lookups by passing pre-dequeue TCB from `endpointQueuePopHead`
and adding `_fromTcb` variants for `storeTcbIpcState`/`storeTcbIpcStateAndMessage`.
22 new queue-consistency theorems (WS-L3). HashMap.fold migration (WS-L2).

**WS-AD/AD2 code quality** (v0.25.12): Added `endpointQueuePopHeadFresh`
convenience wrapper returning the post-state TCB with cleared queue links,
avoiding the stale-snapshot footgun (F-02). Staleness annotations added at all
call sites. CapTransfer module docstring enhanced with F-03 error-to-noSlot
conversion documentation. **Note**: `endpointQueuePopHeadFresh` was removed
in WS-AJ/AJ1-E (L-02) as dead code — never adopted by any caller.

**WS-AJ/AJ1 IPC & lifecycle correctness** (v0.28.0 audit): `cleanupDonatedSchedContext`
error propagation (M-14), `blockedOnReplyHasTarget` invariant predicate (M-04),
pre-send receiver linking cross-references (M-02), reply/replyRecv conditional
equivalence theorems (M-01), error asymmetry documentation (L-18).

### Lifecycle subsystem

- `SeLe4n/Kernel/Lifecycle/Operations.lean` — thin re-export hub after AN4-G.5 split (~54 LOC).
  - `Operations/Cleanup.lean` — cleanup primitives (`lifecycleRetypeAuthority`, `removeThreadFromQueue`, `spliceOutMidQueueNode`, `removeFromAll{Endpoint,Notification}Queues`, `cleanupDonatedSchedContext`, `cleanupTcbReferences`, and since `v0.35.164` the per-core donation-cancellation arms `cancelBoundDonationOnCore` / `cancelDonatedDonationOnCore` with their dispatcher `cancelDonationArmOnCore`, run by the destroy path and pinned to the suspend's G3).
  - `Operations/CleanupPreservation.lean` — cleanup preservation theorems, `detachCNodeSlots`, `lifecyclePreRetypeCleanup` (the destroy cleanup, kept with no live caller since `v0.36.125`), AN4-G.2 `lifecycleCleanupPipeline` wrapper.
  - `Operations/ScrubAndUntyped.lean` — `CarveRequest` (every object kind, at seL4's size and alignment), `UntypedStage`, `untypedRetypeObject` + capacity / freshness / alignment / per-kind / authority-first theorems.
  - `Operations/RetypeWrappers.lean` — the ASID shootdown round fold and the carve-scrub cache-maintenance discharge (the in-place retype's production wrappers were deleted at `v0.36.125`).
- `SeLe4n/Kernel/Lifecycle/Suspend.lean` — D1: `suspendThread`/`resumeThread` with run-queue cleanup and state transitions.
- `SeLe4n/Kernel/Lifecycle/Invariant.lean`
  - step-3 lifecycle invariant components and bundle layering,
  - AN4-B (H-03): the redundant `lifecycleIdentityNoTypeAliasConflict` conjunct (derivable in one step from `lifecycleIdentityTypeExact` via lookup determinism) was removed; `lifecycleIdentityAliasingInvariant` is now an `abbrev` for the exactness witness. The capability-reference side of the bundle was retired at v0.35.78 — every predicate in it was stated over a reader that read the object store, so each was a tautology — and `lifecycleInvariantBundle` is the exactness witness alone.
- `SeLe4n/Kernel/Lifecycle/Invariant/SuspendPreservation.lean` — D1: transport lemmas for suspend/resume across all subsystem invariants.

### Service subsystem *(seLe4n extension — not present in seL4)*

The service registry is a **seLe4n-specific extension** with no analogue in
real seL4, which delegates services entirely to user-level components.  The
kernel keeps no service table: a registration is recorded on the endpoint that
serves it, and the registry is read off the endpoints (`SystemState.serviceRegistry`,
since `v0.36.159`).  There is no dependency graph (removed at
`v0.36.145`): isolation between services comes from capabilities, and
dependency policy belongs to a user-level service manager.  See
`Service/Operations.lean` for the design rationale; the registry's specification
and its non-interference status are in
[`docs/spec/SELE4N_SPEC.md`](../spec/SELE4N_SPEC.md) §11.2.

- `SeLe4n/Kernel/Service/Operations.lean` (re-export hub)
  - `Registry.lean` — `registerService`, `revokeService` and the lookups
    (`lookupServiceByRecordedRegistration`, which the kernel runs, and the
    specification fold `lookupServiceByCap`).
- `SeLe4n/Kernel/Service/Interface.lean` — the registry's types
  (`ServiceRegistration`, interface specifications), imported by the model.
  *(WS-Q1: `serviceStart`/`serviceStop`/`serviceRestart` lifecycle transitions removed.)*
- `SeLe4n/Kernel/Service/Invariant.lean` (re-export hub)
  - `Registry/Invariant.lean` — `registryInvariant` and its preservation by
    register and revoke.

### Architecture subsystem

- `SeLe4n/Kernel/Architecture/Assumptions.lean`
  - named architecture-facing assumption interfaces and contract references,
  - `ExtendedBootBoundaryContract` with platform boot fields (entry level, MMU state, DTB location).
- `SeLe4n/Kernel/Architecture/Adapter.lean`
  - deterministic adapter entrypoints (`adapterAdvanceTimer`, `adapterReadMemory`, `adapterWriteMemory`)
    with bounded failure mapping for invalid/unsupported contexts.
- `SeLe4n/Kernel/Architecture/VSpace.lean`
  - VSpace address-space operations (`vspaceMapPage`, `vspaceUnmapPage`, `vspaceLookup`),
    ASID root resolution via O(1) `asidTable` HashMap lookup (WS-G3), and page-table management.
- `SeLe4n/Kernel/Architecture/VSpaceBackend.lean` *(H3-prep)*
  - `VSpaceBackend` typeclass abstracting page map/unmap/lookup with round-trip obligations,
  - `hashMapVSpaceBackend` instance: the current `HashMap`-backed `VSpaceRoot` satisfying the interface.
- `SeLe4n/Kernel/Architecture/VSpaceInvariant.lean`
  - VSpace invariant bundle (5-conjunct: `vspaceAsidRootsUnique`, `vspaceRootNonOverlap`, `asidBindingsConsistent`, `wxExclusiveInvariant`, `boundedAddressTranslation`),
    success-path and error-path preservation theorems,
    round-trip correctness theorems (`vspaceLookup_after_map`, etc.).
- `SeLe4n/Kernel/Architecture/TlbModel.lean`
  - Abstract TLB model (`TlbEntry`, `TlbState`), flush operations (`adapterFlushTlb`, `adapterFlushTlbByAsid`, `adapterFlushTlbByVAddr`),
    `tlbConsistent` invariant with flush-restoration theorems, cross-ASID isolation proof.
- `SeLe4n/Kernel/Architecture/CacheModel.lean` *(AG8-B v0.26.9)*
  - Cache coherency model: `CacheLineState` (invalid/clean/dirty), `CacheState`
    with D-cache/I-cache function fields. Operations: `dcClean`, `dcInvalidate`,
    `dcCleanInvalidate`, `icInvalidateAll`, `dcZeroByVA`. 17 preservation theorems.
- `SeLe4n/Kernel/Architecture/Fault.lean` *(WS-RR RR4, v0.34.44)*
  - The synchronous-exception syndrome layer, moved down out of the staged
    `ExceptionModel.lean` so it sits **below** `Kernel/API.lean` in the import
    order and can reach hardware: `SynchronousExceptionClass`,
    `ExceptionContext`, `extractExceptionClass` (ESR_EL1 EC, bits [31:26])
    and the total
    `classifySynchronousException`.
  - `faultOfExceptionContext` — the class **plus** the syndrome and fault
    address become a `Model.Fault`.  It reads `ExceptionContext`, not
    `SynchronousExceptionClass`, because that inductive is nullary: a
    class-to-fault map could only invent the address a VM-fault message must
    carry.
  - The wire format at seL4 parity: `faultLabel` (`seL4_Fault_tag`: nullFault
    0, capFault 1, unknownSyscall 2, userException 3, vmFault 6),
    `faultMessageLength` (4 / 4 / 13 / 5), `encodeFault` / `decodeFault` with
    `decodeFault_encodeFault` round-tripping and a within-budget theorem.
  - `decodeFaultReply` — seL4's `handleFaultReply` arm for arm, yielding
    `.restart frame` or `.abandon`.
- `SeLe4n/Kernel/Architecture/RegisterDecode.lean` *(WS-J1-B v0.15.5; extended WS-K-A v0.16.0, WS-K-E v0.16.4, WS-K-F v0.16.5, AK4-A v0.29.8)*
  - Total, deterministic decode functions from raw register words to typed kernel
    references (`decodeCapPtr`, `decodeMsgInfo`, `decodeSyscallId`,
    `decodeSyscallArgs`), round-trip lemmas, determinism theorem.
  - WS-K-A: `decodeSyscallArgs` populates `SyscallDecodeResult.msgRegs` from
    layout's message registers via `Array.mapM`;
    `decode_components_roundtrip` (3-conjunct, W3-H simplified from 4).
  - WS-K-E: `extractMessageRegisters` extracts `Array RegValue` for
    IPC message population with triple bound (S4-D: preserves typed wrapper); `extractMessageRegisters_length`,
    `extractMessageRegisters_ipc_bounded`, `extractMessageRegisters_deterministic`.
  - WS-K-F: `extractMessageRegisters_roundtrip` closes layer-1 extraction
    round-trip gap.
  - AK4-A (R-ABI-C01): `decodeSyscallArgsFromState` — state-aware wrapper
    around `decodeSyscallArgs` that merges IPC-buffer overflow slots into
    `msgRegs` when `msgInfo.length > inlineCount`. Substantive preservation
    theorems: `decodeSyscallArgsFromState_header_preserved` (capAddr, msgInfo,
    syscallId), `decodeSyscallArgsFromState_size_invariant` (msgRegs.size =
    inlineCount + overflowCount). `syscallEntryChecked` uses the state-aware
    decoder to unblock 5-arg syscalls.
- `SeLe4n/Kernel/Architecture/SyscallArgDecode.lean` *(WS-K-B v0.16.1; extended WS-K-F v0.16.5)*
  - Per-syscall typed argument decode layer (layer 2 of two-layer decode).
    7 argument structures (`CSpaceMintArgs`, `CSpaceCopyArgs`, `CSpaceMoveArgs`,
    `CSpaceDeleteArgs`, `UntypedRetypeArgs`, `VSpaceMapArgs`, `VSpaceUnmapArgs`),
    7 total decode functions via shared `requireMsgReg` helper, 7 determinism
    theorems, 7 error-exclusivity theorems.
  - WS-K-F: 7 encode functions, 7 round-trip theorems (`rcases + rfl`),
    `decode_layer2_roundtrip_all` composed conjunction. Zero sorry/axiom.
- `SeLe4n/Kernel/Architecture/IpcBufferRead.lean` — AK4-A (R-ABI-C01, v0.29.8): pure read-only `ipcBufferReadMr` helper that resolves the caller's IPC-buffer VAddr through the thread's VSpace and returns the `UInt64` at overflow slot `idx`. All failure modes (missing TCB, missing VSpaceRoot, unmapped VAddr, out-of-range index) collapse into `KernelError.invalidMessageInfo` at the decode boundary. Used by `decodeSyscallArgsFromState` (RegisterDecode.lean) for the two production 5-arg syscalls (`serviceRegister`, `schedContextConfigure`). NI-safety witness: `ipcBufferReadMr_reads_only_caller_tcb` proves the read scope is exclusively the caller's own TCB + VSpace.
- `SeLe4n/Kernel/Architecture/IpcBufferValidation.lean` — D3: `setIPCBufferOp` with VSpace bounds checking, page permission validation, determinism and frame lemmas.
- `SeLe4n/Kernel/Architecture/ExceptionModel.lean` — AG3-C/F: ARM64 exception types (synchronous/irq/fiq/serror), ESR_EL1 classification, exception dispatch routing SVC→`syscallEntryChecked` and faults→`faultDeliverOnCoreChecked` under a caller-supplied labeling context. AG5-G: interrupt-disabled region atomicity proofs (`saveOutgoingContext`, `restoreIncomingContext`, `setCurrentThread`, `interruptDispatchSequence` preservation of `interruptsEnabled`).
- `SeLe4n/Kernel/Architecture/InterruptDispatch.lean` — AG3-D: GIC-400 interrupt dispatch model (`InterruptId := Fin 320`, `acknowledgeInterrupt`/`endOfInterrupt`/`handleInterrupt`/`interruptDispatchSequence`). AG5-E: `timerInterruptHandler`, `handleInterrupt_timer` theorem. AI2-A: EOI always sent on error path; `interruptDispatchSequence_always_ok` theorem.
- `SeLe4n/Kernel/Architecture/TimerModel.lean` — AG3-E: Hardware timer model (54 MHz RPi5, monotonicity proof). AG5-E: `TimerInterruptBinding` structure with `handleTimerInterrupt`, 4 preservation theorems.
- `SeLe4n/Kernel/Architecture/Invariant.lean`
  - `proofLayerInvariantBundle` connecting adapter assumptions to theorem-layer invariants,
    composed preservation hooks for success and failure paths.
  - `registerDecodeConsistent` predicate bridging decode layer to kernel object
    store validity (WS-J1-D).

### Platform layer

- `SeLe4n/Platform/Contract.lean`
  - `PlatformBinding` typeclass: formal interface for hardware targets bundling
    `MachineConfig`, `RuntimeBoundaryContract`, `BootBoundaryContract`, and
    `InterruptBoundaryContract`.
- `SeLe4n/Platform/Boot.lean`
  - `PlatformConfig`, `IrqEntry`, `ObjectEntry`, `bootFromPlatform` boot
    sequence from platform configuration to `IntermediateState`. Master validity
    theorem `bootFromPlatform_valid`, determinism proof `bootFromPlatform_deterministic`,
    empty-config identity `bootFromPlatform_empty`. (WS-Q3-C)
- `SeLe4n/Platform/Boot/CapabilityLinks.lean`
  - `linkBootCapabilities`, the started boot's last stage: links every
    configured capability into the derivation tree, a thread's space slots
    derived from the CNode slot naming the same object, and proves the linked
    state's shape (`linkBootCapabilities_bootLinkedShape`). (ZA5.4 part 15)
- `SeLe4n/Platform/Sim/{RuntimeContract,BootContract,Contract}.lean`
  - Simulation platform binding (`SimPlatform`) with permissive/restrictive
    runtime contracts, trivially-true boot and interrupt contracts, and an
    idealized 64-bit machine config. Used by trace harnesses and test suites.
- `SeLe4n/Platform/RPi5/{Board,RuntimeContract,BootContract,Contract}.lean`
  - Raspberry Pi 5 platform binding (`RPi5Platform`) with BCM2712 memory map,
    GIC-400/ARM Generic Timer constants, ARM64 machine config (64-bit, 48-bit
    VA, 40-bit PA — the Cortex-A76's `PARange`, corrected from `44` by the
    v0.36.2 audit — 4 KiB pages, 16-bit ASID), and RAM-only memory access
    contract. Boot and interrupt contracts are H3-prep stubs.

### Information-flow subsystem

- `SeLe4n/Kernel/InformationFlow/Policy.lean`
  - security label type (`Confidentiality`, `Integrity`, `SecurityLabel`),
    policy lattice (`securityFlowsTo`) with algebraic lemmas (refl, trans),
    N-domain `SecurityDomain`/`DomainFlowPolicy`, BIBA lattice alternatives,
    `DeclassificationPolicy` with enforcement operation (WS-H10).
- `SeLe4n/Kernel/InformationFlow/Projection.lean`
  - observer projection helpers, `ObservableState` with 11 fields including
    domain-gated `machineRegs` (WS-H10), domain timing metadata
    (`domainTimeRemaining`, `domainScheduleIndex`, WS-H8), `memory`, and
    the `lowEquivalent` relation scaffold with refl/symm/trans.
- `SeLe4n/Kernel/InformationFlow/Enforcement.lean` (re-export hub)
  - `Enforcement/Wrappers.lean` — 7 policy-checked wrappers (`endpointSendDualChecked`,
    `endpointReceiveDualChecked`, `cspaceMintChecked`, `cspaceCopyChecked`,
    `cspaceMoveChecked`, `notificationSignalChecked`, `registerServiceChecked`)
    wiring `securityFlowsTo` policy into enforcement boundaries.
  - `Enforcement/Soundness.lean` — correctness theorems, soundness proofs,
    declassification.
- `SeLe4n/Kernel/InformationFlow/Invariant.lean` (re-export hub)
  - `Invariant/Helpers.lean` — shared NI proof infrastructure.
  - `Invariant/Operations.lean` — 80 NI preservation theorems covering >80% of
    kernel operations (WS-H9/H10 and subsequent workstreams).
  - `Invariant/Composition.lean` — the `NonInterferenceStep` inductive
    (WS-J1-D: `syscallDecodeError`, `syscallDispatchHigh`;
    WS-K-G: `lifecycleRevokeDeleteRetype`);
    `composedNonInterference_trace`; `declassifyStore_NI`;
    `InformationFlowConfigInvariant` bundle.

### Testing modules

- `SeLe4n/Testing/StateBuilder.lean`
  - test-state construction helpers for building valid `SystemState` values.
- `SeLe4n/Testing/RuntimeContractFixtures.lean`
  - runtime-contract fixtures with accept/deny policies for architecture adapter testing.
- `SeLe4n/Testing/InvariantChecks.lean`
  - executable invariant-checking logic for trace harness validation.
- `SeLe4n/Testing/MainTraceHarness.lean`
  - scenario execution engine used by `Main.lean` for trace output and fixture comparisons.

### API + executable

- `SeLe4n/Kernel/API.lean`
  - Unified public API with two layers: (1) raw internal kernel operations
    for trusted kernel paths, and (2) the capability-gated dispatch pipeline
    (`SyscallGate` → `syscallResolveCap` → `syscallInvokeTyped` → `dispatchWithCapChecked`)
    that models the seL4 CSpace-lookup + rights-check pattern for user-space
    invocations, with 3 soundness theorems. (The WS-H15c-era `api*` wrapper
    layer was removed in S5-A; the pipeline is the single dispatch surface.)
- `Main.lean`
  - concrete scenario execution and trace output validated by fixture checks.

## 3. Dependency flow

Conceptual dependency direction:

`Prelude/Machine` → `Model` → `Scheduler/Capability/IPC/Lifecycle/Service transitions` → `Architecture/InformationFlow` → `Invariant composition` → `API` → `Main trace`

### 3.1 Audit-focused dependency diagram (current state)

```text
SeLe4n.lean
└── Kernel/API.lean
    ├── Prelude.lean
    ├── Machine.lean
    ├── Model/Object.lean
    ├── Model/State.lean
    ├── Kernel/Scheduler/{Operations,Invariant}.lean
    ├── Kernel/Capability/{Operations,Invariant}.lean
    ├── Kernel/IPC/{Operations,Invariant}.lean
    ├── Kernel/Lifecycle/{Operations,Invariant}.lean
    ├── Kernel/Service/{Operations,Invariant}.lean
    ├── Kernel/Architecture/{Assumptions,Adapter,VSpace,VSpaceBackend,VSpaceInvariant,Invariant}.lean
    └── Kernel/InformationFlow/{Policy,Projection,Enforcement,Invariant}.lean
├── Platform/Contract.lean
├── Platform/Boot.lean
├── Platform/Sim/{RuntimeContract,BootContract,Contract}.lean
└── Platform/RPi5/{Board,RuntimeContract,BootContract,Contract}.lean
```

### 3.2 Mermaid graph (documentation source of truth)

```mermaid
graph TD
  P[Prelude + Machine + MachineConfig] --> M[Model Object/State]
  M --> S[Scheduler]
  M --> C[Capability]
  M --> I[IPC]
  S --> B[Bundle Composition]
  C --> B
  I --> B
  B --> L[Lifecycle]
  L --> V[Service]
  V --> A[Architecture Assumptions/Adapter/VSpace/VSpaceBackend]
  M --> IF[InformationFlow Policy/Projection/Enforcement]
  IF --> IFI[InformationFlow Invariant]
  A --> AI[Architecture Invariant]
  AI --> X[API + Main executable traces]
  IFI --> X
  A --> PL[Platform Contract/Sim/RPi5]
  PL --> X
```

This direction should be preserved to prevent proof cycles and maintain module readability.

## 4. Cross-cutting architectural rules

1. transition behavior must be deterministic and explicit,
2. invariant components should be named and localized,
3. bundle composition should remain additive,
4. theorem naming should remain discoverable,
5. docs and fixtures should evolve with semantics in the same change set.
