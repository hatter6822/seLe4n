# Project Design Deep Dive

This chapter explains the design decisions that shape seLe4n and distinguish it from both seL4 and other verification projects. Each decision is motivated by a concrete engineering trade-off.

## 1. Core design principles

### 1.1 Deterministic transition semantics

Every kernel operation is a pure function that returns an explicit result — either a success value or a typed error. There are no partial functions, no silent failures, no undefined behavior.

- **Every error path is a modeled path.** An invalid capability lookup returns `capNotFound`, not an unhandled `none`.
- **Proofs cover failure paths.** Error-case preservation theorems confirm that failed operations leave state unchanged.
- **Executable traces are complete.** `Main.lean` exercises both success and failure paths, and the Tier 2 fixture locks expected output.

In seL4, some error conditions are handled by C-level assertions or undefined behavior. seLe4n eliminates this gap — the Lean type-checker enforces totality.

### 1.2 Local-first theorem layering

For any transition `t`, the proof strategy follows a strict order:

1. Prove `t` preserves each local invariant component (e.g., `schedulerWellFormed`).
2. Prove the local facts compose into the subsystem bundle (e.g., `schedulerInvariantBundle`).
3. Prove the subsystem bundles compose into the cross-subsystem bundle (e.g., `kernelInvariant`).

Adding a new invariant component only requires re-proving the local-to-bundle step. When WS-H4 extended `capabilityInvariantBundle` from a 4-tuple to a 7-tuple, scheduler and IPC proofs were untouched.

### 1.3 Compositional invariant architecture

Monolithic invariants are brittle. seLe4n decomposes invariants into named components:

```
schedulerInvariantBundle =
  queueCurrentConsistent ∧ runQueueUnique ∧ currentThreadValid
-- (timeSlicePositive and the domain conjuncts live in the Full bundle)

capabilityInvariantBundle =
  cspaceLookupSound ∧ cdtCompleteness ∧ cdtAcyclicity ∧ ...
```

Each component has a clear semantic meaning. Bundle composition is explicit and verified by Tier 3 anchor checks.

### 1.4 Executable evidence as a contract

`Main.lean` is not a demo — it is a regression surface. The trace harness constructs a realistic kernel state, exercises scheduler/capability/IPC/lifecycle/VSpace/service operations, and produces deterministic output. Tier 2 checks compare this output against `tests/fixtures/main_trace_smoke.expected` as a sequence — line for line, in order, so a duplicated or reordered line fails the gate.

Every claimed semantic property has both a theorem (machine-checked) and a runtime witness (fixture-checked). If a refactor changes behavior, the fixture breaks before the PR lands.

### 1.5 Register decode boundary — type-safe syscall argument parsing

On real ARM64 hardware, syscall arguments arrive in general-purpose registers (x0–x7). The kernel must decode these raw untrusted values into typed kernel identifiers before any authority check can proceed. seLe4n models this boundary explicitly with `RegisterDecode.lean`:

- **Total decode functions** return `Except KernelError` — no partial functions at the syscall boundary.
- **Round-trip lemmas** prove that encoding then decoding recovers the original value for all three decode components: `decodeCapPtr_roundtrip`, `decodeSyscallId_roundtrip`, `decodeMsgInfo_roundtrip` (bitwise proof via `Nat.testBit` extensionality over seL4 message-info bit-field layout). The composite `decode_components_roundtrip` theorem proves all three round-trips hold simultaneously. The underlying `MessageInfo.encode_decode_roundtrip` proves the bit-field extraction at the type level.
- **Determinism theorem** proves decode of identical register states produces identical results.
- **Error exclusivity** theorems map each error variant to exactly one failure mode (`decodeSyscallId_error_iff`, `decodeMsgInfo_error_iff`).
- **Platform-configurable layout** via `SyscallRegisterLayout` — the ARM64 default maps x0=capPtr, x1=msgInfo, x2–x5=msgRegs, x7=syscallNum.

This closes the gap between machine registers and kernel transitions: nothing happens at the syscall boundary that isn't either proved or explicitly modeled as an error. The module is self-contained (no kernel subsystem imports), ensuring the decode layer cannot accidentally depend on kernel state it's supposed to validate.

### 1.6 Two-layer syscall argument decode (WS-K)

The syscall boundary uses a two-layer decode architecture that converts raw ARM64 register values into typed kernel arguments:

**Layer 1 — RegisterDecode.lean:** Converts the raw register file (x0–x7) into a flat `SyscallDecodeResult` containing `capAddr : CPtr`, `msgInfo : MessageInfo`, `syscallId : SyscallId`, and `msgRegs : Array RegValue`. This layer handles architecture-specific register layout via `SyscallRegisterLayout` and provides total decode with explicit `Except` errors. Round-trip, determinism, and error-exclusivity theorems are proved at this layer.

**Layer 2 — SyscallArgDecode.lean:** Converts the `msgRegs` array within `SyscallDecodeResult` into per-syscall typed argument structures. Per-syscall structures cover the syscall families (ten at WS-K; 27 `*Args` structures today, spanning SchedContext/TCB/notification/audit/receive families):

| Syscall family | Structure | Min regs | Fields |
|---|---|---|---|
| CSpace mint | `CSpaceMintArgs` | 4 | srcSlot, dstSlot, rights, badge |
| CSpace copy | `CSpaceCopyArgs` | 2 | srcSlot, dstSlot |
| CSpace move | `CSpaceMoveArgs` | 2 | srcSlot, dstSlot |
| CSpace delete | `CSpaceDeleteArgs` | 1 | targetSlot |
| Untyped retype (carve) | `UntypedRetypeArgs` | 6 | newType, sizeBits, nodeIndex, nodeDepth, nodeOffset, numObjects (seL4's six; the kernel draws each object's id) |
| VSpace map | `VSpaceMapArgs` | 4 | asid, vaddr, frame (a frame-capability address — never a physical address, since v0.36.4), perms |
| VSpace unmap | `VSpaceUnmapArgs` | 2 | asid, vaddr |
| Service register | `ServiceRegisterArgs` | 5 | interfaceId, methodCount, maxMessageSize, maxResponseSize, requiresGrant |
| Service revoke | `ServiceRevokeArgs` | 0 | none: the registration the invoked endpoint records is removed |
| Service query | `ServiceQueryArgs` | 0 | none: the registration the invoked endpoint records is read |

A shared `requireMsgReg` helper provides safe indexing with `invalidMessageInfo` on insufficient registers. All decode functions are pure `Except KernelError T` — no state access, no side effects. Ten encode functions provide the inverse mapping for round-trip proofs (`decode_layer2_roundtrip_all`).

**Dispatch integration:** `dispatchWithCapChecked` accepts a full `SyscallDecodeResult` and routes through the appropriate layer-2 decode function before delegating to the kernel operation. All 34 syscalls are fully wired — zero `.illegalState` stubs remain (25 at the WS-K closure; the surface has since grown through WS-SM SM9's `declassifySignal` = 33).

**Service registry (WS-Q1):** The service subsystem uses a stateless registry model — a registration names the endpoint that serves it and is recorded on that endpoint. No `ServiceStatus` lifecycle state or `ServiceConfig` policy predicates, and since `v0.36.145` no dependency graph: isolation between services comes from capabilities, as in seL4.

**IPC message population:** `extractMessageRegisters` converts `Array RegValue` → `Array Nat` with a triple bound (info.length, maxMessageRegisters, msgRegs.size). IPC send/call/reply dispatch arms populate message bodies from decoded registers instead of empty arrays.

### 1.7 IPC hot-path optimization (WS-L1)

IPC operations are the kernel's hottest paths. The WS-L audit (v0.16.8)
identified 4 redundant TCB lookups on critical IPC paths where a TCB was
fetched, used, and then fetched again in the next step.

**Pass-through TCB pattern:** `endpointQueuePopHead` was changed to return the
pre-dequeue TCB alongside the thread ID and updated state. Callers
(`endpointReceiveDual`, transport preservation theorems) receive the TCB
directly, eliminating a redundant `lookupTcb` on the hot path.

**`_fromTcb` variants:** `storeTcbIpcStateAndMessage_fromTcb` and
`storeTcbIpcState_fromTcb` accept an already-looked-up TCB and skip the
internal lookup. Equivalence theorems prove these produce identical results
to the lookup-based originals. `endpointReply`, `endpointReplyRecv`, and
`notificationWait` use these variants.

This is a zero-behavior-change refactor — all ~18 pattern-match sites across
6 invariant files were mechanically updated, with all proofs re-checked. The
optimization targets the same principle that seL4's hand-tuned C
implementation uses: avoid redundant kernel-object lookups on IPC fast paths.

### 1.8 Operations/Invariant split

Every kernel subsystem is split into two files:

| File | Contains |
|------|----------|
| `Operations.lean` | Executable transition functions (`chooseThread`, `cspaceMint`, `endpointSendDual`) |
| `Invariant.lean` | Preservation theorems and invariant definitions |

Transitions are pure state transformers that never depend on invariant proofs. Invariant proofs are external obligations, not runtime preconditions. This makes the executable model usable for testing and trace generation without proof baggage.

## 2. Data structure design: O(1) by default

seLe4n uses `Std.HashMap` and `Std.HashSet` for all kernel hot paths. This is a deliberate departure from seL4's list/array-based structures.

| Data structure | seL4 | seLe4n |
|----------------|------|--------|
| Object store | Array indexed by ID | `ObjectStore`, an array indexed by object id, one cell per id (SX53.3 part 3.7.4.13; a verified Robin Hood table from WS-Q2 until then) |
| CNode slots | Array indexed by slot | Fixed slot array `CNode.cells` (`2 ^ radixWidth` cells, as seL4's `cte_t` array); the proof-side slot map is read from it (SX53.3 part 3.7.4.5; formerly the WS-RC R4.A `UniqueSlotMap` over the WS-N4 `RHTable`) |
| VSpace mappings | Page table tree | `RHTable VAddr (PAddr × PagePermissions)` with W^X enforcement (WS-Q2) |
| Run queue | Linked list | Per-core doubly linked list with a list per priority, links in the TCBs (as seL4) and the ends per core, written in place; dequeue-on-dispatch (WS-H12b, WS-Q2, WS-ZA ZA4.5) |
| CDT children | Linked list through the slots (`cte_t`) | `RHTable SlotRef (List SlotRef)` keyed by slot (WS-Q2, WS-ZA ZA5.3) |

HashMap key uniqueness is structural (guaranteed by the data structure), so properties like `slotsUnique` become trivially true. This eliminated entire classes of proof obligations during the WS-G migration.

CNode slots were further migrated from `Std.HashMap` to a formally verified `RHTable` (Robin Hood hash table) in WS-N (v0.17.0–v0.17.5). The `RHTable` uses single-representation architecture (one `Array (Option (RHEntry α β))`), fuel-bounded recursion (no `partial` functions), bounds-checked array access, and machine-checked proofs for all invariants. The `slotsUnique` predicate was repurposed from trivial `True` to a substantive `invExt ∧ size < capacity ∧ 4 ≤ capacity` invariant.

## 3. IPC design: intrusive dual-queue

seLe4n's IPC uses an intrusive dual-queue modeled after Linux's `hlist` pattern. Each endpoint maintains separate send and receive queues, and each TCB carries its own queue linkage:

- `queuePrev` — previous node in queue
- `queuePPrev` — pointer-to-pointer for O(1) removal (analogous to Linux `**pprev`)
- `queueNext` — next node in queue

The `queuePPrev` field enables O(1) mid-queue removal without scanning — critical for timeout handling and thread cancellation. The dual-queue (separate send/receive queues per endpoint) eliminates the direction-tagged single queue used by seL4, making queue invariants simpler.

WS-H5 formalized this with `intrusiveQueueWellFormed` and `tcbQueueLinkIntegrity`, with 13 preservation theorems covering all queue operations.

WS-L1 (v0.16.9) eliminated 4 redundant TCB lookups on IPC hot paths by returning the pre-dequeue TCB from `endpointQueuePopHead` and adding `_fromTcb` variants of store operations with equivalence theorems. This avoids O(log n) HashMap lookups on every endpoint receive, reply, and notification wait — zero new preservation lemmas needed.

## 4. Capability derivation tree: the slot is the node

As in seL4, where each `cte_t` is its own mapping-database node, a derivation
edge joins two slots (since `v0.36.103`, WS-ZA ZA5.3 part 2):

- **Derivation edges** connect `SlotRef`s; there is no separate node identifier, counter or slot-to-node table.
- **`cspaceMove`** carries the source slot's parent, children and place among its siblings to the destination (`CapDerivationTree.moveNode`).
- **A delete** splices the slot out, its children taking its place among its siblings (`spliceNode`).
- **The slots with no parent form one sibling chain**, so the tree's preorder is seL4's mapping-database list (`CapDerivationTree.TreeOrder`, since `v0.36.126`, ZA5.4 part 15), and the boot links its capabilities into it, a thread's space slots derived from the CNode slot naming the same object (`linkBootCapabilities`).
- **Each slot holds its derivation links** (parent, first child, previous and next sibling) as words in its CNode, as seL4's mapping database (since `v0.36.106`, ZA5.3 part 4); the capability bundle proves they agree with the tree (`cdtLinksAgree`).
- **Children and descendants are read along the links** (`linkChildrenOf`, `linkDescendantsOf`, a breadth-first walk with `HashSet` visited tracking), each proven equal to the tree's read.

Revocation destroys exactly the descendants of the revoked slot, as seL4's
`cteRevoke` does: since `v0.36.111` (WS-ZA ZA5.3 part 8)
`cspaceRevokeCdtFinalising` deletes and finalises the source's first child,
read from the slot's own link, until it has none, so it needs no materialized
descendant set and no breadth-first walk.  The earlier strict, streaming and
transactional revocation variants were removed with that change.  The
canonical statement is in the [specification](../spec/SELE4N_SPEC.md).

## 5. Information flow: N-domain configurable flow policy

seL4 uses a binary high/low partition. seLe4n generalizes to a parameterized N-domain framework with two complementary systems:

- **Legacy `SecurityLabel`** — two-dimensional product label (confidentiality × integrity) with four fixed security classes, providing backward-compatible Bell-LaPadula/Biba semantics.
- **Generic `SecurityDomain`** — Nat-indexed domain identifier with pluggable `DomainFlowPolicy` supporting arbitrary domain counts and custom flow relations (linear order, flat lattice, or application-specific policies).

The legacy 2D system embeds into the generic N-domain system via `embedLegacyLabel` with a proven flow-preservation theorem. (The WS-G9-era fast-projection cluster — `computeObservableSet`, `projectStateFast`, `projectStateFast_eq` — was removed in W3-D; `projectState` in `Projection.lean` is the single projection path today.)

## 6. Milestone slicing strategy

seLe4n builds incrementally through milestone slices:

| Milestone | Focus | What hardens |
|-----------|-------|-------------|
| Bootstrap | Foundation types, monad, error taxonomy | Type discipline |
| M1 | Scheduler transitions + invariants | State machine semantics |
| M2 | Capability CSpace + CDT | Authority model |
| M3/M3.5 | IPC + scheduler coherence | Cross-subsystem handshake |
| M4-A/M4-B | Lifecycle retype | Object creation/mutation |
| M5 | Service orchestration | Component lifecycle |
| M6 | Architecture boundary | Platform abstraction |
| M7 | Audit remediation | Production hardening |

Each slice follows the same loop: implement transitions, prove invariants, add executable evidence, anchor in tests, synchronize docs. No slice redesigns the layers below it. When WS-G migrated all data structures to HashMap, each subsystem was migrated independently (G1–G9) with the rest of the kernel unchanged.

## 7. Platform abstraction: typeclass-based binding

The `PlatformBinding` typeclass decouples kernel semantics from hardware:

- `RuntimeBoundaryContract` — runtime invariants the platform guarantees
- `BootBoundaryContract` — initial state the bootloader provides
- `InterruptBoundaryContract` — interrupt delivery guarantees

The simulation platform (`Platform/Sim/`) provides permissive contracts for testing. The RPi5 platform (`Platform/RPi5/`) provides substantive hardware-specific contracts (WS-H15b: SP-preservation register stability, GIC-400 IRQ range validation, MMIO disjointness proof, empty-initial-state boot checks). Both platforms provide concrete `AdapterProofHooks` instantiations (WS-H15d) grounding the adapter preservation chain end-to-end. Kernel logic is identical in both — only platform contracts differ.

## 7b. Two-phase boot: IntermediateState and builder pattern (WS-Q3)

The kernel uses a **two-phase state architecture**: a builder phase constructs
the initial `SystemState` with all invariants proven at each step, then the
execution phase (future Q5) freezes the state into dense arrays.

### IntermediateState

`IntermediateState` (defined in `Model/IntermediateState.lean`) is a
dependently-typed wrapper around `SystemState` carrying four invariant witnesses:

1. **`hAllTables`** — the object table satisfies `invExtK` (`allTablesInvExtK`:
   WF + distCorrect + noDupKeys + probeChainDominant, with its capacity bound);
   the run queue carries its tables' invariants itself, and the proof-only
   object index set and object-type map are plain ghost functions
   (`GhostSet`/`GhostMap`), which need none.
2. **`hPerObjectSlots`** — every CNode in the object store has `slotsUnique`
   (invExt + size < capacity + 4 ≤ capacity).
3. **`hPerObjectMappings`** — every VSpaceRoot's `mappings` satisfies `invExt`.
4. **`hLifecycleConsistent`** — lifecycle metadata (`objectTypes`; the
   capability-reference table beside it was retired at v0.35.78) is consistent
   with the object store (`objectTypeMetadataConsistent`).

Because Lean erases proofs at runtime, `IntermediateState` has exactly the same
runtime representation as `SystemState` — the witnesses exist only for the
type-checker.

### Builder operations

Seven pure builder operations (`Model/Builder.lean`) each take and return
`IntermediateState`, threading proof witnesses through every mutation. The key
proof pattern is by-cases on id equality: when inserting or deleting an object,
the per-object invariants for all *other* objects are unchanged (via
`ObjectStore.getElem?_insert_ne` / `getElem?_erase_ne`), and the modified object's
invariant is proved from the operation's preconditions.

### Boot sequence

`Platform/Boot.lean` defines `bootFromPlatform`, which folds a
`PlatformConfig` (IRQ table + initial objects + machine config) over the empty
`IntermediateState`, then applies `applyMachineConfig` to set machine state
fields from `PlatformConfig.machineConfig` (AH2-F). The master validity theorem
`bootFromPlatform_valid` guarantees all four invariant witnesses hold after
boot. Determinism and empty-config identity are also proved.

This design means the kernel enters execution with *proven* invariants rather
than assumed ones — the type system enforces that no unverified state can leak
into the execution phase.

## 8. Syscall argument decode: register-sourced authority (WS-J1)

The current model passes syscall arguments as pre-typed Lean parameters directly
to `api*` wrappers. Real ARM64 hardware delivers syscall arguments in
general-purpose registers (x0–x7), and the kernel must decode these raw machine
words into typed references before any authority check can proceed.

WS-J1 addresses this modeling gap in 6 phases (J1-A through J1-F):

1. **Typed register wrappers** (WS-J1-A — **completed**): `RegName` and
   `RegValue` are now wrapper structures (`structure RegName where val : Nat` /
   `structure RegValue where val : Nat`) with full instance suites
   (`DecidableEq`, `Hashable`, `LawfulHashable`, `EquivBEq`, `LawfulBEq`,
   `Repr`, `ToString`, `ofNat`/`toNat`, roundtrip/injectivity proofs), matching
   the 15 existing typed identifiers. All 10 machine lemmas re-proved.
   Zero sorry/axiom. Zero behavior change.
2. **Register decode layer** (WS-J1-B — **completed**, v0.15.5): `RegisterDecode.lean`
   provides total, deterministic functions that convert raw register
   words into typed kernel references (`CPtr`, `MessageInfo`, `SyscallId`),
   with round-trip lemmas, determinism theorem, and error exclusivity proofs.
3. **Syscall entry point** (WS-J1-C — **completed**, v0.15.6): `syscallEntry` reads
   arguments from the current thread's register context and dispatches through
   the decode layer to `api*` wrappers via `SyscallGate`/`syscallInvokeTyped`.
4. **Invariant/NI integration** (WS-J1-D — **completed**, v0.15.8):
   `registerDecodeConsistent` predicate, invariant preservation through
   `syscallEntry`, NI bridge theorems (`syscallDecodeError`, `syscallDispatchHigh`).
5. **Testing and trace evidence** (WS-J1-E — **completed**, v0.15.9): 18 negative
   decode tests, 5 register-decode trace scenarios, 2 operation-chain tests,
   13 Tier 3 invariant surface anchors.
6. **CdtNodeId cleanup** (WS-J1-F — **completed**, v0.15.10): Replaced
   `abbrev CdtNodeId := Nat` with `structure CdtNodeId where val : Nat`,
   added full instance suite (`DecidableEq`, `Hashable`, `LawfulHashable`,
   `EquivBEq`, `LawfulBEq`, `Repr`, `ToString`, `Inhabited`, `ofNat`/`toNat`),
   fixed downstream compilation, documentation synchronized. All 16 kernel
   identifiers are now typed wrappers. **WS-J1 portfolio fully completed.**

```
User space → hardware trap → RegisterDecode.decodeSyscallArgsFromState → syscallEntryChecked
    → dispatchSyscallChecked → SyscallGate → syscallInvokeTyped → dispatchWithCapChecked
    → internal kernel operation
```

(The `api*` wrapper layer this section originally described was removed in
S5-A, and the unchecked `syscallEntry` → `dispatchSyscall` route WS-J1-C
introduced was retired at `v0.37.22`; the capability-gated, flow-checked
dispatch pipeline above is the single surface.) `syscallEntryChecked`
models the user-space boundary where untrusted register values become trusted
kernel references — exactly where real-world confusion attacks occur.

**WS-K extension (completed, v0.16.0–v0.16.8):** The decode architecture uses a
two-layer design. **Layer 1 completed (K-A, v0.16.0):**
`RegisterDecode.decodeSyscallArgs` now extracts raw message register values
(x2–x5 on ARM64) into `SyscallDecodeResult.msgRegs` in a single
validate-and-read pass via `Array.mapM`. The `decodeMsgRegs_length` theorem
proves the output array size equals the layout's message register count. Layer 2
(completed, K-B v0.16.1): `SyscallArgDecode.lean` converts raw `msgRegs` values
into per-syscall typed argument structures (e.g., `CSpaceMintArgs`, `VSpaceMapArgs`)
via a shared `requireMsgReg` bounds-checked helper, with 7 determinism and 7
error-exclusivity theorems, enabling full dispatch for all 13 syscalls. **Layer 3
(completed, K-C v0.16.2):** `dispatchWithCap` now accepts `SyscallDecodeResult`
(not just `SyscallId`), enabling CSpace dispatch arms to decode per-syscall
arguments from `msgRegs`. All 4 CSpace syscalls (`cspaceMint`, `cspaceCopy`,
`cspaceMove`, `cspaceDelete`) are fully wired through dispatch with 4 delegation
theorems proved. **Layer 4 (completed, K-D v0.16.3):** Lifecycle and VSpace
syscall dispatch — all 3 remaining `.illegalState` stubs replaced with full
dispatch logic. `objectOfTypeTag` maps raw type tags to default `KernelObject`
constructors (dedicated `invalidTypeTag` error variant for unrecognized tags);
`lifecycleRetypeDirectWithCleanup` accepts pre-resolved capabilities (avoiding
double lookup) and, since `v0.36.123`, checks their authority before it reads
the target (spec §8.6.1); `PagePermissions.ofNat`/`toNat` provides bitfield codec with
round-trip proof. 3 delegation theorems proved (`lifecycleRetype`, `vspaceMap`,
`vspaceUnmap`). All 13 syscalls now fully dispatch through `dispatchWithCap`.
**(R7-E/L-10, v0.18.6):** `LifecycleRetypeArgs.newType` upgraded from raw `Nat`
to typed `KernelObjectType` enum; `decodeLifecycleRetypeArgs` validates type tags
via `KernelObjectType.ofNat?` at the decode boundary; `objectOfKernelType` provides
the total (error-free) typed constructor; dispatch uses `objectOfKernelType` instead
of `objectOfTypeTag`.
**Layer 5 (completed, K-E v0.16.4; updated WS-Q1):** IPC message population.
*(WS-Q1: `ServiceConfig` and service start/stop dispatch removed — registry-only model.)*
`extractMessageRegisters` converts
decoded `Array RegValue` to `Array Nat` (matching `IpcMessage.registers` type)
with triple bound (`info.length`, `maxMessageRegisters`, `msgRegs.size`); `.send`,
`.call`, `.reply` dispatch arms now populate message bodies instead of empty arrays.
5 delegation theorems proved; `extractMessageRegisters_length` and
`extractMessageRegisters_ipc_bounded` lemmas ensure IPC message boundedness.
**Layer 6 (completed, K-F v0.16.5):** Round-trip proofs, preservation composition,
and NI integration. 7 encode functions + 7 round-trip theorems close the layer-2
decode contract. `extractMessageRegisters_roundtrip` closes the layer-1 extraction
gap. `dispatchWithCapChecked_layer2_decode_pure` proves decode depends only on `msgRegs`.
`untypedStage_preserves_lowEquivalent` completes the last deferred NI proof.
**Layer 7 (completed, K-G v0.16.7):** Lifecycle NI proof completion.
`lifecycleRevokeDeleteRetype_preserves_lowEquivalent` completes the deferred
composed lifecycle NI proof. `NonInterferenceStep` extended to 34 constructors (36 since v0.36.146, with the checked service revoke and query; 35 since v0.37.100, the standalone retype step retired into the carve).
`syscallNI_coverage_witness` confirms all 35 NI constructors are exhaustive. See
[`AUDIT_v0.15.10_SYSCALL_COMPLETION_WORKSTREAM_PLAN.md`](../dev_history/audits/AUDIT_v0.15.10_SYSCALL_COMPLETION_WORKSTREAM_PLAN.md).

## 9. Testing: obligation-based coverage

seLe4n defines coverage as **obligation coverage**: every transition, error path, and invariant component must have both a theorem and a fixture witness.

| Tier | Gate | What it catches |
|------|------|----------------|
| 0 | Hygiene | Forbidden markers (`sorry`/`axiom`), import leaks, fixture isolation |
| 1 | Build | Type errors, proof failures, theorem compilation |
| 2 | Trace + Negative | Semantic regressions, missing error handling |
| 3 | Surface anchors | Missing theorems, dropped definitions, stale docs |

Tier 3 is the key innovation: it checks that named theorems and definitions still exist after refactors. If you rename `chooseThread_preserves_schedulerInvariantBundle`, Tier 3 fails.

## 10. Robin Hood hashing design (WS-N)

seLe4n's VSpace mappings are backed by a formally verified Robin Hood hash table (`RHTable`), which replaced the stdlib `Std.HashMap` at v0.17.0; the table once also backed the CNode slots and the object store, which are now flat arrays (SX53.3 parts 3.7.4.4–3.7.4.5 and 3.7.4.13). The design has four pillars:

**Single-representation architecture.** The table is a single `Array (Option (RHEntry α β))` — one flat array with optional entries. Each `RHEntry` stores `key`, `value`, and `dist` (probe distance from ideal slot). There are no separate bucket lists, overflow chains, or pointer structures. This makes the table's memory layout fully transparent to Lean's type-checker and eliminates aliasing concerns.

**Fuel-bounded recursion.** Every loop (`insertLoop`, `getLoop`, `findLoop`, `backshiftLoop`, `resizeLoop`) takes an explicit `fuel : Nat` parameter that decrements on each recursive call. When fuel reaches zero the function terminates with a safe default. This avoids the `partial` keyword entirely — all functions are total, which is required for use in theorem statements. The initial fuel is set to `capacity`, which is always sufficient for a well-formed table.

**Cluster ordering (probe-chain dominance).** The Robin Hood invariant says: for any occupied slot at index `i` with probe distance `d`, the entry at `i-1` (if occupied) must have probe distance `≥ d-1`. This is captured by the `probeChainDominant` predicate in `Invariant/Defs.lean`. During insert, if a new entry's probe distance exceeds the resident entry's distance, they are swapped — this is the "Robin Hood" displacement that gives the algorithm its name. The result is bounded worst-case probe lengths and more uniform access times than standard linear probing.

**Bounds-checked array access.** All array operations go through `getElem` with proof-carrying indices (`h : i < arr.size`). Out-of-bounds access is statically impossible. The `distCorrect` invariant ensures every entry's recorded `dist` field matches its actual displacement from the ideal slot, and `noDupKeys` ensures no two entries share the same key.

The invariant bundle (`invExt`) composes four properties: `WF` (well-formedness: capacity > 0, array size = capacity), `distCorrect`, `noDupKeys`, and `probeChainDominant`. Every mutating operation (`insert`, `erase`, `resize`) preserves `invExt`, and functional correctness theorems (`get_after_insert`, `get_after_erase`, `absent_after_erase`) build on it. The bridge layer (`Bridge.lean`) provides `BEq`, `Inhabited`, `Hashable` instances and adapter lemmas for use in kernel CNode operations.

## 11. Architecture & hardware preparation (R7, v0.18.6)

Phase R7 strengthens the architecture model for the Raspberry Pi 5 hardware target:

**TLB flush enforcement (M-17).** `TlbState` (abstract TLB cache) is now a field of `SystemState`, and `tlbConsistent` is a conjunct of the top-level `proofLayerInvariantBundle`. VSpace operations (`vspaceMapPageWithFlush`, `vspaceUnmapPageWithFlush`) compose page table modification with full TLB flush, and preservation proofs show the combined operations maintain `tlbConsistent`. Non-VSpace operations preserve TLB consistency via a frame lemma (`tlbConsistent_of_objects_eq`).

**ARM64 register bounds (L-02).** `RegName.isValid` asserts a register index falls within the 32-entry ARM64 GPR range (`arm64GPRCount`). The existing `registerFileGPRCount` constant is now defined as `RegName.arm64GPRCount` for consistency.

**64-bit value bounds (L-03).** `isWord64` is a refinement predicate asserting a `Nat` fits in one machine word. `RegValue.valid`, `VAddr.valid`, and `PAddr.valid` use it. `machineWordBounded` is a machine-state invariant asserting all register values satisfy `isWord64`.

**TCB seL4 fidelity (L-06).** The `TCB` structure gains `faultHandler : Option CPtr` and `boundNotification : Option ObjId`, matching seL4's thread control block. Both default to `none` for backward compatibility.

**Typed retype arguments (L-10).** `LifecycleRetypeArgs.newType` is now `KernelObjectType` (not raw `Nat`). The decode boundary validates type tags via `KernelObjectType.ofNat?`, rejecting unrecognized values. `objectOfKernelType` replaces `objectOfTypeTag` in dispatch, eliminating the error path.

## 12. Related chapters

- [Architecture & Module Map](03-architecture-and-module-map.md) — module responsibilities and dependency flow
- [Kernel Performance Optimization](08-kernel-performance-optimization.md) — WS-G technical breakdown
- [Proof and Invariant Map](12-proof-and-invariant-map.md) — theorem inventory and naming conventions
- [Specification & Roadmap](05-specification-and-roadmap.md) — milestone history and contracts
