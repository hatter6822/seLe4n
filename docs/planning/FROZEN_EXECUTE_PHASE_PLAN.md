# WS-FZ — The frozen execute phase

> **Workstream**: WS-FZ (the kernel runs on the frozen state: boot freezes the
> builder's state, installs it, and every kernel entry runs on it).
> **Status**: **PLANNED** — registered at `v0.37.68`, docs only. It opens
> after WS-CB (hierarchical CBS) closes (D2).
> **Baseline**: the tree at `v0.37.67`. Every `file:line` below was re-read
> against it.
> **Prefix**: `FZ`. `fz<digit>` matches no identifier in the tree (measured at
> `v0.37.67` over `SeLe4n/`, `tests/`, `rust/` and `scripts/`, `Cargo.lock`
> excluded), so the identifier-naming gate can enforce the family.
> **Closes**: four rows of `docs/REGISTERED_DEBT.md` (§5).
> **Rows**: FZ1–FZ3, numbered in the order they are implemented, one PR each.
> Each row consumes only lower-numbered rows. No two rows run in parallel.
> **Decisions**: D1–D2 (§3), both decided by the owner (2026-11-28).

## 1. The problem

The project's architecture is build → freeze → execute: the builder's
`IntermediateState` is frozen once, and the kernel runs on the frozen state.
The execute phase was never finished.

- **F1. Nothing runs the freeze.** `Model.freeze`
  (`SeLe4n/Model/FrozenState.lean:685`) has no compiled caller. The kernel's
  state is `kernelStateRef : IO.Ref SystemState`
  (`SeLe4n/Platform/FFI.lean:1022`), and the boot installs the drained
  builder state itself (`bootAndInitialiseFromPlatformOn`, `FFI.lean:1253-1285`,
  through `initialiseKernelState`, `:1074-1078`).
- **F2. Every kernel entry reaches the state through four functions**
  (`initialiseKernelState`, `getKernelState`, `updateKernelState`,
  `modifyGetKernelState`, `FFI.lean:1074-1149`).
- **F3. The live state has already taken in what the frozen representation
  was built to add.** A CNode's slots are one flat radix array (`cells`,
  `SeLe4n/Model/Object/Types.lean:4475`), and the object and ASID tables are
  built at `bootTableCapacity` and never resize
  (`SeLe4n/Model/State.lean:2580-2581`). The rest of the frozen
  representation is now behind the live one:
  - `FrozenMap.get?` (`FrozenState.lean:88-93`) is one `RHTable` lookup and
    then an array read, where the live table needs only the lookup.
  - `FrozenSchedulerState` (`FrozenState.lean:381-401`) holds one `current` and
    one `activeDomain`, where the live scheduler holds a value per core
    (`State.lean:121-177`).
- **F4. The frozen operations are a second, hand-written implementation.**
  `SeLe4n/Kernel/FrozenOps/` mirrors 23 live transitions (the table in
  `Operations.lean`'s module header) and has no retype. `frozenRunAgrees`
  (`Agreement.lean`) checks agreement only on hand-written scenarios. The
  debt row on this surface records the same failure again and again: a
  mirror that leaves out a step its live twin performs.
- **F5. The frozen invariant is a witness, not a fact about the state.**
  `apiInvariantBundle_frozen` (`SeLe4n/Model/FreezeProofs.lean:875`) says some
  builder state froze to this one. The installed-boot bridge
  (`bootToRuntime_invariantBridge_installed`,
  `SeLe4n/Platform/Boot/InitialThreads.lean:922`) proves it of a freeze that
  never runs.

seL4 runs one kernel state, and it proves that every kernel entry preserves
the invariants of that state (`invs`, through `call_kernel`). This workstream
does the same. The frozen state becomes the runtime type: the live state
carrying its invariant. Boot builds it by freezing. Every entry takes it and
returns it. The second representation and the second implementation retire,
because the one implementation now runs on the frozen state.

## 2. Rules

- **One implementation.** The live transitions, their fast forms and their
  `@[csimp]`/`_eq` equalities stay exactly as they are. No kernel step is
  written a second time over another representation.
- **The runtime type costs nothing at run time.** `FrozenSystemState` is a
  `SystemState` paired with a proof. Lean represents a structure with one
  relevant field as that field, so each export's generated C must not change.
  That is checked against the C (FZ2's acceptance) and not assumed.
- **Every proof holds.** The invariant, non-interference, lock-set and
  zero-allocation results stay stated over `SystemState` and are not
  weakened. The frozen-level statements are corollaries of them.
- **No thaw.** Nothing compiled maps a `FrozenSystemState` back to an
  `IntermediateState`. After boot, no builder operation is reachable (FZ3).
- **Boundary cell: the boot.** The boot runs on the builder's state up to
  `freeze`, and on the frozen state after it. `freeze` is the one place
  where one becomes the other, and the fresh-copy chain that
  `initialiseKernelState` runs today moves into it.

- **Prerequisite P1: the compiled-reachability gate.** FZ2's deletion set and
  FZ3's seal read a Tier 2 gate over the Lean IR call graph that fails on any
  compiled declaration that no kernel-image `@[export]` reaches, and pins, with
  a cited reason, the kernel code that only `Main`, the test executables and
  the probe libraries reach. It is not in the tree at `v0.37.67`: it is the
  owner's decision D69 of 2026-11-28 in WS-SX, a row after SX39 that reuses
  SX39's IR call graph, and it is registered in `SEL4_ABI_FIDELITY_PLAN.md` by
  SX39's PR. WS-SX closes before WS-FZ opens (D2), so the gate is on `main`
  when FZ1 starts. If D69's row is ever withdrawn, building the gate becomes
  FZ1's first step, before FZ2 reads it. It is not assumed.

## 3. Decisions

- **D1. The frozen state is the runtime type over the one implementation.**
  The other design keeps `FrozenSystemState` a separate representation and
  gives every kernel entry its own frozen implementation, proven to correspond
  to the live one. That means writing every allocation-free fast form, the
  per-core scheduler and the lock-set footprints a second time, over a
  representation that F3 measures as slower. Decided by the owner
  (2026-11-28): the frozen state is the runtime type.
- **D2. Placement: after WS-CB** (the owner's ruling, 2026-11-28). The queue
  is WS-SX, WS-KI ([`KERNEL_IMAGE_PLAN.md`](KERNEL_IMAGE_PLAN.md), placed
  right after WS-SX by the owner, 2026-11-29), WS-PK, WS-CK, WS-CB
  (hierarchical CBS), then WS-FZ. FZ1 needs
  WS-PK's pack, the invariant carried from one entry to the next. WS-CB
  reshapes the scheduler's transitions and adds to that pack, so FZ1's
  preservation theorems are proven once, over the scheduler WS-CB leaves,
  and not written and then restated. FZ2 changes every export, so it lands
  after WS-SX, WS-CK and WS-CB have finished reshaping them.

## 4. Rows

| Row | Change | Proofs | Gates and acceptance | Estimate |
|---|---|---|---|---|
| FZ1 | Nothing compiled changes. `runtimeInvariant` is defined as WS-PK's pack, the invariant WS-PK carries across a trace of kernel entries. WS-PK owns the predicate, and this row only names it. | For every state-committing export, the state step it hands to `updateKernelState` or `modifyGetKernelState` preserves `runtimeInvariant`, from `runtimeInvariant` alone, with no further premise. The boot's installed state satisfies it, from the checked boot's `.ok ist` and its two admission checks (`declaredWitnessesInstalled`, `notificationLabelsCoherent`) as hypotheses: `bootToRuntime_invariantBridge_installed`, restated over `runtimeInvariant`. The non-interference composition over a trace of entries takes its standing per-state facts from `runtimeInvariant`. | The committing-export census (`SeLe4n/Testing/ExportCommitDisciplineCensus.lean`, which derives the committing exports from `@[export]` and `Expr.getUsedConstants`) gets a preservation column: each export it derives names its theorem, and an export that names none fails elaboration. Boundary cell: an export whose step commits on one arm only still names a theorem covering every arm. Tier 3 anchors for the theorems. | 4–7 (not measured; measured at the row's start, as the exports whose theorem WS-PK does not already give) |
| FZ2 | **The switch.** `FrozenSystemState` becomes `{ state : SystemState, inv : runtimeInvariant state }`. `freeze` is compiled and takes the checked boot's result with its proof: `freeze (ist : IntermediateState) (h : runtimeInvariant (drainBootPhysicalWrites ist).state) : FrozenSystemState`. It drains the boot ledger, runs the fresh-copy chain that `initialiseKernelState` runs today, and attaches `h`. The proof is erased, so it costs nothing. An arbitrary `IntermediateState` does not carry the pack (a `Builder.createObject` TCB need not satisfy it), so `freeze` never claims it of one. The boot wrapper supplies `h` on the arm where the checked boot returned `.ok ist` and both of its admission checks held (`FFI.lean:1263-1266`), from FZ1's boot theorem. `kernelStateRef` holds a `FrozenSystemState`. The four accessors (F2) take and return it, and each export passes its FZ1 theorem. Retired in the same cut: the old frozen representation (`FrozenMap`, `FrozenSet`, `FrozenCNode`, `FrozenVSpaceRoot`, `FrozenKernelObject`, `FrozenSchedulerState`, `freezeMap`, `freezeObject`), `CNodeRadix` and `SeLe4n/Kernel/RadixTree/`, `SeLe4n/Kernel/FrozenOps/`, `FreezeProofs.lean`'s lookup-equivalence and existential bundles, and the suites that exist only for them (`frozen_state_suite`, `frozen_ops_suite`, `freeze_proof_suite`, and `two_phase_arch_suite`'s frozen half, with the frozen cases in the other suites that name the retired declarations). The deletion set is derived, not listed: it is every declaration that is reached, after the switch, only from those suites (the compiled-reachability gate, prerequisite P1), plus every constant that only those declarations name (a dead-definition scan over the elaborated environment). `RadixTree/` goes only if that derivation reaches it, which the `v0.37.67` read predicts but does not prove. | `freeze`'s correctness: its `state` is the drained, fresh-copied builder state, and `runtimeInvariant` holds of it. Every theorem that names the retired representation is deleted with it, or restated over `.state` where a non-frozen consumer reads it (the boot bridges in `Platform/Boot.lean` and `Boot/InitialThreads.lean`). | **Generated C, as an enumerated budget.** For each kernel-image export, the C function is identical before and after, modulo symbol names: zero added instructions, zero added allocations. The one function allowed to change is the boot's, and only by the fresh-copy chain moving from `initialiseKernelState` into `freeze`, with the same cells. The QEMU heap gate's readings stay exactly at their pins, and the carves stay exactly at their objects' cells. `maxLockSetSize` is unchanged. The compiled-reachability gate's pinned list shrinks by every frozen-stack entry and gains none. Tier 3 anchors scoped to the retired files are swept (`rg` over `scripts/test_tier3_invariant_surface.sh`), and so are the censuses and baselines that name them (`scripts/store_reader_hygiene_baseline.txt`, `lean_store_read_census.py`, `check_content_flow_coverage.py`, `test_tier2_negative.sh`). Website-linked paths checked against `scripts/website_link_manifest.txt` first. | 3–5 |
| FZ3 | **The seal.** No builder operation is reachable after boot. | None new: it is a reachability fact, checked by a gate. | The compiled-reachability gate's IR call graph gets one more rule: a declaration in the builder's namespaces (`SeLe4n.Model.Builder`, `IntermediateState`'s operations) is reachable only from the boot root, never from another kernel-image export. Boundary cell: `freeze` itself, which the boot reaches and no other export does. The gate is tested by adding a call from a syscall arm to a builder operation and confirming that the gate fails. Closure: the four debt rows of §5 closed, the spec, `CLAIM_EVIDENCE_INDEX.md` and the GitBook architecture chapter describing the execute phase as it runs. | 1–2 |

About 8–14 sessions. **Closure**: FZ3.

## 5. Debt this workstream closes

Each row is closed in `docs/REGISTERED_DEBT.md` by the row named, and every
one of them closes for the same reason: once the frozen state runs the one
implementation, there is no second implementation left to diverge from it.

| `REGISTERED_DEBT.md` row | Closed by |
|---|---|
| "The frozen surface is a hand-written second implementation whose differential coverage is a hand-written scenario list" | FZ2 |
| "The frozen operations block a caller on a reply without linking it on the server's reply-waiter queue" (the frozen half) | FZ2 |
| "The frozen send and call transfer no capabilities on either arrival order" | FZ2 |
| C.1 row 14, `SeLe4n/Kernel/FrozenOps/Core.lean` (the dispatch switch) | FZ2. The benchmark gate (AG8-D point 4) is answered by FZ2's C acceptance: each export's code does not change, so there is no freeze → operate → thaw cycle to measure. |

From the time P1's gate lands until FZ2 lands, the gate pins the frozen
stack as kernel code that only tests reach, and each pinned entry cites this
plan.

## 6. Risks

- **A preservation theorem WS-PK does not give.** FZ1's estimate depends on
  how many committing exports WS-PK's pack covers. It is measured when FZ1
  starts, and any export it leaves out is proven in FZ1 rather than split
  into a new row.
- **A structure that does not compile to its field.** If Lean's IR boxes the
  pair at any call site, FZ2's C budget fails there. The remedy is to pass
  `.state` across that site and rebuild the pair inside the accessor. The
  budget is not relaxed.
- **A builder operation that a kernel entry needs.** If FZ3's gate finds an
  export that reaches the builder, that export is either moved onto the live
  transition the builder operation wraps or recorded with its reason. The
  gate is not widened to let it through.
