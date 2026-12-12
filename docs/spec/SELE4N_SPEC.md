# seLe4n Project Specification

This document defines the normative scope, milestone structure, active workstream
portfolio, and acceptance criteria for **seLe4n** — a production-oriented microkernel
written in Lean 4 with machine-checked proofs, improving on seL4 architecture.

For the reference specification of the original seL4 microkernel that seLe4n builds on,
see [`docs/spec/SEL4_SPEC.md`](SEL4_SPEC.md).

---

## Table of Contents

1. [Project Identity](#1-project-identity)
2. [Current State Snapshot](#2-current-state-snapshot)
3. [Development Model](#3-development-model)
4. [Architectural Improvements over seL4](#4-architectural-improvements-over-sel4)
5. [Workstream Record](#5-workstream-record)
6. [Hardware Target: Raspberry Pi 5](#6-hardware-target-raspberry-pi-5)
7. [Acceptance Expectations](#7-acceptance-expectations)
8. [Model Fidelity & Type Safety](#8-model-fidelity--type-safety)
9. [Non-Negotiable Baseline Contracts](#9-non-negotiable-baseline-contracts)
10. [Audit Baselines](#10-audit-baselines)
11. [Security and Threat Model](#11-security-and-threat-model)

---

## 1. Project Identity

**seLe4n** is a novel microkernel built from the ground up in Lean 4. Every kernel
transition is an executable pure function. Every invariant is machine-checked — zero
`sorry`, zero `axiom` across the entire production proof surface.

The project keeps four concerns in one engineering loop:

1. deterministic transition semantics (executable pure functions),
2. machine-checked invariant preservation (proved-declaration count in the §2 snapshot),
3. architectural improvements over seL4 where the proof framework enables them,
4. milestone-oriented delivery toward production on **Raspberry Pi 5** (ARM64).

The project began as a formalization of seL4 semantics and is now a production-oriented
kernel that preserves seL4's capability-based security model while introducing novel
improvements in service orchestration, capability management, IPC queuing, information-flow
enforcement, and scheduling.

---

## 2. Current State Snapshot

| Attribute | Value |
|-----------|-------|
| **Package version** | `0.37.145` (`lakefile.toml`) |
| **Lean toolchain** | `v4.28.0` (`lean-toolchain`) |
| **Production LoC** | 747,893 across 771 Lean files |
| **Test LoC** | 97,154 across 74 Lean test suites |
| **Proved declarations** | 28,098 theorem/lemma declarations (zero sorry/axiom) |
| **Target hardware** | Raspberry Pi 5 (BCM2712 / ARM Cortex-A76 / ARMv8-A) |
| **Latest audit** | pre-SM10 completeness audit at `v0.34.3` — [`UNFINISHED_SMP_WORK.md`](../planning/UNFINISHED_SMP_WORK.md), 171 confirmed findings. Prior baselines in [`docs/audits/`](../audits) |
| **Active workstream** | **WS-BP (the bare-metal boot path)** — SM10.1's content, unblocked at v0.35.203; **BP0 (cross-implementation agreement) landed at v0.36.2** (§6.2.2), and **BP1 (aarch64 Lean object code) at v0.36.2** (§6.2.3), **BP2.1 (the Lean heap)** at v0.36.2 (§6.2.4), **BP2.2 (the kernel's Lean runtime, in Rust)** at v0.36.2 (§6.2.5), **BP2.3/BP2.4 (the library initializer, failing closed)** at v0.36.2 (§6.2.6), **BP2.6 (the boot map built from constants)** at v0.36.2 (§6.2.7), and **BP3 (the RPi5 deployment, which boots, and the proof-layer bundle of the state it installs)** at v0.36.2 (§6.2.8, §8.14.2), and **BP4.1/BP4.2 (the `lean_kernel_main` entry, and the install ordered before the secondaries by a type)** at v0.36.2 (§6.2.9), and **BP4.3/BP4.4 (the firmware's device tree reaching Lean, and the entry booting the deployment on the variant it describes)** at v0.36.2 (§6.2.10), and **BP4.5 (the image's loaded bytes cleaned to the Point of Unification before any thread can fetch)** at v0.36.2 (§6.2.11), and **BP4.6 (the verified board's RAM outside the kernel's extent mapped, and the boot map sealed before any secondary is released)** and **BP4.7 (that RAM handed to the root task as untypeds)** at v0.36.2 (§6.2.12), and **BP5.1 (the kernel image, a bare-metal binary entered at `_start` under `link.ld`)** and **BP5.2 (the Lean kernel linked into it, under `--gc-sections` from the archive lane's roots)** and **BP5.3 (the firmware's boot files, `kernel8.img` and `config.txt`, cut from that image and checked against it)** and **BP5.4 (its size and section map published with every CI run)** at v0.36.2 (§6.2.13), and **BP5.5 (the firmware's EL2 entry dropped to EL1, with the PSCI conduit following the entry level)** at v0.36.2 (§6.2.15), and **BP6 (every PE marks itself ready after its own per-PE runtime handshake and before it unmasks IRQs, and the boot halts unless every declared PE serves the kernel)** at v0.36.2 (§6.2.16), and **BP7.10 (the first gigabyte's RAM read off the firmware's account, and the constant boot map shrunk to the kernel's reserved extent)** at v0.36.3 (§6.2.17), and **BP7.1 slices 1–3 (frame capabilities, the untyped carve that mints them, and the untyped reset that returns their memory)** at v0.36.4, v0.36.5 and v0.36.6, slice 4a (child untypeds and subtree resets) at v0.36.8, the in-place VSpace-root refusal at v0.36.9, and slice 4b's VSpace-root carve at v0.36.10, `.tcbSetSpace` (a thread runs in a carved address space) at v0.36.11, intermediate page tables at v0.36.12, and every configured address space owning a table page at v0.36.13, which completes BP7.1 (§8.10.2a); BP7.2's user window and 16-bit hardware ASIDs at v0.36.14 and its physical-write ledger and translation install at v0.36.15; BP7.3–BP7.9 at v0.36.16–v0.36.22 (the whole trap frame saved, per-core restore staging, unblock-frame delivery, the live context restore, the delivered declassified badge, overflow message registers, lazily switched FP/SIMD state); and BP7.11 (the boot starts both initial threads, one per domain) at v0.36.23, which completes BP7; BP8.1's first slice (the image built for QEMU's `virt` — its device map from `src/board.rs`, its link script derived from `link.ld`, an arm64 Image header on `_start` — booted there at EL1 and at EL2 by `scripts/test_qemu.sh`) at v0.36.24, and its second (the Lean `virt` binding `SeLe4n/Platform/QemuVirt/` — its board check the RPi5 bridge's own coverage predicates, the RPi5 deployment's layout on it with every boot gate decided, and its own boot entry `lean_kernel_main_qemu_virt`, held by the boot-entry contract's table to its own approved call) at v0.36.25, and its third (the Lean-linked image booted by `scripts/test_qemu.sh --lean-kernel` on four PEs at EL1 and EL2 to every core's first idle dispatch, on every PR — §6.2.18) at v0.36.26, completing BP8.1, and BP8.2 (the four-PE bring-up gate, executed on every PR — §6.2.18) at v0.36.27. **WS-RR (SMP release readiness)** is complete (v0.34.26 → v0.35.203, RR0–RR8). SM10 (release closure → v1.0.0) follows WS-BP. See [`REGISTERED_DEBT.md`](../REGISTERED_DEBT.md) |
| **Workstream history** | [`docs/REGISTERED_DEBT.md`](../REGISTERED_DEBT.md) |
| **Metrics source of truth** | [`docs/codebase_map.json`](../codebase_map.json) (`readme_sync` key) |
| **Codebase map** | `docs/codebase_map.json` (generated via `./scripts/generate_codebase_map.py --pretty`; validated with `--check`; auto-refreshed on `main` by `.github/workflows/codebase_map_sync.yml`) |

---

## 3. Development Model

seLe4n is built in incremental slices, each landing its transitions together
with the proofs that cover them: a live kernel transition never lands ahead of
its own invariant surface.  Every merged PR ships its own patch version and its
own [`CHANGELOG.md`](../../CHANGELOG.md) entry, so the documented state and the
tree never diverge by more than one commit.

The per-slice record is [`docs/REGISTERED_DEBT.md`](../REGISTERED_DEBT.md);
the working rules are [`docs/DEVELOPMENT.md`](../DEVELOPMENT.md).

---

## 4. Architectural Improvements over seL4

seLe4n is not a 1:1 formalization of seL4. It preserves seL4's capability-based
security model while introducing improvements that the Lean 4 proof framework enables:

| Area | seL4 | seLe4n Improvement |
|------|------|-------------------|
| **Service registry** *(seLe4n extension)* | No kernel-level service concept | Service registry: a registration names the endpoint that serves it, recorded on the endpoint (`Endpoint.serviceRegistered`, a presence flag: the registration's id is the endpoint's), and a lookup reads that record (novel seLe4n extension — not present in seL4). WS-Q1 simplified to stateless registry model: no `ServiceStatus`/`ServiceConfig`/lifecycle ops. The kernel keeps no service dependency graph (removed at `v0.36.145`): isolation between services comes from capabilities, and dependency policy belongs to a user-level service manager, as in seL4. R4: cross-subsystem invariants — endpoint cleanup on TCB retype, service registration authority check (Write right + endpoint type verification), `crossSubsystemInvariant` bundle (10 predicates: Z9 5→8, AE5-C +registryInterfaceValid, AF1-B3 +blockingAcyclic, AM4 +lifecycleObjectTypeLockstep, AK8-A +untypedRegionsDisjoint, WS-ZA ZA5.4 part 32 −registryDependencyConsistent −serviceGraphInvariant) in `proofLayerInvariantBundle` |
| **CDT representation** | Mutable doubly-linked list | Node-stable CDT with O(1) slot transfer via pointer/backpointer fixup |
| **IPC queuing** | Intrusive linked list | Dual-queue model (`sendQ`/`receiveQ`) with O(1) arbitrary removal; `blockedOnCall` state for call/reply semantics; reply-target scoping for confused-deputy prevention; formal `dualQueueSystemInvariant` with doubly-linked integrity (WS-H5) and back-pointer agreement — `queuePPrev` against `queuePrev`, which is what makes the O(1) removal's own precondition discharged rather than assumed (`dualQueueRemovalGuardHolds`, WS-RR RR8.3).  That pairing is *pointwise*, so it cannot reach a queue's **head**, whose `queuePrev = none` is legitimate; the head's back-pointer is therefore a clause of the **queue's** own boundary (`intrusiveQueueWellFormed`'s P2, `v0.35.106`), preserved through a fifth bundle conjunct that a thread heads at most one endpoint queue (`endpointQueueHeadDisjoint`) — itself a consequence of `queueHeadBlockedConsistent` rather than a new assumption (`queueHeadExclusive`), so a removal's `queuePPrev` hypothesis is now discharged for **any** member of a well-formed queue, head included (`dualQueueRemovalGuardHolds_of_member`).  Both the pairing and the head-disjointness conjunct are **checked at runtime** as well as proved (`queuePPrevAgreesWithPrevChecks`, `endpointQueueHeadDisjointChecks`); the second arrived a cut later than its conjunct, and until `v0.35.108` no check in `stateInvariantChecksFor` was cross-endpoint at all, so a state the bundle refuses — two endpoints sharing one singleton head — passed the whole harness surface; all three removals write one definition of what unlinking does — `queueUnlinkPredecessor` / `queueUnlinkSuccessor` to the neighbours (WS-OD OD3.9) and `queueRemoveBoundary` to the queue's own head and tail (WS-RR RR8.4), the latter reading `q.tail = some tid` rather than inferring tail-ness from the removed thread's `queueNext`, with the two readings' agreement checked by the removal's guard.  The removal's whole store-free precondition is one **model**-level predicate over an `IntrusiveQueue` and a `TCB` (`dualQueueRemovalEnabled`, `Model/Object/Types.lean`), so the frozen execution mirror — which imports no kernel module — refuses exactly what the live removal refuses rather than a subset of it (`v0.35.59`); its *discharges* stay in the kernel layer, where the invariants that entail them are |
| **Information flow** | Binary high/low partition | Parameterized N-domain labels with per-endpoint flow policies |
| **Scheduling** | Priority-based round-robin | Priority + EDF scheduling with dequeue-on-dispatch semantics, per-TCB register context with inline context switch, and domain-aware partitioning; the per-core run queue links through TCB fields as seL4's does, with the abstract queue kept as an erased ghost and proven to agree with the links on every reachable state (`runQueueRefined`) |
| **Revocation** | Silent error swallowing | seL4's `cteRevoke` loop (`cspaceRevokeCdtFinalising`, `v0.36.111`): the source's first CDT child is deleted and finalised until it has none, each delete admitted by a check read before its writes, so a revoke never refuses after it has written (§8.10) |
| **Syscall boundary** *(WS-J1-A/B/C/D completed; WS-V V2 complete)* | C code extracts args from registers | Typed register wrappers (J1-A) + total decode layer with `RegisterDecode.lean`, complete round-trip proof surface for all 3 decode components (`decodeCapPtr_roundtrip`, `decodeSyscallId_roundtrip`, `decodeMsgInfo_roundtrip` with bitwise `Nat.testBit` extensionality, plus composite `decode_components_roundtrip`), determinism proof, and error exclusivity (J1-B) + `syscallEntryChecked` register-sourced, flow-checked entry point with capability-gated dispatch to all 17 kernel operations of the V2 era (13 original + `notificationSignal`/`notificationWait`/`replyRecv` added in V2; the dispatch surface has since grown to all 34 `SyscallId` variants — see §8.10), soundness theorems (J1-C) + invariant preservation and NI coverage for decode/dispatch path with `registerDecodeConsistent` predicate and 2 new `NonInterferenceStep` constructors (J1-D); `MessageInfo` label field is seL4's 52 bits (bits 12-63); cap transfer into the one receive slot the receiver's IPC buffer names (`receiveSlot?`, seL4's `getReceiveSlots`; the V2-F/V2-G `capRecvSlot` base is retired) |

These are not abstract research extensions — they are design decisions that will be
carried forward into the production kernel.

---

## 5. Workstream Record

A specification says what the kernel is, not how it got there.  The record of
completed workstreams — scope, versions and evidence — is
[`docs/REGISTERED_DEBT.md`](../REGISTERED_DEBT.md); what each version
changed is [`CHANGELOG.md`](../../CHANGELOG.md); what is in flight and what
blocks it is that file's *Current status*.

---

## 6. Hardware Target: Raspberry Pi 5

The first production hardware target is **Raspberry Pi 5** (ARM64, BCM2712).

### 6.1 Why Raspberry Pi 5

1. Practical ARM64 platform for repeated experiments and bring-up
2. Realistic interrupt/memory/boot profile for architecture-bound modeling
3. Broad tooling availability and community support
4. Good tradeoff between accessibility and systems realism

### 6.2 Path to Hardware

| Stage | Description | Status |
|-------|-------------|--------|
| **H0** | Architecture-neutral semantics and proofs | Complete (M1–M7, WS-B..E) |
| **H1** | Architecture-boundary interfaces and adapters | Complete (M6) |
| **H2** | Audit-driven proof deepening (close critical gaps) | Complete (WS-F and WS-H portfolios) |
| **H3** | Platform binding — map interfaces to Raspberry Pi 5 hardware | **COMPLETE** (AG1–AG10, v0.26.0–v0.27.1) |
| **H4** | Evidence convergence — connect proofs to platform assumptions | Planned |

**H3 preparation (structural):** The `Platform/` directory now provides the
organizational foundation for hardware binding:

- `PlatformBinding` typeclass (`SeLe4n/Platform/Contract.lean`)
- `MachineConfig` and `MemoryRegion` types (`SeLe4n/Machine.lean`);
  `defaultMachineConfig` constant with ARM64 defaults (AH2-E)
- `PlatformConfig.machineConfig` field — `bootFromPlatform` now calls
  `applyMachineConfig` as its final step, ensuring machine state fields
  (register width, address widths, page size, ASID limit, memory map) are
  always set from platform configuration (AH2-F, M-03/L-16 fix)
- `VSpaceBackend` abstraction with permissions-enriched `hashMapVSpaceBackend` instance (WS-G6/WS-H11)
- Boot/runtime/interrupt boundary contracts (`BootBoundaryContract`,
  `RuntimeBoundaryContract`, `InterruptBoundaryContract` in
  `Kernel/Architecture/Assumptions.lean`) with platform boot fields
- Simulation platform (`Platform/Sim/`) for testing
- RPi5 platform (`Platform/RPi5/`) with BCM2712 memory map, GIC-400 constants,
  ARM64 machine config, and platform-specific runtime contract
- GIC-400 interrupt controller driver (`sele4n-hal/src/gic.rs`) with
  distributor/CPU interface init, acknowledge/dispatch/EOI sequence
- ARM Generic Timer driver (`sele4n-hal/src/timer.rs`) at 54 MHz with
  configurable tick rate and counter-relative reprogramming
- Interrupt-disabled region primitives (`sele4n-hal/src/interrupts.rs`) via
  DAIF register for critical section enforcement
- Lean interrupt model: `MachineState.interruptsEnabled`, exception-entry
  atomicity proofs, timer interrupt → `timerTick` binding, `handleInterrupt`
  NI step (35th `KernelOperation`)

**H3 binding progress**: AG1 (Lean code fixes) → AG2 (Rust ABI fixes) → AG3
(platform model) → AG4 (HAL crate + boot) → AG5 (interrupts + timer) → AG6
(ARMv8 memory management) → AG7 (FFI bridge + proof hooks) → AG8 (integration
+ model closure) → AG9 (testing + validation) → AG10 (documentation + closure).
**All 10 phases COMPLETE** (v0.26.0–v0.27.1).

### 6.2.1 DTB peripheral-discovery depth
`extractPeripherals` in `SeLe4n/Platform/DeviceTree.lean` performs a
**fuel-bounded recursive depth-first walk** of the FDT tree, replacing
the previous hardcoded 2-level traversal (top-level + direct children
only).  The new walk supports arbitrary nesting depth, which is required
for ARM SoC platforms with nested bus hierarchies (`simple-bus`, `i2c`,
`spi`, `usb` controllers exposing child devices).

**Fuel contract**:
- Default fuel `1024` comfortably exceeds the BCM2712 node count (~200).
- Termination is guaranteed structurally by the decreasing `fuel`
  parameter.
- `extractPeripherals_zero_fuel` and `extractPeripherals_empty` witness
  the two base cases of the recursion at the invariant surface.
- `extractPeripherals_fuel_sufficient_for_BCM2712 : 1024 ≥ 200` anchors
  the sufficiency bound.

**Boundary guarantees**:
- On fuel exhaustion, the walk returns the entries collected so far
  (graceful degradation).
- Consumers that need exhaustion detection should invoke `parseFdtNodes`
  first; that function propagates `DeviceTreeParseError.fuelExhausted`
  explicitly (AJ3-A).

**Regression coverage**: `tests/Ak9PlatformSuite.lean` includes 8
runtime tests (`an7d5_01..04`) exercising:

- Depth-3 peripheral discovery (`level1-bus` → `level2-controller` →
  `level3-device` nested tree, all three extracted).
- Zero-fuel collapse (empty-list return regardless of tree depth).
- Incomplete-node skip (nodes lacking `reg` or `compatible` are
  correctly filtered out).
- Reserved-name exclusion (`memory@*` / `cpus` / `chosen` are excluded
  even when they carry proper `reg` + `compatible` properties).

The tests are constructed programmatically via `FdtNode` values with
explicit big-endian `reg` property encoding; no synthesized DTB-blob
infrastructure is required.

### 6.2.2 Cross-implementation agreement (WS-BP BP0, v0.36.2)

Three questions are answered on both sides of the Lean/Rust boundary, and until
v0.36.2 every gate reconciling them was *nominal* — it compared declarations,
never behaviour.  BP0 makes a divergence fail a gate:

| Pair | Shared artefact | Consumers |
|------|-----------------|-----------|
| Rust `cmdline` structure walk / Lean `DeviceTree` parser — *is this structure block readable at all?* (and, until BP2.6, *which `/memory` extents does it declare?*) | `tests/fixtures/dtb/` — 59 blobs and a hand-written `MANIFEST` (structure verdict; `/memory` regions, read by the Lean parser alone since BP2.6), rendered by `scripts/generate_dtb_corpus.py` | `cmdline::dtb_corpus_tests`, `tests/Ak9PlatformSuite.lean`; Tier 0 `check_dtb_corpus_consumers.py` |
| `sele4n-abi` encoder / kernel decoder — *which bits and registers carry which field, within which bounds?* | `tests/fixtures/abi_layout.expected`, emitted from `MessageInfo.decode`/`encode`, `arm64DefaultLayout` and the ABI constants | `tests/SyscallReturnAbiSuite.lean`, `rust/sele4n-abi/tests/conformance.rs` |
| `mmu::boot_mapping_for` / `rpi5MemoryMapForConfig` — *what does the boot map install at this address?* | `tests/fixtures/boot_map.expected`, the Lean map's kind at every boundary probe of every RAM variant | `tests/Ak9PlatformSuite.lean`, `mmu::boot_map_tests` |

The corpus's first run found **thirteen** divergences on the Rust side and
**eight** on the Lean side; each was fixed on the side that was wrong, so the
two readers now share one set of refusals:

- **Structure** (Rust gained `fdt_structure_check`, which the Rust walks ran
  first — the bootargs walk still does): exactly one top-level node, named by the empty string; properties
  before children; unique property names and unique sibling names; node and
  property names of at most 255 bytes; nesting of at most 32 levels (the Lean
  parser gained `fdtMaxDepth`); a reservation block inside `totalsize`, and the structure and strings
  blocks starting strictly inside it.
- **Walk bound**: the Rust walks' fixed fuel of 4096 tokens is replaced by the
  structure block's own size (`fdt_token_bound`, the Lean parser's derived
  fuel), so a large well-formed device tree is no longer refused.
- **Extents**: a `reg` read whole or refused (the Lean extractor no longer
  truncates at an unreadable cell width), no extent ending at or past 2^64,
  at most `fdtMaxMemoryExtents = 16` extents, and a `#address-cells` /
  `#size-cells` value that is not exactly one `<u32>` refused on both sides.

The boot-map pair found the device window mapped Device up to `0xFFA0_0000`,
the Lean extent rounded up to a 2 MiB block, over space the Lean map reserves,
and closed it with a level-3 table for the straddling block.  Since the BCM2712
address-map correction (v0.36.2, §6.2.14) the window is the BCM2712's SoC-bus
window `[0x10_7C00_0000, 0x10_8000_0000)`, block aligned at both ends, so
`DEVICE_WINDOW_TOP` is the Lean extent with no straddling block and the level-3
table is deleted.

The device-tree pair was written as **interim**.  BP2.6 (§6.2.7) removed the
Rust `/memory` walk from the boot path, so the Lean parser is the only reader of
the blob's memory; it kept the Rust bootargs reader, whose structure walk still
answers "is this block readable" beside the Lean parser, so the corpus and its
gate were **retargeted** onto that question rather than retired.  The ABI and
boot-map pairs are permanent.

### 6.2.3 The kernel's Lean object code for the target (WS-BP BP1, v0.36.2)

`libsele4n.a` — the archive the image links for its Lean half — is built by
`scripts/build_lean_aarch64_archive.py` and checked in the `Lean aarch64
Archive` CI lane (`scripts/test_lean_aarch64_archive.sh`).  Its contract:

- **Contents.**  Exactly the elaborator's import closure of `SeLe4n`
  (`Environment.header.moduleNames`): 258 package modules and the 609 `Init` /
  `Std` modules they reach.  The package half must equal Lake's
  `SeLe4n:modules`; nothing outside `SeLe4n` / `Init` / `Std` may appear, so the
  elaborator (`Lean.*`) cannot reach the kernel; and no staged or
  `SeLe4n.Testing` module may.  Package C is Lake's module `c` facet; stdlib C
  is regenerated by the toolchain's own `lean -c`, and each regenerated module
  must define exactly the global symbols the toolchain's own object for it does.
- **Code generation.**  The toolchain's clang, `-ffreestanding -nostdlibinc`,
  `-mgeneral-regs-only -mabi=aapcs-soft -mstrict-align -mno-outline-atomics
  -fno-pic` — the ABI and features of Rust's `aarch64-unknown-none-softfloat`,
  so a `double` crosses the Lean/Rust boundary in general registers on both
  sides.  The archive carries no FP/SIMD register operand (the EL1 FP trap, §6.5.1).
  `-Werror`, with the generator's two by-construction diagnostics classified
  per instance.
- **Allocator.**  `lean.h` is configured by
  `rust/sele4n-hal/lean_include/lean/config.h`: the toolchain's configuration
  with the small allocator in place of mimalloc, so allocation goes through
  `lean_alloc_small` / `lean_free_small` over the image's own arena (BP2.1).
  The runtime must be built against the same file.
- **What it needs.**  Every unresolved symbol is attributed to a provider:
  the small allocator, the HAL (a production module's `@[extern]`), the
  kernel's Lean runtime (§6.2.5), Rust's `compiler_builtins` for the target, or
  *unreachable* — a symbol the lane's reachable link proves nothing needs.  At
  v0.36.2: 382 unresolved = 1 + 74 + 118 + 78 + 111, and no libc symbol at all
  (381 and 73 until BP4.6 added the boot map's extension binding).
- **Entries.**  `scripts/check_kernel_entry_exports.py` decides the HAL's
  kernel-entry requirements on this archive and the host one together: a
  requirement is met only where both define it.
- **Providers checked.**  The two classes that name the HAL — the small
  allocator and the production `@[extern]`s — are held to the HAL's own
  object code: the lane builds `sele4n-hal` for the target and requires every
  symbol in either class, and the whole small-allocator API, to be a global
  function of its rlib (at v0.36.2: 1 + 73, all met).

### 6.2.4 The Lean heap (WS-BP BP2.1, v0.36.2)

Every Lean allocation on the target is served from one arena the linker script
places, by an allocator in the HAL (`rust/sele4n-hal/src/lean_heap.rs`).

- **The arena is a link-time constant.**  `link.ld` places a `NOLOAD` section
  `.lean_heap` of `LEAN_HEAP_SIZE` (64 MiB) above the image and both stack
  regions, bounded by `__lean_heap_start` / `__lean_heap_end`, and asserts that
  it is a whole number of 4 KiB pages, page-aligned, and ends inside the
  kernel's reserved extent (§6.2.8).  No firmware value or device-tree field
  sizes it.  It lies in the RAM the constant boot map covers (§6.2.7), so translation is never enabled over tables that leave it unmapped.
- **The contract.**  The HAL exports `lean.h`'s small-allocator API under
  `hw_target` — `lean_alloc_small(sz, slot_idx)`, `lean_free_small(p)`,
  `lean_small_mem_size(p)` — with the 512 size classes indexed exactly as
  `lean_get_slot_idx` indexes them, and a general `malloc`-shaped interface
  (any size, any power-of-two alignment up to 4 KiB) over the same arena for
  BP2.2's libc surface.  One heap, one exhaustion condition.
- **All allocator state is out of band.**  A page map, a free-page bitmap and
  per-page occupancy bitmaps live in the arena's leading metadata pages; the
  allocator never reads or writes the memory it serves, so an object that
  overruns corrupts its neighbour and never the allocator.  Every free is
  validated — an address outside the arena, in a free page, off an object
  boundary, or naming an object that is not live (a double free) is refused —
  and the C entry points **halt** on a refusal and on exhaustion, since
  `lean.h`'s inline paths do not test the result.
- **Bounded.**  A small allocation scans at most eight words of one page's
  occupancy map; a page allocation scans the free-page bitmap from the first
  word with a free page.  A small page whose last object is freed returns to
  the pool.  One heap serves every core behind a leaf ticket lock.
- **Checked.**  `Heap::check_invariants` states the five invariants the
  operations maintain; the host witness suite runs it after every mutation,
  including a 30 000-step random trace against a model of the live set, and
  `scripts/check_link_script.py` (the cross lane's step 6) links a probe under
  `link.ld`, checks the arena's relations on the ELF, and proves each `ASSERT`
  live by mutating the script until it fires.

### 6.2.5 The kernel's Lean runtime (WS-BP BP2.2, v0.36.2)

The compiled Lean code calls into Lean's runtime.  Upstream's (`libleanrt`) is
C++ over the standard library, threads and an operating system; the kernel
carries its own, in Rust (`rust/sele4n-hal/src/lean_runtime/`), over the heap of
§6.2.4.  Its object layouts are byte-identical to `lean.h`'s.

- **Its surface is derived.**  The archive lane links `libsele4n.a` with
  `--gc-sections`, rooted at the library initializer
  (`initialize_seLe4n_SeLe4n`) and every production `@[export]`; each symbol
  that link leaves undefined must be a global function of the HAL's rlib or of
  `compiler_builtins`.  At v0.36.2 that is 145 symbols, 118 of them the
  runtime's (144 until BP4.6's `ffi_extend_boot_ram_map`).  The 111 upstream functions it omits are unreachable by that link,
  so the image link (BP5.2) uses `--gc-sections` over the same roots.
- **Three kinds of symbol.**  *Faithful* ones are ported from `lean4` at the
  toolchain's commit: reference counting with an iterative release, persistence,
  closure application at every arity, arrays and byte arrays, UTF-8 strings,
  `ST.Ref`, name and sharing hashes, and arbitrary-precision `Nat`/`Int` (Knuth's
  Algorithm D for division).  *Environmental* ones answer for a machine with no
  operating system: platform queries, `Lean.githash` (held equal to the
  toolchain's), zero-byte entropy, temporary files refused with
  `unsupportedOperation`.  *Fail-closed* ones halt: `Float` formatting, `scaleB`,
  `pow`/`powf`.
- **Checked against upstream.**  `tests/LeanRuntimeConformanceSuite.lean`
  computes 9 215 results on upstream's runtime and holds
  `tests/fixtures/lean_runtime_conformance.expected` to them;
  `lean_runtime::conformance` recomputes every line with the kernel's runtime,
  on exclusive and shared arguments, checks each result canonical, and ends
  leak-free.
- **What the environmental answers rest on is proved.**
  `SeLe4n/Testing/RuntimeEnvironmentCensus.lean` walks everything every
  production `@[export]` reaches, through bodies and `implemented_by`, and fails
  the build if it meets `IO.stdGenRef` or a constant implemented by an
  environmental or fail-closed symbol.
- **Single-threaded by construction.**  No object is marked multi-threaded and
  no task or promise exists; a path that would meet one halts.  `panic!`
  returns `default` and reports, as the proofs describe.

### 6.2.6 Entering the Lean kernel (WS-BP BP2.3/BP2.4, v0.36.2)

Every Lean module compiles to an initializer that evaluates its top-level
constants and runs its imports' initializers; the library root's,
`initialize_seLe4n_SeLe4n`, initializes the whole kernel.  The primary calls it
once with `builtin = 1`, before any Lean code runs, in
`rust/sele4n-hal/src/lean_entry.rs`.

- **The order is a type.**  `lean_kernel_main` is reachable only through
  `enter_lean_kernel`, which consumes a `LeanLibraryInitialised` token that only
  a successful initialization constructs.  The token has a private field and is
  neither `Clone` nor `Copy`, so entering the kernel uninitialised, or twice
  from one initialization, does not compile.
- **One initialization.**  A guard set *before* the initializer runs refuses a
  second call.  The generated initializer marks itself done before it calls
  anything, so a retry after a failure would report success without redoing
  what failed.
- **Success is exactly an `IO` `ok`.**  A heap constructor of tag 0 is success;
  tag 1 is an error; a scalar or any other tag is malformed and refused.  The
  result's reference is released on every path, and the error is not read,
  because reading it would mean calling back into Lean.
- **Failure halts the system.**  Any refusal is reported on the boot UART and
  calls `gic::halt_all()`.  This is the barrier every boot-fatal refusal uses.
  Since BP4.2 the initializer runs before any secondary is released (§6.2.9),
  so the system-wide halt costs nothing extra here.
- **Not called.**  Upstream's `lean_initialize_runtime_module` and
  `lean_io_mark_end_initialization` set up per-thread heaps, a task manager and
  an initialization flag.  The kernel's runtime has none of these, and the
  reachable link names neither function.
- **Checked.**  `build.rs`'s readiness derivation treats a HAL-declared
  `initialize_…` symbol as Lean code, so the call is registered in
  `LEAN_UPCALLS_OUTSIDE_THE_GATE` with its reason.
  `scripts/check_kernel_entry_exports.py` requires both archives to define the
  initializer.

### 6.2.7 The boot map (WS-BP BP2.6, v0.36.2)

The identity map `rust/sele4n-hal/src/mmu.rs` installs before the kernel runs is
built from the image's own layout and board constants.  Nothing is parsed
before translation is enabled.  Until BP2.6, `init_mmu` walked the firmware's
device tree with the MMU off to size the map by the board's RAM.  That was an
attacker-influenced parser with no memory protection, sizing a map that needs
no size.

- **The map.**  `boot_mapping_for(addr, layout)` is a function of the address
  and the image's layout alone:
  - `[IMAGE_ORIGIN, KERNEL_RESERVED_END)` (`[0x8_0000, 0x1000_0000)`, the
    kernel's reserved extent from the image origin) is Normal — until BP7.10
    (§6.2.17) this was `[0, GUARANTEED_RAM_TOP)`, the first gigabyte, which no
    board's firmware reports whole, and until v0.36.36 it began at `0`, whose
    first 512 KiB the firmware reserves `no-map` for the ARM Trusted Firmware
    (`bcm2712.dtsi`'s `atf@0`);
  - the device window `[0x10_7C00_0000, 0x10_8000_0000)` — the BCM2712's
    SoC-bus window, holding UART10 and the GIC-400 (§6.2.14) — is Device;
  - everything else is unmapped.

  The driven BP0.4 comparison (§6.2.2) requires every Normal address to be RAM
  in **every** configuration's Lean map, and the Normal window to equal the
  kernel's extent the table declares.  All other RAM, the rest of the first
  gigabyte included, is mapped after the verified Lean parse has chosen the
  board (BP4.6, §6.2.12): before that it is unmapped, a lost resource rather
  than a false claim.
- **W^X at EL1.**  Inside the kernel's extent:
  - the kernel text `[_start, __text_end)` is read-only and executable;
  - its read-only data `[__rodata_start, __rodata_end)` is read-only and never
    executable;
  - every other page is writable and never executable.

  The map this replaced used one writable, PXN-clear descriptor for all RAM
  while `SCTLR_EL1.WXN` is set, and WXN makes a writable page execute-never.
  So the kernel's first instruction fetch after enabling translation would
  have faulted; no image had yet run far enough to show it.
- **The section boundaries are the linker's.**  They are assigned inside the
  sections they bound.  `link.ld` asserts that they are page aligned and that
  the read-only data begins where the text ends, so no orphan section can be
  mapped executable.  Its RAM region ends at `KERNEL_RESERVED_END`, which an
  `ASSERT` holds since BP7.10.
  `scripts/check_link_script.py` proves each assertion live by mutation.
- **The device tree is not read.**  `init_mmu` checks only the window a reader
  may dereference: `MAX_DTB_SIZE` bytes from the pointer, the bound every
  reader enforces.  The window must lie in the kernel's reserved extent
  `[IMAGE_ORIGIN, BOOT_TABLE_POOL_BASE)` (since BP3.2, §6.2.8, and from the
  image origin since v0.36.36; before BP3.2, anywhere in the first gigabyte)
  and outside `[_start, __lean_heap_end)`; otherwise the boot is refused.
- **Cache maintenance.**  `is_boot_cacheable_range` is `[IMAGE_ORIGIN, KERNEL_RESERVED_END)`
  together with the RAM BP4.6 maps after the verified parse (§6.2.12).  An
  operand outside that union fails closed.

### 6.2.8 The RPi5 deployment (WS-BP BP3, v0.36.2)

`SeLe4n/Platform/RPi5/Deployment.lean` is the configuration the hardware boot
installs, `rpi5PlatformConfigFor board` over the board account the device tree
supplies (BP4.4), and the proof that it boots on every Raspberry Pi 5 RAM
variant.

| Object | Id | Domain | Holds |
|---|---|---|---|
| root task TCB (lower separation witness) | `2` | boot | CNode `3`, VSpace `4` |
| root task CNode | `3` | boot | its TCB, CNode, VSpace; notification `5`; untypeds `6`, `7` |
| root task VSpace | `4` | boot | ASID 1; the boot maps the IPC buffer in it (§6.2.20) |
| interrupt notification | `5` | boot | signalled by every SPI (INTIDs 32–319), badged by INTID |
| untypeds | `6`, … | boot | one per boot RAM extension, below its region map, and below the root server on the last (§6.2.12) |
| root server | `8`–`11` | boot | the IPC buffer's frame and its three page tables; the frame capability at root CNode slot `7` and in the TCB's buffer slot (§6.2.20) |
| untrusted initial TCB (upper witness) | `0x10_0000` | untrusted | CNode `0x10_0001`, VSpace `0x10_0002` (ASID 32768, pool 64) |

No capability crosses the boundary between the two domains, which
`confinedLabelingContext` confines in both directions.  SGIs and PPIs are the
kernel's and are not delegated.  Both threads are `.Inactive`.

**ASID pools (WS-SX SX53.2, since v0.37.105).**  An ASID is seL4's AArch64
pair of a high slot (`asidHighBits` = 7) and an index in that slot's pool
(`asidLowBits` = 9); ASID 0 is `ASID.invalid`, seL4's `asidInvalid`, which
only the kernel's own boot root holds.  Since v0.37.112 a pool is an object,
as in seL4: `KernelObject.asidPool` holds its table slot and its binding array
(`AsidPool`, `AsidPoolEntries`), one word per low-ASID entry (`0` for empty,
`oid + 1` for a root).  The high table is the state field
`SystemState.asidPools`, an `AsidPoolTable` (`Vector Nat asidPoolCount`, 128
slots, its size carried in its type): slot `k` holds `0` until a pool is made
there, and then the pool object's id plus 1 (`poolAt?`).  Resolution is
two-level as in seL4's `findMapForASID`: the ASID's high bits select the
table slot, which names the pool object, and its low bits the entry; the
object must carry that slot (`SystemState.asidPoolView`, read through
`SystemState.asidLookup`, the one reader).  An assign writes its entry in
place in the pool object and a root's final delete clears it in place
(`SystemState.withAsidEntry`, over `storeAsidPoolWith`, which rewrites the
object in its slot of the object table with `RHTable.mapValueAt`), so neither
allocates.  The capability target `.asidControl` (seL4's ASIDControl) names
nothing; since v0.37.113 `.asidPool p` (seL4's ASIDPool capability) names the
pool object `p`, as seL4's `capASIDPool` names the pool, and the pool's base
(seL4's `capASIDBase`) is the slot the object records (`asidPoolBaseOf`).  So
finality (`SystemState.capIsFinal`), the derivation tree's runs, the
capability invariant's `live` and the boot's capability checks read a pool
capability through `Capability.namedObject` as any other object capability's,
with no second finality key.  A pool object cannot be
retyped in place (`lifecyclePreRetypeCleanup` refuses it
`revocationRequired`), and the retype's own carve refuses `.asidPool`
(`invalidTypeTag`), so MakePool is the only way a pool is made after boot.  A
binding configures its boot pools as objects of its configuration
(`withBootAsidPools`, one pool at the top of each label's id range,
`confinedBootAsidPoolId`, in slots `0` and `64` on both boards), each binding
the configured address spaces of its slot (`bootPoolEntries`);
`PlatformConfig.wellFormed` requires each in range and binding exactly those
(`bootPoolsBound`), when any root is configured every boot root's ASID nonzero
and in one of them, and the kernel's own boot root at ASID 0
(`bootAsidsPooled`, `bootAsidsPooled_sound`), and the started boot names the
pools in the table (`bootFromPlatformCheckedStartedFor_asidsPooled`).  The
root CNode holds the ASID-control capability at slot `17` and pool 0's at slot
`18` (`virt`: `23` and `24`), naming pool 0's object (`rpi5BootAsidPoolId`,
`qemuVirtBootAsidPoolId`).  A pool capability selects
`seL4_ARM_ASIDPool_Assign` (since v0.37.107, below) and the control capability
`seL4_ARM_ASIDControl_MakePool` (since v0.37.110, below); the plan's SX53.2
row orders the deletes.  Until its part 10 wires `deleteASIDPool`, the pool
capability is non-retiring: its finality is computed as any object
capability's, but a pool object is no retirable kind (`retirableKind`), so
deleting the last one retires nothing and leaves the pool object
recorded under its untyped, whose reset is then refused
(`revocationRequired`), so that untyped's memory is not recovered.  Only the
ASID-control holder makes pools, and it is confined to the trusted
initialiser.

**The pool shape (since v0.37.108).**  Every bound ASID lies in the pool
object of a taken high slot, and ASID 0 is bound to nothing.  Both hold by the
lookup's shape, of every state (`SystemState.asidLookup_invalid`), so no
invariant states them.  Every binding carries its root's label
(`asidBindingsLabelled`, l4v's `pasASIDAbs` agreeing with `pasObjectAbs`): the
boot establishes it through its twentieth `wellFormed` conjunct,
`bootRootsAsidLabelled`, which compares each boot address space's label with
its pool object's (`bootFromPlatformCheckedStartedFor_asidBindingsLabelled`),
a step that binds nothing new keeps it (`asidBindingsLabelled.of_bindings_sub`,
`.of_eq`), and the assign keeps it through its label gate
(`asidPoolAssign_preserves_asidBindingsLabelled`).

**Stale roots (since v0.37.111).**  seL4's `deleteASIDPool` clears a pool's
table slot and writes no root, so a root may hold a valid ASID that the table
no longer names, and after the pool is made again and the ASID assigned, names
another root.  Every path that acts through a root's ASID reads the binding
back first, as seL4's `findVSpaceForASID` does: the table map refuses a root
its ASID does not name (`.asidNotBound` when the ASID resolves to no root,
`invalidCapability 1` when it names another, `rootAsidLive`), the detach and
the table unmap post their ASID invalidation only for a bound root, the
context switch installs the global VSpace for a stale root
(`threadTranslationOperands_stale`), and a root's final delete releases its
ASID, with its invalidation and shootdown round, only when the entry names it
(seL4's `deleteASID` check, `releasedAsid`).  The ASID invariants hold over
bound roots: `asidBindingsConsistent` states soundness, ASID 0 unbound and an
unassigned root empty; two bound roots with one ASID are one, and two distinct
bound roots hold distinct ASIDs, in every state (`vspaceAsidRootsUnique_holds`,
`vspaceCrossAsidIsolation_holds`), and the mapping records witness the bound
roots' mappings.  A stale root is unusable
(`proofLayerInvariantBundle.staleRootUnusable`): it is installed for no thread
and restored on no core (`threadTranslationOperands_staleRoot`,
`restoreTargetOnCore_staleRoot`), and every TLB entry tagged with its ASID
agrees with the root the ASID names now or is covered by a pending shootdown
(`tlbInvalidationConsistent_perCore.staleRoot`).  The pool delete itself lands
with SX53.4 part 1, behind SX53.3's bounded delete, after SX53.2 part 8 makes a pool an object (v0.37.112) and part 9
moves the pool capability onto it (v0.37.113).

**The pools' labels (since v0.37.106).**  Every ASID carries its pool's label
as l4v's `pasASIDAbs` labels it.  Since v0.37.112 a pool's label is its
object's: `LabelingContext.asidPoolLabelOf st k` is the object label of the
pool object slot `k` names.  The untrusted boot roots take ASID 32768, the
first of pool 64.  The per-label slot ranges that v0.37.106 checked at boot
(`asidSlotRanges`, `bootAsidSlotsLabelled`) are retired at v0.37.110: the
ASID-control capability is confined as seL4 confines it (below), so no slot
quota per label is needed; the boot's own bindings are checked by
`bootRootsAsidLabelled` instead.  Since v0.37.108 a binding is made only by
the assign, under its label gate, so a binding lies in its root's label's pool
(`asidBindingsLabelled`); since v0.37.109 every kernel entry carries that
invariant as the queue-labels stage's fourth conjunct.  The projection shows
slot `k`'s pool object id to an observer only when that object is observable
to it (`asidPoolObservable`, `ObservableState.asidPools`, `projectAsidPools`),
and the pool's bindings through the object itself; since v0.37.113 a pool
capability is observable where its pool object is (`capTargetObservable`).  Every transition's
projection proof closes the component: the assign's under its pool hidden,
and the final retire's, which clears the erased root's entry in its pool
object, under that pool hidden (`retiredRootPoolHidden`, derived from the
root's being hidden and the bindings' labels by
`retiredRootPoolHidden_of_bindings`).

**The assign (`seL4_ARM_ASIDPool_Assign`, since v0.37.107).**  `SyscallId`
49, label 54, invoked on a pool capability with the write right and the VSpace
root's capability (write right) as extra capability 0, with no message word
(`asidPoolAssignFromCap`, `Architecture.asidPoolAssign`).  seL4's checks, in
its order: no extra capability is `truncatedMessage`; a capability to anything
but a root with no ASID is `invalidCapability 1`; a table slot at the pool's
base that holds no pool made for it is `failedLookup` (so is a capability whose
object is no pool, whose base is past the table); a pool the table does not
name at its base is `invalidCapability 0` (seL4's `pool != capASIDPool` check,
`asidPoolNamedAt`, since v0.37.113); a full pool is `targetSlotOccupied` (seL4's
`DeleteFirst`); else the root is stored with the least free ASID of the pool
(`asidPoolFreeAsid?`; the compiled scan is a loop with no closure,
`asidPoolFreeAsidLoop`, equal to it for every state and slot by an
unconditional `@[csimp]`, `asidPoolFreeAsid?_eq_loop`), which writes its pool
entry in place (`asidPoolAssign_asidLookup`).  seLe4n's flow gate (D89) runs
after seL4's checks: the root's label must be the label of the pool object the
capability names (`asidPoolAssignLabelGate`, `asidPoolAssignLabelAdmits`), or
the assign is `flowDenied`; so an observer the pool's label does not flow to
sees neither
(`asidPoolAssign_rootHidden_of_poolHidden`,
`asidPoolAssign_preserves_projection`).

**The make-pool (`seL4_ARM_ASIDControl_MakePool`, since v0.37.110).**
`SyscallId` 50, label 53, invoked on the ASID-control capability with the write
right, a 4 KiB untyped as extra capability 0 and a CNode root as extra
capability 1, the destination's index and depth in MR0 and MR1
(`asidControlMakePoolFromCap`, `Architecture.asidControlMakePool`).  Another
label on the control capability is `illegalOperation`; fewer than two words or
a missing extra capability is `truncatedMessage`.  Then seL4's checks, in its
order (`asidControlMakePoolChecks`): a table with no free slot is
`targetSlotOccupied` (seL4's `DeleteFirst`); a capability that is not a
non-device untyped of exactly 4 KiB is `invalidCapability 1`; an untyped slot
with a derivation child is `revocationRequired` (seL4's `RevokeFirst`,
`ensureNoChildren`); the destination's lookup refuses as `lookupTargetSlot`
does (`failedLookup`), and an occupied destination is `targetSlotOccupied`.
The pool takes the table's first free slot (`asidControlPoolSlot`), as seL4's
scan of `armKSASIDTable` does: the pick is global.  The writes are seL4's
`performASIDControlInvocation` (`asidControlMakePoolPerform`): since v0.37.112
the pool object is carved from the untyped through the retype window (one
`CarveRequest.asidPool`), at the first id of the untyped's label's id pool
(`asidControlPoolObjId`), recorded as the untyped's child, with the untyped's
free index set to its region's size and the pool capability, naming the new
pool object (since v0.37.113; `CarveRequest.target`), inserted as the untyped
slot's derivation child, which the carve's id freshness makes the only
capability naming that object; then the table's slot names the object
(`withAsidPoolMade`, `AsidPoolTable.makePool`).  The compiled form reads the
carve off its words (`asidControlMakePoolPerformCode`, joined by
`@[csimp]`).  The pool object's cells, its capability's slot and its
derivation node are the make-pool's own carve, the heap gate's `asid-pool/0`
pin.  Each invariant family survives it.  The ASID-control capability
authorises every ASID (l4v's `acap_asid' ASIDControlCap = UNIV`), and Control
runs only from a label to itself, so under `pas_refined` a holder's label is
every pool's object label (`asidControlConfined`, the ASID-control clause of
`pasRefined`, whose preservation is SX53.7's).  The projection survives a
make-pool under the retype's premises: the untyped hidden, and the window
hidden from the observer (`asidControlMakePool_preserves_projection`).  The
clause is a state predicate, not a policy property, so nothing claims it at boot: the
root task, the initialiser, holds the capability there (RPi5 root slot 17,
`virt` slot 23) and drops or confines it before hand-over (D86).

An unassigned root holds `ASID.invalid`.  No pool entry ever names it
(`SystemState.asidLookup_invalid`): the fourth conjunct of
`asidBindingsConsistent` says an unnamed
root carries no mapping epoch and installs no table, so no mapping or table
install reaches it (the map and table-map admissions require a named ASID).
The kernel's own boot root is the kernel's global address space
(`SystemState.globalVSpaceRoot`, seL4's `armKSGlobalUserVSpace`), not a table
binding; it meets the conjunct with no exception, because its kernel mappings
carry no epoch (`VSpaceRootTableRoom`) and the boot root gate requires it to
hold no table (`bootSafeVSpaceRootCheck`'s `tables.isEmpty`).  The root-server
stage writes the root task's buffer epoch and tables into its address space
only when that space is named (`rootServerInstallable`).  A started boot holds
no unnamed root.  Since v0.37.108 many roots may hold ASID 0 (each carve makes
one), so root uniqueness (`vspaceAsidRootsUnique`) and cross-ASID isolation
(`vspaceCrossAsidIsolation`) are stated of assigned roots, and uniqueness
follows from the bindings' consistency (`asidBindingsConsistent.rootsUnique`).

**The unassigned root (since v0.37.108).**  `.untypedRetype` carves a VSpace
root unassigned, as seL4 carves one: no ASID is drawn, so the retype has no ASID
admission and no `.resourceExhausted` refusal (the global scan `freshAsid?` is
deleted), and the carve binds nothing.  `seL4_ARM_ASIDPool_Assign` gives it an
ASID.  Until then seL4's readings of an unassigned root hold: the page map and
the table map refuse it as their root `invalidCapability 1` (seL4's
`isValidNativeRoot`; `resolvePageMapOperands_unassigned`); `TCB_SetSpace`
refuses it as the VSpace source `illegalState` (seL4's `IllegalOperation`;
`vspaceRootSourceAdmitted_assigned`); and a thread whose VSpace root is
unassigned runs on the global VSpace, which the HAL encodes as the operands
`(0, 0)` (seL4's `setVMRoot` fallback; `threadTranslationOperands_unassigned`,
`globalVSpaceOperands`).

Three boot rules changed to admit it:

- **A configured VSpace root is admitted, and every boot install registers
  its ASID.**  `createBootObject` is `Builder.createObject` plus the runtime
  store's ASID registration; `foldObjects` and `installBootVSpaceRoot` are both
  it (the latter also recording the kernel's root as `globalVSpaceRoot`, whose
  ASID 0 registers nothing).  `bootVSpaceAsidsDistinct` replaced `noVSpaceRootsInInitialObjects`,
  refusing two roots on one ASID.  A configured root must pass
  `bootSafeUserVSpaceRootCheck` — a user ASID and no mappings — so the kernel's
  root is refused as a configured object
  (`bootSafeObjectCheck_refuses_rpi5BootVSpaceRoot`).
- **A boot untyped describes only memory it may.**  `untypedPlacementRespected`,
  `PlatformConfig.wellFormed`'s seventh conjunct, requires every untyped inside
  a declared region of its own kind, clear of `MachineConfig.kernelReserved`,
  clear of every device the kernel itself drives (`untypedClearOfKernelDevices`
  over `MachineConfig.kernelDevices`, since `v0.36.150`: the RPi5 binds its
  MMIO windows `mmioRegions` — the console UART and the GIC distributor and
  CPU interface — and the `virt` binding `qemuVirtMmioRegions`, so, as seL4's
  boot, no device untyped is handed out over the kernel's own devices), and
  disjoint from every other.  The deployment's RAM untypeds lie below every
  such device (`rpi5MemoryMapForConfig_ram_below_devices`), so the clause
  costs them nothing.  It decides the proof bridge's
  `untypedRegionsDisjoint` (`PlatformConfig.wellFormed_untypedRegionsDisjoint`).
- **The kernel's reserved extent is `[0, 0x1000_0000)` on the RPi5**, stated
  as `rpi5KernelReservedEnd`, `link.ld`'s `KERNEL_RESERVED_END` and
  `mmu::KERNEL_RESERVED_END`, held equal through
  `tests/fixtures/boot_map.expected`.

Every gate of the checked boot is decided by evaluation, on each of the five
variants (`rpi5BoundPlatformConfigAt_wellFormed` and nine siblings, after
`irqsUnique_eq_transparent` / `objectIdsUnique_eq_transparent` make the
duplicate checks kernel-reducible).  Both witnesses are installed
(`rpi5DeploymentBootStateAt_witnessesInstalled`, through the general
`bootFromPlatformChecked_ok_objects_of_mem`).  The acceptance is
`bootAndInitialiseRPi5_rpi5PlatformConfigFor` and
`bootAndInitialiseRPi5OrHalt_rpi5PlatformConfigFor`, over **every** board
account, because `rpi5VariantFor` always names a member of the family: the
hardware boot installs this deployment and never halts on it.

**The bundle (BP3.5):** the state this boot installs satisfies the proof-layer
invariant bundle, and its freeze the frozen one —
`rpi5DeploymentBootStateAt_invariantBridge`, an instance of
`bootToRuntime_invariantBridge_installed`, which covers every configuration the
checked boot accepts, on the drained state the entry installs (§6.2.20).  §8.14.2 has the argument and the CNode-check gap it
closed.

### 6.2.9 The boot entry and its install ordering (WS-BP BP4.1/BP4.2, v0.36.2)

`lean_kernel_main` is `SeLe4n.Platform.RPi5.kernelMain`
(`SeLe4n/Platform/RPi5/KernelMain.lean`, in the library root):

```lean
@[export lean_kernel_main]
def kernelMain (dtb : ByteArray) : BaseIO Unit :=
  Platform.FFI.bootAndInitialiseRPi5FromDtbOrHalt dtb rpi5IrqTable rpi5InitialObjectsFor none
```

(The `ByteArray` argument is BP4.3/BP4.4's; §6.2.10 has what it changed.)

- **It is the program the contract requires, and nothing else.**
  `SeLe4n/Testing/BootEntryContract.lean` accepts it by reducing its body
  towards the approved call.  Now that the entry exists, the contract also
  refuses an environment with **no** entry.  `kernelMain_installs` states what
  the entry does: it installs the deployment's boot state and the binding's
  labeling context, and never takes its halt arm.
- **The link is complete.**  `scripts/check_kernel_entry_exports.py`'s
  `EXPECTED_UNRESOLVED` is empty.  Every HAL `extern "C"` declaration (ten) is
  defined by both the host and the aarch64 archive.  The reachable link rooted
  at the initializer and the nine kernel exports needs the same 144 runtime
  symbols it did before, so the boot path adds none (BP4.6's extension binding
  is the 145th, and a HAL symbol rather than a runtime one).
- **The install precedes the secondaries, and the order is a type.**
  `rust_boot_main` runs the library initializer and the install in Phase 5, on
  the boot core alone, and releases the secondaries in Phase 6.
  `smp::bring_up_secondaries_inner` is the one function every bring-up path
  reaches, and it consumes a `lean_entry::SecondaryReleasePermit`.
  - On an image that links the kernel (`hw_target`), the only permit is the one
    `enter_lean_kernel` returns after the install.
  - `SecondaryReleasePermit::no_lean_kernel` exists only on images that link no
    kernel.

  So no bracketed committer can exist while the unbracketed install writes, and
  the lost-commit shape `kernel_entry.rs` documented is closed by construction.
  The PE-topology refusal moved to Phase 7, after the release.  That costs
  nothing until BP6 made every PE Lean-ready in the same version.
- **Recorded, not exempted.**  The export-commit census lists the install as the
  eighth committing seam, unbracketed, with the ordering as its reason.  The
  reachability census's pin shrank by the nineteen boot-path transformers the
  entry now reaches.
- **Values cross the boundary, not `IO` results.**  Lean 4.28 returns an
  `IO`/`BaseIO` function's value directly; only a module initializer returns an
  `IO` result constructor.  A HAL declaration of a `BaseIO Unit` export returns
  `lean_runtime::LeanBaseIoUnit`, a `#[must_use]` pointer wrapper, and its call
  site checks it through `discharge_base_io`, which accepts `lean_box(0)` and
  halts on anything else; the initializer's result is `LeanIoResult`.  A HAL
  definition of a `BaseIO Unit` `@[extern]` binding returns `lean_box(0)`
  (`lean_runtime::base_io_unit()`).  `check_kernel_entry_exports.py` holds every
  HAL declaration of a Lean-generated symbol, and every HAL definition the
  generated C calls, to the prototype the Lean compiler generated, because the
  linker compares names and never types; `ExportCommitDisciplineCensus` proves
  every `@[export]` returns `Unit` or a C scalar.  The post-BP4.5 ABI audit
  corrected BP4.1's reading, which treated each export's `lean_box(0)` as a
  malformed `IO` result — the first tick on a ready core would have halted it —
  and thirty-three bindings that returned nothing where the C reads a value.
- **Not yet read: the DTB pointer.**  The configuration fixes the smallest
  board as the board account.  Moving the entry onto the device-tree wrapper is
  BP4.3–BP4.4.


### 6.2.10 The device tree reaches the boot (WS-BP BP4.3/BP4.4, v0.36.2)

`lean_kernel_main` takes the firmware's flattened device tree as a Lean
`ByteArray` and is `bootAndInitialiseRPi5FromDtbOrHalt` on it and the
deployment's IRQ table and objects.

- **The HAL copies; Lean decides.**  `lean_entry::enter_lean_kernel` reads the
  blob through `cmdline::dtb_blob_from_ptr` — header first, `totalsize` bounded
  by `MAX_DTB_SIZE`, inside the window `init_mmu` admitted — and copies it onto
  the kernel's Lean heap (`lean_runtime::array::byte_array_of`).  A pointer that
  yields no blob is handed over as the empty array.  The verified parser refuses
  that, a malformed blob, and a board that does not cover the binding's RAM and
  MMIO, and every one halts every PE (`kernelMain_refuses`).
- **An accepted board boots on its own variant.**
  `rpi5PlatformConfigFromDtb_ok_eq_fromDeviceTree` says an accepted result is the
  parsed tree's machine configuration around the caller's half, so the
  configuration booted is `rpi5PlatformConfigFor` of the board's account, and
  `kernelMain_installs` names the state installed: the deployment's boot state on
  `rpi5VariantFor` of that account, which the bridge has already checked the
  board covers (`rpi5PlatformConfigFromDtb_ok_binds_detected_variant`).  That
  state satisfies the proof-layer bundle (`kernelMain_installs_invariantBundle`).
- **The contract follows.**  `BootEntryContract.lean`'s `approvedBootCall` is
  the device-tree wrapper, the entry's type is `ByteArray → BaseIO Unit`, and the
  blob passed must be the entry's own parameter: a fixed blob, an edited copy and
  the retired config-taking call are refused witnesses.  The link gate holds the
  Rust declaration `fn lean_kernel_main(dtb: Obj) -> LeanBaseIoUnit` to the C the
  Lean compiler generated.
- **Measured on boards.**  `tests/Ak9PlatformSuite.lean` runs the entry's pure
  half on 1, 2, 3, 4 and 8 GiB device trees — each boots on its own variant with
  both witnesses installed — and refuses a short board, a board without the
  binding's MMIO, and the empty blob.

### 6.2.11 The boot image is cleaned to the Point of Unification (WS-BP BP4.5, v0.36.2)

Instruction fetches read at the Point of Unification (PoU), and a store lands in
the data cache, so memory the kernel makes present as code must be cleaned to
the PoU, and the instruction caches invalidated, before it can be fetched.
SM7.D enumerated the two kernel sites that owe this (`KernelCodeWriteSite`):
the re-type's scrub, emitted since v0.32.100, and the boot image, deferred to
the boot path because its extent is the link's rather than the model's.

- **The extent.**  The image's loaded bytes, `link.ld`'s
  `[_start, __image_load_end)`: text, read-only data and initialised data.
  These are the only bytes the boot makes present that a thread could be handed
  as code — an initial task's code is carried there.  Everything else the boot
  writes lies in the kernel's reserved extent, which no boot untyped describes
  and no boot VSpace maps; memory a thread receives otherwise comes from an
  untyped through a re-type or a carve, each of which cleans it itself.
- **The operand.**  `Architecture.bootImageIcacheOp base size` is
  `cleanRangeIallu base size` — `DC CVAU` over the extent, `DSB ISH`,
  `IC IALLUIS`, `DSB ISH`, `ISB` — and
  `bootImageIcacheOp_discharges_obligation` proves it discharges the
  `.bootImageLoad` obligation over that extent; a bare `IC IALLUIS` does not.
  The HAL's `cache::boot_image_icache_operand` is the same operand (op tag 3).
- **Where it runs.**  `lean_entry::enter_lean_kernel` calls
  `cache::clean_boot_image_to_pou` after the kernel-state install and
  immediately before minting the `SecondaryReleasePermit`, so no secondary is
  released and the boot core reaches no scheduling point before it.  The call
  goes through `apply_icache_invalidation`, which halts on an extent outside the
  identity map; `link.ld` places the image in the kernel's reserved extent,
  which the constant map covers.
- **The carve's scrub** (`.carveScrub`, `v0.36.32`).  An `.untypedRetype` of
  a RAM frame zeroes its page through the physical-write ledger
  (`PhysicalWrite.zeroPage`) before any capability to it exists, and the page
  may be mapped executable next.  Until `v0.36.32` the zeroing owed nothing,
  so on a PE with `CTR_EL0.IDC = DIC = 0` (the Cortex-A76) the zeroes could sit
  in the data cache while the page's previous contents — another thread's code
  or data — stayed fetchable at the Point of Unification.  The clean now rides
  **on** the write: `PhysicalWrite.icacheMaintenance` of a zeroing is
  `cleanRangeIallu` over its page (`zeroPage_discharges_obligation`),
  `carveZeroFrame_discharges_carveScrub_obligation` ties it to the carve, and
  the HAL's `user_translation::apply_physical_write` performs it as its last
  step, after the store and its `DSB ISH`.
- **The marker.**  `kernelCodeWriteEmitted` is `true` at all three sites and
  `kernelCodeWriteSites_all_emitted` states it, replacing the partition marker
  `kernelCodeWriteSites_emission_pending`.  The clean executes on every PR since
  BP8.1 (v0.36.26, §6.2.18), on QEMU; observing it on the board is BP8.6's.

### 6.2.12 The verified board's RAM outside the kernel's extent (WS-BP BP4.6, v0.36.2; BP7.10, v0.36.3)

The boot map (§6.2.7) is built from constants before anything is parsed, so it
covers only the kernel's reserved extent `[0, 256 MiB)` (since BP7.10; the first
gigabyte before it).  All other RAM a board has is mapped once the verified
Lean parser has read the device tree and the binding has chosen the
configuration.

- **The extent is derived.**  `bootRamExtensionsOf map` is every RAM region of
  `map` reaching past `rpi5KernelReservedEnd`, clipped to it and non-empty
  (`bootRamExtensionOf?`; clipped at `rpi5GuaranteedRamTop` until BP7.10).
  `mem_bootRamExtensionsOf` (every extension is RAM of the map, outside the
  extent, non-empty) and `bootRamExtensionsOf_covers` (every RAM address of the
  map outside the extent is in one) state that it is exactly that RAM.  The
  boot uses the map of the variant the binding installs
  (`rpi5BootRamExtensionsFor`), so the RAM mapped and the RAM the installed
  state's machine configuration declares are one variant's.
  `rpi5BootRamExtensions_values` evaluates the five uncut variants —
  `[256 MiB, 1 GiB)` on every board, and on every board above 1 GiB a second
  region `[1 GiB, ramSize)`, the BCM2712's DRAM being contiguous from 0
  (§6.2.14).  `rpi5BootRamExtensions_admissible` proves, over every admissible
  configuration, that each is one the HAL accepts: non-empty, 2 MiB aligned, past
  the extent, inside the tables' 512 GiB reach, and either inside the first
  gigabyte or whole gigabytes.
- **Where it runs.**  The device-tree wrapper's accepting arm runs
  `extendBootRamMap` and then the install; an unparseable blob or a foreign
  board halts before either (`bootAndInitialiseRPi5FromDtbOrHalt_accepted`,
  `kernelMain_installs`).  Each region crosses to the HAL as
  `ffiExtendBootRamMap base size`.
- **What the HAL writes.**  `mmu::extend_boot_tables` decides every refusal
  (`RamExtensionRefusal`) before it writes anything, then writes a 1 GiB
  level-1 block per whole gigabyte and a 2 MiB block per block in a gigabyte
  with a level-2 table (`level2_table`: the first gigabyte since BP7.10, and
  the device window's) — each Normal, writable and never executable, and only
  into entries the tables leave invalid.  A partial gigabyte elsewhere is
  refused, and so is a range starting inside the kernel's extent
  (`InsideKernelReserved`).  Because no valid
  descriptor changes, no break-before-make and no TLB invalidation is needed.
  The table extent is cleaned to the Point of Coherency (a secondary enables
  translation with its data cache off), then one `DSB ISH` and one `ISB`.  The region is then recorded, and
  `is_boot_cacheable_range` is the union of the kernel's extent and the record
  (`ram_range_covered`), so cache maintenance and the tables widen together.
  Any refusal halts the system.
- **The seal.**  `lean_entry::enter_lean_kernel` calls `mmu::seal_boot_map`
  immediately before minting the `SecondaryReleasePermit`; an extension after
  it is refused.  So the boot tables have one writer, the boot core, and every
  secondary enables translation on the finished map.
- **Driven, not mirrored.**  `tests/fixtures/boot_map.expected` carries each
  configuration's `extend` lines — the five variants and three firmware-cut
  configurations.  The HAL's `the_boot_map_agrees_with_the_lean_map` applies
  them and requires the extended Normal window to be exactly that
  configuration's RAM on every configuration, both by walking the tables and
  through `ram_range_covered`.
- **Handed to the root task** (WS-BP BP4.7).  The deployment's objects are a
  function of the variant (`rpi5InitialObjectsFor`), which the device-tree
  bridge applies to the variant its parse selected (`rpi5PlatformConfigFromDtb`'s
  `initialObjectsFor`).  `rpi5RootTaskUntypeds v` is one normal-memory untyped
  per extension, at ids `6, 7, …` and root-CNode slots `5, 6, …` (since BP7.10,
  which retired the two fixed first-gigabyte untypeds), and
  `rpi5RootTaskUntypeds_regions` states its regions **are**
  `rpi5BootRamExtensions v` below their region maps, the last one below the
  root server's pages too (`untypedExtentsOf`; since `v0.37.18` and
  `v0.37.31`).  `rpi5BootRamExtensions_fit` shows every extension holds its
  map and an untyped beside it, and
  `rpi5RootTaskUntypeds_clear_of_regionMaps` shows no untyped meets a map.
  Every gate holds over every admissible
  configuration (§6.2.17), and
  `rpi5RootTaskCNodeFor_slotsAddressable` adds that every root-CNode slot is
  below the CNode's sixteen.  `rpi5InitialObjectsFor_covers_ram` is the
  direction the placement conjunct cannot state: every RAM address outside the
  kernel's reserved extent and below its extension's region map lies in some
  root-task untyped, on every board.
  `rpi5DeploymentBootStateAt_untypedInstalled` says the boot installs each.
  `tests/Ak9PlatformSuite.lean` runs this on 1, 2, 3, 4 and 8 GiB device trees.

### 6.2.13 The kernel image (WS-BP BP5.1, BP5.2, BP5.3, BP5.4, v0.36.2)

The kernel is one bare-metal binary, `sele4n-kernel`
(`rust/sele4n-hal/src/bin/sele4n_kernel.rs`), `no_std` and `no_main`.

- **Built only when named.**  The `[[bin]]` requires the `kernel_image`
  feature, so no ordinary build of the HAL, its tests or its host tools links it.
  On a hosted target the file is a program that refuses to run, which is what
  keeps `cargo clippy --all-targets --all-features` building.
- **Entered at `_start` and laid out by `link.ld`.**  The HAL's build script
  passes `-T link.ld` to this binary's link alone, and only on a bare-metal
  target.  `boot.S`'s `_start`, at the script's load address, is the image's
  ELF entry.  The image is not position-independent, so `_start` compares its
  PC-relative address with its link-time address before writing anything and
  parks the PE (`.L_load_address_mismatch`) if a loader placed it elsewhere.
- **A panic halts the system.**  The binary's `#[panic_handler]` is
  `gic::halt_all`, the barrier every boot-fatal refusal in the HAL uses.  It
  prints nothing, because the UART writer takes a lock the panicking core may
  hold.
- **Checked as an image.**  `scripts/check_kernel_image.py`, the cross lane's
  step [7/7], checks five things of the release image.  It is an AArch64
  executable entered at `_start` at `link.ld`'s `ORIGIN` and `.text.boot`'s
  first byte.  It leaves no symbol undefined, weak ones included.  Every
  allocated section is one `link.ld` names, in its order and of its kind: a
  `NOLOAD` section holds no file bytes and lies at or after `__bss_start`, and
  every other section lies inside `[_start, __image_load_end)`.
  `__exception_vectors` is `.text.vectors`' first byte, 2 KiB aligned, and
  `boot.S`'s branch targets are text.  Finally, `check_link_script`'s layout
  relations hold of the image's own symbol table.  The FP/SIMD gate then
  disassembles the image.
- **The Lean kernel is linked in with `hw_target`** (BP5.2).  With that
  feature the HAL names the Lean kernel's symbols, so the build script links
  two more inputs into the image.  One is `libsele4n.a`.  The other is
  `libsele4n.roots.ld`, a linker script
  `scripts/build_lean_aarch64_archive.py` writes beside the archive.  Its
  `EXTERN` names the library initializer and every production `@[export]`,
  and the link runs with `--gc-sections`.  These are the roots of the
  builder's own reachable link, which reads the same file, and that link is
  what shows the kernel's runtime defines everything it reaches.  So the
  image is the link that proof is about.  The archive references upstream
  runtime functions no root reaches, and the collection drops them.  A
  missing archive stops the link with the path it could not open.  The build
  script names the three paths as constants, and the builder's self-test
  holds them equal to its own output.
- **Where each image is checked.**  The Lean archive lane
  (`scripts/test_lean_aarch64_archive.sh`, step [4/6]) builds the release
  image with `hw_target,kernel_image` after the archive.  It then runs
  `check_kernel_image.py --lean-kernel` with the roots script, which also
  requires the roots to begin with the initializer, to name
  `lean_kernel_main`, and to be text in the image.  Finally the FP/SIMD gate
  disassembles that image.  This is where the gate is conclusive:
  `compiler_builtins` is not FP-free, and only the linked image shows which
  of its members the kernel carries.  `check_aarch64_cross_target.py` holds
  the lane to those relations: `hw_target` and `kernel_image` on one release
  build, run after the archive build, with each check run after the image
  build.  The cross lane still builds the image *without* `hw_target`, since
  it builds no Lean.  That image is the HAL half alone and takes
  `SecondaryReleasePermit::no_lean_kernel`.
- **The firmware's boot files** (BP5.3).  `scripts/build_rpi5_image.sh`
  writes `kernel8.img` and `config.txt` from the Lean-linked release image,
  after `check_kernel_image.py --lean-kernel` has accepted it; the archive lane
  runs it as step [5/6].  `kernel8.img` is cut by `llvm-objcopy -O binary` and
  must be byte-identical to the loaded extent `[_start, __image_load_end)`
  rebuilt from the ELF's section headers (`scripts/rpi5_boot_files.py`).
  `config.txt` sets exactly `arm_64bit=1`, `kernel=kernel8.img`,
  `kernel_address` (the image's entry, `_start` and `link.ld`'s `ORIGIN`, all
  one address), and `device_tree_address` / `device_tree_end`.  The last two
  are `link.ld`'s `.dtb_window`, a `NOLOAD` section of `DTB_WINDOW_SIZE`
  (`cmdline::MAX_DTB_SIZE`, held equal by the HAL's test) placed after the Lean
  heap, whose `ASSERT`s require it to end inside `KERNEL_RESERVED_END`.  So the
  window the firmware is pinned to write is exactly the one `init_mmu` admits:
  inside the reserved extent no boot untyped reaches, and outside
  `[_start, __lean_heap_end)`.  An unknown key, a repeated or missing key, and
  a conditional `[...]` section are refused, since each could move the load or
  the blob somewhere the check did not look.  The files are also booted by
  what reads them (WS-RB RB4): every `raspi5b` lane boots `kernel8.img` with
  the machine placing it, and the device tree, at `config.txt`'s addresses,
  and `scripts/test_qemu.sh` boots them from an SD card through rpi5_machine's
  `rpi5-boot`, which reads `config.txt` as the firmware does, entered through
  the firmware's own BL31 and through TF-A's `rpi5` BL31.
- **The image's size and section map** (BP5.4).  `build_rpi5_image.sh` ends by
  running `scripts/kernel_image_report.py`, which reads `kernel8.img`'s size
  from the file and refuses one that is not the loaded extent, then reports it
  with the loaded, text, padding and `NOLOAD` bytes, the share of
  the address range `[0, KERNEL_RESERVED_END)` the image uses up to its
  device-tree window, and every allocated section's
  extent and kind — appended to the CI step summary and written as
  `kernel-image-report.json`, which the `Lean aarch64 Archive` job uploads with
  the image and its boot files (`rpi5-kernel-image`).

### 6.2.14 The BCM2712 address map (v0.36.2)

Until v0.36.2 the RPi5 binding described the **BCM2711** (Raspberry Pi 4): a
UART at `0xFE20_1000` clocked at 48 MHz, a GIC-400 at `0xFF84_1000` /
`0xFF84_2000`, a device window `[0xFE00_0000, 0xFF85_0000)`, and RAM capped at
`0xFC00_0000` beneath a "GPU carve-out".  On the BCM2712 every one of those
addresses is DRAM, so on hardware the image would have programmed its console
and its interrupt controller by writing to memory, and every boot would have
halted in the GIC self-check or run with no interrupts.  `Board.lean`'s
address checklist marked each of them **Validated**; nothing in the tree could
have caught them, because no gate reads a datasheet and both the Lean model and
the HAL carried the same wrong numbers.

The binding is now the BCM2712's, cross-checked against
`arch/arm64/boot/dts/broadcom/bcm2712.dtsi` in `raspberrypi/linux` branch
`rpi-6.6.y` (read 2026-09-25):

- **DRAM is contiguous from 0** on every variant (`axi` `ranges` map
  `[0, 0x10_0000_0000)` 1:1), so each variant's map is one RAM region
  `[0, ramSize)` (cut in the first gigabyte to the firmware's account since
  BP7.10, §6.2.17) and the boot maps at most one extension above the first
  gigabyte.
- **The SoC bus** appears at `0x10_7C00_0000` (64 MiB, `soc` `ranges`), which is
  the device window (`socPeripheralBase`, `mmu::DEVICE_WINDOW_BASE`).  Both ends
  are 2 MiB aligned, so the boot map describes it with 2 MiB Device blocks and
  the page-granular tail table the BCM2711 window needed is deleted.
- **The console** is UART10 (`serial@7d001000`, the debug header) at
  `0x10_7D00_1000`, clocked at 9.216 MHz (`clk_uart`), so 115200 baud is
  `IBRD = 5, FBRD = 0` exactly.  Its window is the `0x200`-byte register block
  the device tree declares (`reg = <0x7d001000 0x200>`), not the PL011's
  nominal 4 KiB page: `deviceTreeCoversMmioRegions` requires the board's block
  to *contain* the binding's window, so the `0x1000` window the binding carried
  until the `v0.36.2` audit was refused by every real board and the boot
  halted before installing anything (`mmioRegions`, and the fixture line
  `mmio uart 0x107d001000 0x200` both drivers read).
- **The GIC-400** distributor is at `0x10_7FFF_9000` and the CPU interface at
  `0x10_7FFF_A000`.

The HAL's constants are no longer compared with a literal beside a comment:
the Lean suite writes `mmio uart|gicd|gicc <base> <size>` into
`tests/fixtures/boot_map.expected` from `mmioRegions`, and the UART and GIC
tests read them (`mmu::lean_mmio_window`) and require the constant to equal the
Lean base and to lie inside the device window.  What this does **not** establish
is what a real board's firmware reports: the variant maps follow the device-tree
source, and the first-boot readback on the board (BP8.6) is what confirms them on hardware.

### 6.2.15 The firmware's entry level (WS-BP BP5.5, v0.36.2)

The Raspberry Pi 5 firmware enters a 64-bit kernel at **EL2**; QEMU's `virt`
machine enters at EL1 unless `virtualization=on`.  Both boot entries
(`_start`, `secondary_entry`) call `boot.S`'s `.L_enter_el1` as their first
item, ahead of the FP-trap prologue — the `v0.36.2` audit reordered the two,
because `HCR_EL2.E2H` is UNKNOWN at reset and with it set a `cpacr_el1` write
at EL2 names `CPTR_EL2`, so the trap is written once the PE is at EL1.  With
no stack and preserving every register but
`x9`, `x10` and `x30` — so the DTB pointer and the PSCI context id in `x0`
survive — it masks DAIF and reads `CurrentEL`:

- **EL1**: returns.
- **EL2**: configures EL2 for a non-virtualised EL1 and `eret`s to the caller
  at EL1h with DAIF masked.
  - `HCR_EL2 = RW` alone: EL1 is AArch64, with no stage 2 and no interrupt or
    `smc` routing to EL2.
  - `CPTR_EL2 = 0x33FF`: `TFP = 0`, so FP/SIMD is not trapped to EL2 and the
    `CPACR_EL1` trap the prologue sets after the drop is the one that fires.
  - `CNTHCTL_EL2 = 0x3` and `CNTVOFF_EL2 = 0`: EL1 owns the physical timer.
  - `VPIDR_EL2` / `VMPIDR_EL2` = the real `MIDR_EL1` / `MPIDR_EL1`.  An EL1
    read returns these, their reset values are UNKNOWN, and every core-id
    computation reads MPIDR.
  - `MDCR_EL2` = `HPMN` alone, so there is no PMU or debug trap.
  - `SCTLR_EL1` = a known MMU-off, little-endian value.
- **Any other level**: halts the PE.

It returns the entry level, and `_start` hands it to `rust_boot_main` as
`entry_el`.  `build.rs`'s `scan_el1_entry` pins the routine item for item
(`EL1_ENTRY_ROUTINE`), the call position in both entries and the entry-level
hand-off.  It refuses a write to an EL2 register — by name, or by an `S3_4_…`
encoding — anywhere else in assembly or Rust.

**The PSCI conduit follows the entry level.**  Every PSCI wrapper used to issue
`hvc #0`, on the stated ground that the RPi5 firmware serves PSCI at EL2.  It
cannot: it hands EL2 to the kernel.  So an `hvc` was taken at EL2 through a
vector table nothing had installed, and `CPU_ON` could never have reached the
firmware on the board.  Every call now goes through `psci::psci_call`, which
issues `smc` or `hvc` according to `psci::Conduit`.  `rust_boot_main` selects
the conduit from `entry_el` before anything can make a PSCI call: an EL2 entry
leaves `smc` to the EL3 firmware as the only conduit, and an EL1 entry keeps
`hvc`.  A call made before the selection halts.  On an EL1 entry the platform's
authority is the device tree's `/psci` `method` property, and reading it is
registered debt.  `scripts/test_qemu.sh` executes the EL2 path under QEMU
(`virtualization=on`) since BP8.1 (§6.2.18), with the HAL alone and with the
Lean kernel linked.

### 6.2.16 Per-core readiness (WS-BP BP6, v0.36.2)

Every seam behind the per-core `lean_ready` gate — the IRQ redirect, the
`.reschedule` SGI receiver, the secondary bring-up entry, the SVC dispatch and
the classifier — is wired and was dormant, because no core was ever marked
ready.  Every PE now marks **itself**, through one function,
`lean_ready::become_ready_or_halt`, at one point in its boot.

**The per-PE handshake (BP6.1).**  The library initializer and the install are
per-image: they run once, on the boot core, and `enter_lean_kernel` publishes
their completion (`Release`) before it mints the permit that releases the
secondaries.  The kernel's runtime has no per-thread heap, task manager or
stack guard, so what remains per-PE is the PE's own posture.
`lean_ready::initialise_core_runtime_with` decides it in order:

1. the call runs on the core it names (`TPIDR_EL1`), and only once per core;
2. the install happened-before (`Acquire` of the published flag);
3. the PE translates (`SCTLR_EL1.M`) — the kernel heap's lock is an
   exclusive-monitor atomic, which needs Normal cacheable memory;
4. the PE runs on its **own** stack slot: the boot stack for core 0, the
   `c`-th 64 KiB slot below `__smp_secondary_stack_top` for secondary `c`
   (`own_stack_extent`);
5. the kernel heap serves an allocation and a free from this PE.

Success mints a `LeanRuntimeReadyOnCore` token, neither `Clone` nor `Copy`.

**The mark (BP6.2).**  `mark_lean_ready` is safe and consumes the token; the
`unsafe fn mark_lean_ready(core_id)` whose safety contract was the readiness
promise is retired, and `LeanRuntimeReadyOnCore::assume_initialised` is the
unsafe form host tests use.  `rust_secondary_main` marks after its timer arm
and before its bring-up entry and `enable_irq`; `rust_boot_main` marks after
the Phase 5 install, and its `enable_irq` moved from Phase 4 to after the mark.
So no PE takes an interrupt in the degraded, Rust-only mode once the kernel
exists.  A refused handshake halts the system on the boot core (nothing is
released yet) and parks a secondary.

**The refusal (BP6.3).**  Phase 7 waits, bounded, for the cores that **serve
the kernel** — `smp::core_serves`: IRQ-ready *and* Lean-ready — and halts the
system unless every PE the linked kernel declares does.  The wait used to count
IRQ-readiness alone, which a PE with every seam dormant satisfies.

`build.rs`'s `readiness_publication_status` holds the relation, not the tokens:

- each mark is a hardware-only top-level statement of its PE's boot function,
  with the pinned halt, after the statements it depends on and before that
  function's one `enable_irq`;
- the refusal follows the bring-up, and is the wait immediately followed by an
  `if` on its shortfall whose block ends by halting the system, with no `else`;
- nothing else calls `mark_lean_ready` or `become_ready_or_halt` — derived over
  every source file, not listed.

What BP6 does not do is return anyone to EL0.  The delivered-fault and
capability-fault halts become reachable, and stay the seam's occupant until the
context restore (BP7) installs a successor.

### 6.2.17 The firmware's memory account (WS-BP BP7.10, v0.36.3)

A Raspberry Pi 5's firmware writes `/memory@0` as three ranges — `[0, 0x80000)`,
`[0x80000, 0x3FC00000)` and `[0x40000000, top)` on a Pi 5 8 GiB Rev 1.1
(`[0x80000, 0x3FB00000)` on a CM5 4 GiB Rev 1.0; accounts read 2026-09-25) —
withholding the top of the first gigabyte for itself, by a board- and
firmware-dependent amount.  Every variant declared `[0, ramSize)` whole and
`machineConfigCovers` requires every declared RAM byte to be in the account, so
no variant was covered and the bridge refused every real board; and the boot
map described the withheld memory as the kernel's own writable RAM, while the
root task's `[256 MiB, 1 GiB)` untypeds would have let it retype VideoCore
memory had the board been accepted.

- **A configuration carries its first-gigabyte top.**  `BCM2712Config.lowRamTop`
  (default the gigabyte's top, so every member of `rpi5Variants` is the uncut
  configuration it was) ends the first RAM region `rpi5MemoryMapForConfig`
  declares, which begins at the image origin `rpi5RamOrigin` (`0x8_0000`)
  since v0.36.36 (§6.2.19).  `rpi5LowRamTopFor` derives it from an account: the
  account's RAM reach from that origin (`ramReachFrom`, the union reading's
  cursor — `ramReachFrom_sound`; until v0.36.36 `ramPrefixTop`, the reach from
  `0`), capped at the gigabyte and rounded **down** to the
  2 MiB granule the HAL extends by, or the floor
  `rpi5KernelReservedEnd + 2 MiB` when it reaches less.  `rpi5VariantFor` is
  the covered member cut to that top; `rpi5LowRamTop_covered` says an account
  reaching the floor always covers the top it binds.
- **Decided on the real accounts.**  `rpi5VariantFor_rpi5_firmware_account`
  binds `{8 GiB, 0x3FC00000}`, `rpi5VariantFor_cm5_firmware_account`
  `{4 GiB, 0x3FA00000}` (rounded down off the granule), and
  `rpi5VariantFor_kernel_extent_not_ram` refuses an account that does not
  report the kernel's extent as RAM.
- **Admissibility replaces membership.**  `BCM2712Config.Admissible` (the uncut
  form a member, the top admissible) is what every deployment theorem is stated
  over, and `rpi5VariantFor_admissible` replaces `rpi5VariantFor_mem`.  The
  gates are re-proved over every admissible configuration: the extent-free ones
  by `decide` through the extent-erasure projection
  `PlatformConfig.withoutExtents` (`wellFormed_of_withoutExtents`), the untyped
  placement symbolically, the machine configuration by
  `MachineConfig.wellFormed_of_within` (shrinking regions preserves
  well-formedness).
- **The constant boot map is the kernel's extent.**  `GUARANTEED_RAM_TOP` is
  retired; the constant Normal window, the linker's RAM region and the
  cacheable window's constant part are all `[0, KERNEL_RESERVED_END)` (from
  `IMAGE_ORIGIN` since v0.36.36, §6.2.19), and the
  first gigabyte's reported part is an extension written into `l2_ram`.
- **One list.**  The extensions are clipped at the kernel's extent and the root
  task holds one untyped per extension (`rpi5RootTaskUntypeds`), so the
  withheld top of the gigabyte is in neither the model, the boot map, the
  cacheable window nor any untyped.  `tests/Ak9PlatformSuite.lean`'s
  `realFirmwareAccountBindsTheReportedRam` boots the real account end to end.

### 6.2.18 The kernel under QEMU (WS-BP BP8.1–BP8.2, v0.36.24–v0.36.27)

Upstream QEMU models no BCM2712, so the first run was on QEMU's `virt` (since
WS-RB every boot runs first on rpi5_machine's `raspi5b`, which does, §6.2.18a): the HAL takes its
board-dependent constants from `src/board.rs` (`board_qemu_virt`, slice 1) and
the Lean kernel has a `virt` binding with its own boot entry
`lean_kernel_main_qemu_virt` (slice 2).  Since v0.36.26
`scripts/test_qemu.sh --lean-kernel` links the Lean archive into that image
and boots it on four PEs — the binding declares four and Phase 7 halts unless
every one serves — at EL1 and at EL2, until every core's first idle dispatch.
The archive lane runs it on every PR with `REQUIRE_QEMU=1`, so BP4.5's
clean-to-PoU, the verified device-tree boot and the context restore all
execute there.  The run is under `-icount shift=0,sleep=off`: under
multi-threaded TCG the virtual clock follows host time and one emulated Lean
tick outlasts the 1 ms tick period, so four PEs' ticks saturate the
kernel-entry lock; counting the clock in instructions charges each tick its own
instruction count.

Three rules came out of the first run:

- **A byte read on the boot path is `bytes[i]?`.**  `ByteArray.data` copies the
  whole array boxed in compiled code, so the device-tree parser's per-byte
  `.data[i]?` was quadratic in the blob.
- **A restore replaces an EL1-origin frame only after its core has handed
  itself to the idle wait** (`trap::IdleHandoffFlags`, `trap::enter_idle_wait`).
  A core's bring-up tail runs with IRQs unmasked; before the handoff no thread
  has run on the core, so an EL1 frame is bring-up code and is resumed as it
  stands, and the next tick after the handoff restores the same committed
  target.
- **Every core runs a first reschedule** (`smp::first_reschedule`), the boot
  core's between its readiness and its unmask as each secondary's is, because a
  booted state has no current thread on any core and a tick on such a core
  dispatches nothing.

The boot log carries `[boot] Phase 7: all 4 declared PE(s) serve the kernel`
and one `[sched] core N: first idle dispatch` per core; the fixture is
`tests/fixtures/qemu_lean_boot_expected.txt`.

**The four-PE bring-up gate (BP8.2, v0.36.27).**  `scripts/test_qemu_smp_bringup.sh`
boots the HAL-only and the Lean-linked `virt` images on four PEs at EL1 and
EL2 and holds each secondary's per-core init, in order, to
`tests/fixtures/qemu_smp_bringup_expected.txt`.  A banner is a **line**: no
console tag may appear anywhere but at the start of one.  The image build, the
raw cut and the run are `scripts/qemu_boot_lib.sh`'s, shared with
`scripts/test_qemu.sh`, and both images build into target directories of their
own, so neither overwrites the Raspberry Pi 5 image the archive lane uploads.
Two console rules came out of its first run:

- **A PE prints nothing before its own MMU is on**, except the fatal refusal
  of an invalid PSCI context id.  With translation off the console cannot take
  its ticket lock and writes unlocked, which is sound only while no other PE
  prints; a secondary's banner there tore against the others' characters.
- **A line is one lock acquisition.**  `kprintln!` writes its body and newline
  under a single `with_boot_uart`, as `kprintln_core!` already did;
  `uart::tests::a_printed_line_takes_the_console_lock_once` counts the lock's
  tickets per line.

**The Tier-4 gates execute on the test images (BP8.4, v0.36.28; on
`raspi5b` first since WS-RB, §6.2.18a).**  The
four Tier-4 gates that need no user program are in-image drivers
(`rust/sele4n-hal/src/smp_exercisers.rs`, feature `smp_exercisers`) that the
boot core runs after every declared PE serves the kernel and before it hands
itself to the idle wait: the cross-core SGI round trip on INTID 15, the
per-core console stress, the TLB shootdown round trip and the shootdown
stress.  Each PE's agent is an SGI handler servicing a per-core command slot,
so a driver can put work on every core.  The shootdown drivers break a page
window's translation on one core and run the HAL's own round protocol — the
round lock, the generation, the operand mailbox, the request SGI, the
broadcast invalidation and the bounded acknowledgment wait, in
`completeShootdownRounds`' order — and the cores that had the stale
translation cached read the new page; the stress runs four initiators for
eight generations each and requires 32 rounds under 32 distinct generations.
A timed-out round halts the system, because a round left open is a round lock
the next kernel entry halts on.  The window is global and hangs off the boot
L1 table's last entry (`mmu::install_exerciser_window`), so it translates
under every thread's `TTBR0` and survives the idle restore; the exerciser
feature builds a test image in a target directory of its own and never reaches
a release image, which the cross-target gate refuses.  The PE-withheld gate
(`scripts/test_qemu_smp_minimal.sh`) boots two PEs, on both machines, where the Lean kernel
declares four and holds the HAL-only image to booting and the Lean-linked one
to refusing before the boot core dispatches.  `scripts/qemu_exerciser_lib.sh`
is the shared boot and checker, holding each driver's banners as relations
rather than tokens, and the archive lane runs the all-driver gate on both
images.  The eight gates that drive kernel transitions from user space report
NOT RUN naming their reason — SM10's root task — and never PASS.

**The per-core counters are read on the booted machine (BP8.5, v0.36.29).**
`Concurrency.perCoreStats` and `perCoreStatsPlausible` (§6.2's per-core
statistics, WS-RR RR7.33) execute on the Lean-linked `virt` image on every PR
through one selector-driven seam, `lean_per_core_stats_component`
(`perCoreStatsComponentExport`, `BaseIO UInt64`): one word of a core's
snapshot per call — the four counters in the snapshot's own order, or the
verdict as `1`/`0` — with an unknown core or selector refused with every bit
set, which no counter reaches and neither verdict is.  The seam is a readiness-
gated Lean upcall like every other, commits nothing, and reads nothing at a
core the model lacks.  The fifth Tier-4 driver reads each core's words between
two Rust reads of the same slot, in the reader's own order with the verdict
last, after driving the four slots' SGI counts pairwise apart (each secondary
`STATS_SGI_SPREAD` past the core before it, the count read live), so a word
outside its slot's bracket was read off another slot; and the gate
(`scripts/test_qemu_smp_per_core_stats.sh`, Lean-image only) re-derives every
relation from the printed words — verdict `1`, the containment of the words it
was decided on, a tick and an IRQ on every serving core, every word inside its
bracket, the four SGI counts distinct — rather than trusting the driver's
verdict.  The verdict on a core is pure and host-tested.

### 6.2.18a The kernel on the emulated Raspberry Pi 5 (WS-RB, v0.37.25–v0.37.30)

Every QEMU boot runs first on rpi5_machine's `raspi5b`
(github.com/swva-technologies/rpi5_machine), an out-of-tree QEMU machine that models
the BCM2712, booting the Raspberry Pi 5 image the kernel ships for (no board
feature), and then on QEMU's `virt`, kept as the second lane.
`scripts/setup_rpi5_machine.sh` builds the machine at the commit it pins, with
its `rpi5-boot`, TF-A's `rpi5` BL31 and the firmware release's Pi 5 device
tree beside it; `scripts/qemu_boot_lib.sh` selects a board
(`qemu_select_board rpi5|virt`, `rpi5` by default) and a gate that boots both
checks both emulators before either runs (`qemu_gate_boards`), so a missing
second emulator cannot turn the first board's failure into a skip.

- **Boot** (RB1, RB4): the packaged `kernel8.img`, placed with the device tree
  at the addresses its `config.txt` names, enters at EL2 with PSCI over SMC on
  four PEs to every core's first idle dispatch; `scripts/test_qemu.sh` also
  boots the same files from an SD card through `rpi5-boot`, through the
  firmware's BL31 and through TF-A's.  The secondaries' MPIDRs are the
  BCM2712's (`BoardMap::secondary_mpidrs`, Aff1 `0x100`–`0x300`).
- **Bring-up and refusal** (RB2): the four-PE bring-up and the Lean-linked
  image's refusal of an unusable boot run on both machines; the PE-withheld
  boot (`-smp 2`, RB5) does too, `raspi5b` marking the absent cores' CPU nodes
  `fail`.
- **Exercisers** (RB3): one board-generic exerciser deployment
  (`SeLe4n/Platform/Exerciser/Deployment.lean`) applied to each board, and the
  Pi 5 exerciser image with its own entry `lean_kernel_main_rpi5_exerciser`;
  every pin, the heap gate's included, reads the same exact count on both
  machines.  The interrupt scenarios' unwired lines are board data
  (`BoardMap::unwired_spis`: 318/319 on the BCM2712, 250/251 on `virt`).
- **Lanes** (RB5): the archive lane on every PR and the nightly both build the
  machine at its pin and run every Tier-4 gate on it first.

### 6.2.19 A Raspberry Pi 5's RAM begins at the image origin (v0.36.36)

The BCM2712's device tree reserves `[0, 0x8_0000)` for the ARM Trusted
Firmware (`bcm2712.dtsi`, `reserved-memory/atf@0`, `no-map`), and the real
firmware's `/memory@0` account reports that range separately from the RAM
after it.  The verified parser subtracts every `/reserved-memory` carve-out, so
the parsed account begins RAM at `0x8_0000` — and the deployment declared
`[0, lowRamTop)`, so no variant was covered and every board carrying the
reservation was refused.  The HAL's constant boot map also described the
reserved 512 KiB as the kernel's own writable Normal memory, which a
speculative walk may fetch into the cache over memory the secure world owns.

- **The model's RAM begins at `rpi5RamOrigin` (`0x8_0000`)**, which is also
  `link.ld`'s image origin: `rpi5MemoryMapForConfig`'s first region is
  `[rpi5RamOrigin, lowRamTop)`.  `rpi5LowRamTopFor` reads the account's reach
  from that origin (`ramReachFrom board rpi5RamOrigin`, sound by
  `ramReachFrom_sound`); `ramPrefixTop`, the reach from `0`, is retired with a
  Tier 3 negative.  `rpi5VariantFor_rpi5_parsed_account` binds the account as
  the parser leaves it (from `0x8_0000`) to `{8 GiB, 0x3FC00000}`, and
  `rpi5VariantFor_origin_not_ram` refuses an account whose RAM does not reach
  the origin.
- **The HAL's constant Normal window is `[IMAGE_ORIGIN, KERNEL_RESERVED_END)`**
  (`mmu::in_kernel_memory_window`), read by `boot_mapping_for`,
  `ram_range_covered`, `dtb_window_admissible` and `ImageLayout::is_well_formed`;
  the reserved range is unmapped.  `IMAGE_ORIGIN` is the image table's first
  boundary, so the 2 MiB block holding it is refined into 4 KiB pages
  (`IMAGE_BOUNDARY_COUNT` = 4).
- **QEMU `virt` follows the same rule** (`qemuVirtRamOrigin`, RAM base plus
  512 KiB), so the Lean memory map equals the HAL's Normal window on both boards
  and the shared fixtures hold each to the other.
- **The corpus carries the reservation**: `eight_gib_rpi5_firmware` has the
  `atf@0` node, and `tests/Ak9PlatformSuite.lean` boots it end to end, with a
  witness that the retired reach from `0` answers `0` on it.

### 6.2.20 The boot builds the root task's IPC buffer (WS-SX SX5, v0.37.31)

seL4's boot gives its initial thread an IPC buffer before the thread runs
(`create_ipcbuf_frame_cap`, the thread's `tcbBuffer`, `create_it_pt_cap` for
the tables that map it). seLe4n's boot does the same on every deployment.

- **The reservation.** The binding supplies a `RootServerReservation`
  (`PlatformBinding.rootServerFor`, bound into `PlatformConfig.rootServer` by
  `bindPlatformConfig`): four pages directly below the last boot RAM
  extension's region map (`rootServerBaseOf`). Page 0 is the buffer's frame and
  pages 1–3 its level-1 to level-3 tables. The reservation also names the
  thread, its buffer address (`2^40` on every deployment), the four object ids
  and the four root-CNode slots. The last extension's untyped stops below it
  (`untypedExtentsOf`, `untypedExtentBelowRootServerOf`), so no untyped
  describes those pages. The boot hands the HAL the same untyped parts as the
  RAM each region map describes.
- **Checked by `wellFormed`.** `rootServerPlaced` is the sixteenth conjunct,
  with its own diagnostic (`rootServerPlacementBootError`):
  - the pages are whole and lie in one `.ram` region, clear of every untyped,
    the kernel's reserved extent, every driven device and every region map;
  - the thread's buffer slot and the four CNode slots are empty, and its
    VSpace root owns a table page;
  - the ids are fresh;
  - the buffer address is a page-aligned user address.

  The object budget counts the four objects. `qemuVirtRegionMap_layout`,
  `qemuVirtExerciserRootServer_layout`,
  `rpi5BoundPlatformConfigAt_rootServerMemoryPlaced` and the exercisers'
  decided `wellFormed` decide the layout on every deployment. The
  board-generic exerciser deployment supplies its own reservation
  (`Exerciser.rootServer`: objects 11–14, root CNode slots 32–35), which both
  boards' exerciser bindings return.
- **The buffer slot.** A TCB has three space slots: the CSpace root, the
  VSpace root and the buffer's frame (`TCB.ipcBufferSlot`, seL4's
  `tcbBuffer`). Every slot reader, invariant and teardown covers the third.
- **The stage.** `installRootServer` runs after the interrupt nodes and before
  the capability links (`bootFromPlatformCheckedStartedFor`). It creates the
  frame and the three tables, and records the root's tables, mapping and
  epoch. It installs the mapped frame capability in the root CNode and a
  derived copy in the buffer slot, and sets `ipcBuffer`. It records eight
  owed physical writes: four page scrubs (seL4 zeroes the rootserver region),
  three table descriptors and the buffer's page descriptor.
- **The writes are performed (D15).** The boot wrapper takes the machine's
  performer (`bootAndInitialiseFromPlatformOn machine`). Every hardware entry
  (`bootAndInitialiseRPi5`, `bootAndInitialiseQemuVirt`, and
  `Exerciser.bootAndInitialiseOrHalt` for both exercisers) passes the HAL's
  (`completePhysicalWrites`), and the wrapper installs the drained state
  (`drainBootPhysicalWrites`). A host or simulation entry passes none, and a
  boot that owes writes there is refused
  (`unperformedBootPhysicalWritesBootError`), never installed with its writes
  dropped. The bundle theorems are stated on that drained
  state. The HAL counts the writes it performs before the boot map is sealed,
  and prints the count after the install. `qemu_lean_boot_expected.txt` pins
  eight on both platforms, and `tests/Ak9PlatformSuite.lean` pins the model's
  eight on every deployment, with zero for a configuration without a
  reservation.
- **Thread memory admits it.** Every thread-memory decode takes
  `region::thread_ram_covered`, which decides through the pure
  `region::thread_ram_admitted`. That predicate admits the reservation's pages
  and refuses every region map page. The HAL's boot-map tests check this on
  the shared fixtures' `untyped … regionMap …` and `rootServer …` lines.
- **No boot-time workaround.** The exerciser's IPC-buffer untyped, and the
  boot-time invocations that retyped and mapped it, are deleted. Its
  `root-ipc-buffer-at-boot` scenario reads the first system call's overflow
  word from the boot-built buffer. `root-ipc-buffer-cap` unmaps the buffer
  through the frame capability and maps it back.

### 6.2.21 seL4's syscall numbers and invocation labels (WS-SX SX7, v0.37.33)

A user thread traps as it does on seL4-MCS. The model's operation codes are
internal; nothing a thread writes names one.

- **The words.** `x7` holds seL4's syscall word, `0 - n` for Call (1) to
  Yield (11) (`Syscall.ofWord?`). The label is `x1`'s `MessageInfo` label, bits
  12 and up (`msgInfoWordLabel`). The reply capability is read from `x6`, seL4's
  `replyRegister`. Recv takes a reply capability there; Wait takes none.
- **The selection.** The kernel picks the operation from the syscall, the
  invoked capability's type and the label (`Syscall.selectOperation`,
  `invocationOperation`, `selectedOperationCode`), as seL4's `decodeInvocation`
  does.
  - On an endpoint, Send, NBSend and Call are IPC whatever the label
    (`invocationOperation_endpoint`). On a notification they signal it
    (`invocationOperation_notification`). Through a reply capability they reply.
  - On any other type the label selects the operation, and only on a type that
    takes it (`labelledOperationTakes`).
  - A label the type does not take is refused `invalidSyscallNumber`, seL4's
    `IllegalOperation`.
  - The compiled entry runs `selectedOperationCodeK`, which allocates nothing.
    The compiled frame decode asks the operation code before it builds the
    message info, so a label that selects no operation allocates nothing
    either; the message info's refusal still answers first.
  - The untyped reset is retired, and its code 37 is reserved beside 8 and 34
    (`SyscallId.retiredNumbers`). A retype through a capability with no
    derivation child resets the untyped (§8.6).
- **The answer.** Only a Call is answered with an error frame. Any other
  refused syscall resumes with the registers it trapped with
  (`SyscallOutcome.resumes`). The HAL's `SvcOutcome::Resumed` restores them.
  - A syscall writes only the registers seL4 writes. A Send, NBSend or Yield
    returns the caller's own words. Message delivery writes only `copyMRs`'s
    registers, and a signal wake only the badge register. The value-returning
    invocations reply only on Call.
  - A caller its syscall leaves unanswered has no frame
    (`SyscallOutcome.blocks`). seL4's `handleInvocation` replies only to a
    caller still `Restart` after the invocation, so the reply goes to a
    runnable caller (`TCB.isRunnable`), whichever thread its core runs next.
    A caller blocked in IPC, suspended by its own syscall (a self-suspend, a
    Call that links no reply) or destroyed (its own last capability deleted)
    is answered nothing, and nothing is staged into its saved context
    (`syscallReturnOutcome`, `syscallSuccessOutcome_returns_runnable`). The
    core resumes the thread the committed state runs on it
    (`restoreTargetOnCore`).
  - A caller stopped inside its own syscall resumes where seL4 resumes it
    (WS-SX SX45). A Call that links no reply leaves its caller `Inactive`
    with its restart PC at its `SVC`, as seL4-MCS's `sendIPC` and
    `receiveIPC` write neither `FaultIP` nor `NextIP`: the model has one
    program counter, so every writer of that caller moves it to the restart
    PC (`TCB.inactiveAfterCall`, `TCB.restartPc`), and a later `TCB_Resume`
    re-issues the call. A fault sender's restart PC is its fault record's
    (`FaultContext.faultIP`), so its `Inactive` write keeps its context
    (`SendPayload.rewindsCaller`, `endpointCallCrossCoreDispatch_fault_savedRegsUnwritten`).
    A thread that suspends itself resumes past its `SVC`, as seL4's
    `suspend` calls `updateRestartPC`. The caller is descheduled before the
    write (`endpointCallCrossCoreDispatchChecked_caller_not_runnable`), so
    no core's register bank changes.
  - NBSend, NBRecv and NBWait do not block. An NBSend to an endpoint with no
    receiver drops the message, and its drop decision is non-interfering
    (`sendDropsMessage_lowEquivalent`).
  - A capability fault is dropped by seL4's phase rule (`syscallDropsFault`),
    and the drop is recorded in the refusal ledger.
- **Page_Unmap and Page_Map.** Page_Unmap is invoked on the frame capability
  and reads no message word (`vspaceUnmapFrameCap`). It unmaps the mapping the
  capability records, then clears that record. A capability that records no
  mapping unmaps nothing. It allocates nothing: the record clear's questions
  and the object table's no-resize test are asked before any write
  (`vspaceUnmapFrameCapAdmittedAt`), and the teardown and the clear then write
  the state in place (`vspaceUnmapFrameCapPerformAt`,
  `vspaceUnmapFrameCap_eq_performAt`). Page_Map onto an entry in use answers
  `seL4_DeleteFirst`, and `mappingConflict` is retired. Unify takes the
  `(asid, vaddr)` decode that Unmap used to take.
- **IPC as seL4 runs it.**
  - A receive, and ReplyRecv's receive, first complete the thread's active
    bound notification (`receiveIPC`).
  - ReplyRecv answers its caller in the reply step, before the receive
    (`doReplyTransfer` before `handleRecv`): the caller's frame is written,
    or its fault answered (a restart or an abandon), after the reply leg, the
    pop and the reply's capability transfer. The priority reversion and the
    holder's deschedule run after the receive. The in-place forms answer in
    the same order (`endpointReplyRecvAnsweringOnCore`,
    `replyRecvReplyStepState`).
  - A refused reply lets ReplyRecv's receive run, as `doReplyTransfer`
    returns with nothing to do: a caller not found, not blocked on reply, or
    a reply leg the flow gate denies takes the receive alone, and the reply's
    error is dropped (`replyRecvReplyAnswers`). The reply's donation pop is
    admitted on the entry state, before the reply leg writes, so a pop
    refusal refuses the whole syscall with nothing written
    (`replyRecvPopAdmits`).
  - A refusal after ReplyRecv's reply keeps the reply, as seL4's
    `handleRecv` leaves it: a refused receive, or a refused post-receive
    donation, reports the nothing-received outcome (the priority reversion,
    and the holder's deschedule where the pop returned a context) on the
    state the refusing step stopped in (`replyRecvTransferStoppedState`).
    A step that refuses before its first write returns the state it was
    handed, so nothing is held; the donation is admitted before its first
    write (`donationPushRefusal?`). These refusals are reachable only off the
    invariant.
  - ReplyRecv reads its receive capability after the reply, as seL4's
    `handleRecv` runs after `handleInvocation`: where the reply answers a
    caller and the receive capability is not found, of the wrong kind,
    without the receive right or flow-denied on the entry state, the reply
    step runs and the receive capability's lookup, checks and flow gate run
    on the state it left (`dispatchReplyRecvAfterReply`,
    `dispatchReplyRecvAfterReply_eq_sel4Order`). A bad receive capability
    answers the caller, then delivers `CapFault(epCPtr, true)` on the
    post-reply state. The reply step keeps every CNode's slots
    (`CNodeSlotsKept`), so the declared lock set needs no second
    acquisition. A passive server whose lent context the reply returned
    stays its core's current thread until the scheduling point, as seL4's
    `rescheduleRequired` leaves `ksCurThread`; the scheduling point then
    takes it off the core without re-enqueueing it if it is still current
    with no context (`dropReturnedContextCaller`), so no thread runs
    without a context. A refusal carries exactly the taint edges of what it
    did (`replyRecvRefusalTaint`, `replyRecvReceiveLegRefusalTaint`,
    `replyRecvEntryRefusalTaint`). Compiled, the after-reply route
    allocates nothing: the reply leg and pop run in place and the receive
    endpoint is read on the state they left, each fast form equal to the
    specification's route (`replyRecvAfterReplyRoute_eq`).
  - **The state-hold gate.** A call that passes the state at a destructive
    position while its caller keeps the state live makes the callee meet a
    shared state and copy it. Tier 2's `lake exe state_hold_gate` reads the
    compiled IR the committing exports reach and finds every such call, and
    every value that may hold the state passed at a destructive position
    while another live value may share its storage. Sharing is
    over-approximated by construction: every value may share what its type
    allows, each IR construct has a transfer rule with a planted witness (the
    gate fails on a construct with no rule), only proved rules remove a
    case, and a derivation that fails or is partial takes the worst case or
    fails the gate; an unseen callee, an unseen closure's code and an extern may write
    what a closure they are handed captured. A declaration code the gate
    does not see may call (a root, an export, an initializer, a closure's
    target) has parameters no known caller resolves and that may share
    anything, and a write through a parameter writes every parameter it may
    share with. Every closure built or kept over such a value at a
    destructive position counts too, however the application was decided. Each must be
    on the pinned list (`SeLe4n/Testing/StateHoldPins.lean`), which may only
    shrink, and each pinned entry must still have its holds behind it. A
    closure application is decided by the argument types the compiler records,
    by flow, or at a worst callee that makes no hold; any other fails the gate.
  - **The compiled-reach gate.** Specifications never compile: Tier 2's
    `scripts/check_compiled_reach.py` walks the IR of every module the kernel
    archive compiles from its roots, the kernel image's `@[export]` and
    `[init]` declarations read from their attributes. A compiled
    declaration they do not reach is a standalone `@[inline]` copy, a copy
    the compiler derived from a reached constant, or on a pin
    (`scripts/compiled_reach_pins.json`) that may only shrink: reached by
    nothing, or reached only from `Main`, the suites or the probe libraries,
    each such entry with its reason. A specification an `@[csimp]` theorem
    replaces and nothing compiled reaches is `noncomputable`. Every
    `extern "C"` symbol the HAL declares and its assembly does not define
    is a reached declaration's, an image module's initializer or a test
    library's root, or the gate fails. The linked images' symbols outside
    the roots' call graph are pinned per board
    (`scripts/kernel_image_survivors.json`), both ways, and an image that
    leaves a reference undefined is refused. WS-KI empties both pins.
  - A Call that links no reply delivers its message and leaves the caller
    `Inactive` (`sendIPC`, `receiveIPC`). This happens when no reply object
    waits, or when the sender holds neither Grant nor GrantReply. It runs in
    place on every arm, the long, capability-carrying and fault arms included.
  - A Call whose caller has no TCB is refused `objectNotFound` on every arm.
- **Scheduling contexts and notifications.**
  - A notification and a scheduling context carry each other's link
    (`Notification.schedContextCode`, `SchedContext.notificationCode`).
  - The two ends always name each other (`notificationLinksAgree`, the
    proof-layer bundle's 23rd conjunct). Every kernel entry keeps it through
    its run-queue stages (`RunQueueLinkStage.notificationLinks`): the bind
    links two unbound ends, every unbind clears both ends together, a retype
    creates unbound objects, a retire erases only unbound ones, and the boot
    admits no bound end.
  - SchedContext_Bind takes a notification capability
    (`schedContext_bindNtfn`).
  - SchedContext_Unbind refuses the context of the executing core's current
    thread (`schedContextRunsOn`, seL4's check of `sc_tcb` against
    `ksCurThread`). It unbinds the holder, whether it holds the context by
    binding or by donation (seL4's `schedContext_unbindTCB`), then the
    notification, then lets go of the reply stack the context heads
    (`schedContextUnbindReply`, seL4's `schedContext_unbindReply`): the head
    reply's upward link and the context's head are cleared, and the callers
    below keep waiting on their replies. Finalisation of a context runs the
    same `schedContextUnbindReply`.
  - SchedContext_UnbindObject (label 36) unbinds a thread or a notification
    from the context. On a thread it unbinds that thread alone, as seL4 does,
    and leaves any stack the context heads in place.
  - Finalisation of either end clears the link at both ends, and the retire
    guards read it.
  - A notification lends its context to a thread that holds none
    (`maybeDonateSchedContext`, seL4's `maybeDonateSchedContext`) when a
    signal wakes a waiter or a bound receiver, and when a receive completes on
    the notification. The thread gives it back when it blocks again
    (`maybeReturnSchedContext`, seL4's `maybeReturnSchedContext`) whenever
    it holds the notification's context, by binding or by donation.
  - The checked kernel flow-checks every lend on static labels, beside the
    invariant `contextLendersLabelsEqual` (every lender on a context's reply stack
    carries the context's label), which every kernel entry carries. A
    notification lends as seL4-MCS does, unchecked: the woken thread carries
    the notification's label (`notificationLabelsAgree`) and the notification
    the context's, so D30's check was unreachable and SX22 (`v0.37.51`)
    deleted it; a Call, a received Call and a fault lend the caller's context as seL4-MCS does,
    with no check of their own: the caller carries the context's label
    (`bindingLabelsEqual`), so D28's refusal was unreachable and SX19
    (`v0.37.48`) deleted it with the `lend` argument it fed. SchedContext_Bind binds a context heading a
    reply stack, and a thread lending its own frame's context, as seL4
    does; the checked dispatch admits a stack's head only where the
    context's label flows to the thread (`schedContextBindLabelGate`, D25).
  - reply_pop takes seL4's held arm where its recipient already holds a
    context: the head is popped and the context stays with its holder, a
    `.bound` holder kept bound (`keepDonatedSchedContext`, in place at every
    pop site). The destroy of a thread holding a lent context unbinds it, as
    `schedContext_unbindTCB` does, and never refuses
    (`cancelDonationArmOnCore_ok`).

### 6.3 Cache Coherency & Memory Ordering Assumptions
The seLe4n model makes the following cache coherency and memory ordering
assumptions for the initial single-core RPi5 target:

1. **Single-core assumption**: The RPi5 target uses one Cortex-A76 core.
   Single-core execution eliminates most cache coherency concerns — all loads
   and stores from the same core observe a consistent memory view without
   explicit cache maintenance.

2. **MMIO requires barriers**: Device register accesses (MMIO) are *not*
   subject to normal memory ordering guarantees. All MMIO operations must use
   explicit ARM64 memory barriers:
   - **Reads**: `DMB` (Data Memory Barrier) after read to ensure the value
     is visible before subsequent dependent accesses.
   - **Writes**: `DSB` (Data Synchronization Barrier) before write to ensure
     prior writes complete before the device register update.
   - **Configuration writes**: `ISB` (Instruction Synchronization Barrier)
     after writes to system configuration registers (e.g., MMU, GIC) to
     flush the instruction pipeline.

   The MMIO adapter (`Platform/RPi5/MmioAdapter.lean`) models these barriers
   as fields on `MmioOp`. The `MemoryBarrier` inductive (DMB, DSB, ISB)
   captures the three ARM64 barrier types.

3. **DMA coherency is out of scope**: Direct Memory Access (DMA) coherency
   requires explicit cache clean/invalidate operations and is not modeled.
   DMA is relevant only for device drivers (USB, SD, network), which are
   outside the kernel's formal boundary. DMA coherency will be addressed in
   WS-U if multicore or DMA-capable device drivers are targeted.

4. **TLB coherency**: TLB invalidation after page table modifications is
   modeled via `adapterFlushTlb` (full flush), `adapterFlushTlbByAsid`
   (per-ASID flush), and `adapterFlushTlbByVAddr` (per-page flush). The
   production dispatch path applies the **targeted** per-`(ASID, VAddr)`
   flush (`vspaceMapPageWithFlush` → `adapterFlushTlbByVAddr`, AJ4-B — this
   replaced the former full-TLB flush), and targeted-flush machinery is
   consumed by production retype cleanup and the SM7 TLB-shootdown protocol
   (§8.7). See §8.7 for the full flush-requirement table.

### 6.4 Hardware Limitations
The H3 hardware binding targets **single-core operation** on Raspberry Pi 5:

1. **Single-core execution**: H3 uses Cortex-A76 core 0 only. The remaining
   3 cores are held in a WFE (Wait For Event) loop by the AG4-E boot sequence
   (`sele4n-hal/src/boot.S`). All kernel state is core-local — no spinlocks,
   no inter-processor interrupts (IPI), no cross-core scheduling.

2. **SMP implications**: Symmetric multiprocessing is implemented in WS-SM
   (pre-v1.0.0), tracked in
   [`docs/planning/SMP_MULTICORE_COMPLETION_PLAN.md`](../planning/SMP_MULTICORE_COMPLETION_PLAN.md).
   The phased plan delivers each capability in its own sub-plan:
   - Per-core run queues with work-stealing or affinity-based scheduling →
     [`SMP_PER_CORE_SCHEDULER_PLAN.md`](../dev_history/planning/SMP_PER_CORE_SCHEDULER_PLAN.md)
   - IPI for cross-core preemption notification (SGI INTID 0–4 reserved at
     SM0.H) and TLB shootdown →
     [`SMP_TLB_SHOOTDOWN_PLAN.md`](../dev_history/planning/SMP_TLB_SHOOTDOWN_PLAN.md)
   - Verified ticket lock + RW lock primitives for shared kernel state →
     [`SMP_VERIFIED_LOCK_PRIMITIVES_PLAN.md`](../dev_history/planning/SMP_VERIFIED_LOCK_PRIMITIVES_PLAN.md)
   - Per-object lock acquisition discipline (LockId total order from SM0.I) →
     [`SMP_PER_OBJECT_LOCKS_PLAN.md`](../dev_history/planning/SMP_PER_OBJECT_LOCKS_PLAN.md)
   - Cache coherency model (MOESI on Cortex-A76, managed by hardware; software
     ensures proper barrier usage via `BarrierKind` selection from SM0.F) — no
     dedicated sub-plan; lives inside per-object lock primitives
   - Per-core TLB flush coordination (currently single-core TLBI suffices) →
     [`SMP_TLB_SHOOTDOWN_PLAN.md`](../dev_history/planning/SMP_TLB_SHOOTDOWN_PLAN.md)
   - Per-core exception vector tables and interrupt routing →
     [`SMP_RUST_HAL_PLAN.md`](../dev_history/planning/SMP_RUST_HAL_PLAN.md)
   - Per-core kernel state (run queue head, current thread, idle TCB) →
     [`SMP_PER_CORE_STATE_PLAN.md`](../dev_history/planning/SMP_PER_CORE_STATE_PLAN.md)
   - Cross-core IPC fast-path →
     [`SMP_CROSS_CORE_IPC_PLAN.md`](../dev_history/planning/SMP_CROSS_CORE_IPC_PLAN.md)
   - Information-flow projection under SMP →
     [`SMP_INFORMATION_FLOW_PLAN.md`](../dev_history/planning/SMP_INFORMATION_FLOW_PLAN.md)
   WS-SM Phase SM0 (foundations & honesty patches) closes the type-level
   scaffolding (CoreId, LockKind, LockId, SgiKind, SharingDomain,
   BklState) at v0.31.3; SM1..SM10 wire those types into runtime state.

   WS-SM Phase SM1.A (PSCI completion) extends the Rust HAL's PSCI
   surface to the full ARM DEN0022D §5 subset (`cpu_off`,
   `affinity_info`, `system_off`, `system_reset`, `psci_version`,
   `migrate_info_type`).  WS-SM Phase SM1.B (closes SMP-M4) populates
   the per-CPU data block (`PerCpuData` in
   `rust/sele4n-hal/src/per_cpu.rs`) and exposes
   `current_core_id_from_tpidr()` via the new
   `ffi_current_core_id` FFI export; the Lean side wraps it as
   `Concurrency.currentCoreId : BaseIO CoreId` in
   `SeLe4n/Kernel/Concurrency/Runtime.lean`, where the typed `CoreId
   = Fin numCores` return value is range-checked against `numCores`.
   `TPIDR_EL1` is written on every core's first kernel-mode entry
   (`boot.rs::rust_boot_main` Phase 4 for the boot core,
   `boot.S::secondary_entry` for secondaries), so an
   `mrs xN, tpidr_el1` instruction is a single-cycle per-core lookup
   on Cortex-A76.

   WS-SM Phase SM1.C (closes SMP-C2) rewrites
   `rust_secondary_main` as the full per-core boot pipeline:
   (1) wait on `CORE_READY[i]` with bounded WFE for the primary's
   PSCI authorization signal; (2) `mmu::init_mmu_secondary(core_id)`
   re-applying the AK5-C SCTLR_EL1 bitmap via the shared
   `init_mmu_per_core` helper (TTBRs point at the primary's
   shared boot L1 table); (3)
   `boot::install_exception_vectors()` for VBAR_EL1
   (shared call with the primary's `rust_boot_main` Phase 2);
   (4) `gic::init_cpu_interface_secondary(core_id)` for the
   banked-per-core GIC CPU interface; (5)
   `timer::init_timer_secondary(tick_hz)` arming this core's
   `CNTP_CVAL_EL0` without resetting the primary's monotonic
   `TICK_COUNT`; (6) `enable_irq()` to unmask PSTATE.I; (7)
   jump into the Lean kernel via
   `lean_secondary_kernel_main(context_id)`, which resolves to
   `SeLe4n.Kernel.secondaryKernelMain` (defined in
   `SeLe4n/Kernel/SecondaryEntry.lean` with
   `@[export lean_secondary_kernel_main]`).  At SM1.C the Lean side
   is a placeholder `pure ()`; SM5 replaces it with the per-core
   scheduler entry.  Three `build.rs` regression scanners pin the
   primary/secondary call-site symmetry and the SM1.C.5 init-helper
   call chain at build time.

   WS-SM Phase SM1.D (v0.31.6) wires `rust_boot_main` Phase 5 to
   parse the DTB-supplied `/chosen/bootargs` cmdline via the new
   `cmdline.rs` module — a self-contained FDT walker (fuel-bounded,
   depth-bounded) extracts the bootargs, the `parse_cmdline`
   token parser produces a typed `CmdlineConfig`, and
   `apply_cmdline_and_start_smp` writes `smp::SMP_ENABLED` then
   dispatches `bring_up_secondaries_with_limit` (SM1.D.6 limit-aware
   variant).  **Default from v0.32.142 is `smp_enabled=true
   smp_max_cores=4`; operators opt OUT via the kernel command line.**
   Maintainer decision #7 puts SMP on by default at v1.0.0 "once SM5
   lands", and SM5.I — serialising kernel entry — landed at v0.32.142,
   so the precondition is met.  It was `false` from v0.32.136 to
   v0.32.141, because `Platform.FFI.modifyGetKernelState` is an
   `IO.Ref.modifyGet` and booting secondaries by default would
   make a lost transition reachable on the first bootable image.  The
   default flips back in the change that lands SM5.I.  A new
   `scan_boot_rs_calls_cmdline_smp_startup`
   build-script scanner pins the Phase-5 call sites textually so a
   refactor cannot silently disable the cmdline parse.

   WS-SM Phases SM1.E/F/G/H (v0.31.7) complete the SM1 Rust HAL
   surface required for SM5+ per-core kernel state to land on a
   fully-functional cross-core HAL.  SM1.E adds 8 broadcast TLBI
   wrappers (4 IS-variants `tlbi_*is` for inner-shareable
   broadcast + 4 OS-variants `tlbi_*os` for outer-shareable) plus
   the `tlbi_for_sharing(domain, op)` dispatcher with typed
   `SharingDomain` and `TlbInvalidation` enums; the dispatcher is
   surfaced to Lean via the typed wrapper
   `SeLe4n.Kernel.Architecture.tlbiForSharing` (in
   `TlbiForSharing.lean`) backed by `ffiTlbiForSharing` FFI export.

   **The four OS-variants are FEAT_TLBIOS and Cortex-A76 is not**
   (WS-RR RR1.4, `v0.34.41`).  `TLBI VMALLE1OS / VAE1OS / ASIDE1OS /
   VALE1OS` are introduced by FEAT_TLBIOS, mandatory from ARMv8.4-A
   (ARM ARM D8.13.2).  The RPi5's BCM2712 is a Cortex-A76, which is
   ARMv8.2-A, so on the project's first hardware target those four
   encodings are UNDEFINED.  Each wrapper therefore probes
   `ID_AA64ISAR0_EL1.TLB` (bits [59:56]) and takes
   `cpu::fatal_halt()` when the field reads zero.  It does **not**
   fall back to the inner-shareable variant: a platform binding that
   selected `SharingDomain.Outer` did so because it has PEs outside
   the inner-shareable domain, and servicing only the inner one would
   leave live stale translations on the rest — the stale-mapping
   hazard the SM7 shootdown protocol exists to close.  All platform
   bindings are `.inner` today (`RPi5Platform` and the three Sim
   contracts), so the halt is unreachable; the constraint binds any
   future multi-cluster port.  The instructions assemble under a
   scoped `.arch_extension tlb-rmi` / `notlb-rmi` bracket rather than
   by raising the crate's target features to ARMv8.4-A, which would
   let the compiler emit v8.4 instructions anywhere on a target that
   cannot execute them.  Neither property was observable until RR1
   compiled the HAL for an AArch64 target for the first time:
   `cargo check` stops before code generation and reported all four
   sites clean.
   SM1.F adds the GICD_SGIR-based SGI primitive surface
   (`gic::send_sgi`, `send_sgi_to_self`, `send_sgi_to_all_but_self`)
   plus the `register_sgi_handler` / `dispatch_sgi` handler-table
   infrastructure; each send-SGI variant emits `dsb ish` BEFORE
   the GICD_SGIR write per ARM ARM B2.7.5, pinned by the
   `scan_gic_rs_send_sgi_emits_dsb_ish` build scanner.  SM1.G
   audits the `UartLock` for SMP correctness (Acquire/Release
   semantics + per-acquire DAIF mask) and adds the
   `kprintln_core!` macro for per-core attributed boot tracing.
   SM1.H wires three QEMU SMP integration tests
   (`test_qemu_smp_bringup.sh` for `-smp 4`,
   `test_qemu_smp_minimal.sh` for `-smp 2`,
   `test_qemu_smp_sgi_roundtrip.sh` for cross-core SGI) into the
   tier-4 nightly slot, replacing the SM0.T SKIP-only stub.

   **WS-SM Phase SM1.I (v0.31.8) closes SM1**.  Six sub-tasks
   complete the miscellaneous HAL improvements that act as
   SM5 landing seams: `trap.rs::handle_irq_per_core` per-core
   IRQ handler entry (reads TPIDR_EL1, records per-core stats,
   dispatches via `gic::dispatch_irq` with per-core attribution
   in the unhandled-INTID log line; SM5 will swap the assembly
   entry vector to this function); per-core IRQ priority masking
   documentation (GICC_PMR per-core banking + DAIF.I per-PE
   scoping); per-core idle-wait primitives at three layers
   (`cpu::idle_wait` / `ffi_idle_wait` / `Concurrency.idleWait`);
   new `per_cpu_stats.rs` module with cache-line aligned
   `PerCpuStats` cohabiting six AtomicU64 counters
   (`irq_count`, `timer_tick_count`, `sgi_count`,
   `syscall_count`, `vmfault_count`, `user_exception_count`)
   wired to the synchronous-exception handler per EC branch;
   SEV / WFE coordination documentation; 8 cross-core test
   scenarios in `smp::tests::sm1i6_*`.  New build-script
   scanner `scan_trap_rs_handle_irq_per_core_intact` pins the
   SM1.I.1 contract.  593 HAL tests at v0.31.8 (510 at SM1.E/F/G/H close + 83 SM1.I including audit-pass refinements at
   v0.31.7).  WS-SM SM1 acceptance gate (per
   `docs/dev_history/planning/SMP_RUST_HAL_PLAN.md` §8) all items checked.

   **WS-SM Phase SM2.A (v0.31.9) opens SM2** — the **verification-
   quality elevation** that distinguishes seLe4n from seL4: the
   lock primitives themselves are formally specified in Lean
   against an abstract operational semantics of ARMv8.1-A LSE
   atomic operations.  SM2.A is the abstract memory model
   foundation that SM2.B (TicketLock) and SM2.C (RwLock)
   release-acquire pairing proofs consume.  Twelve sub-tasks
   landed in one cut in `SeLe4n/Kernel/Concurrency/MemoryModel.lean`
   (~700 LoC):

   - `MemoryOrder` inductive with 5 constructors mapping to ARM
     ARM B2.3.7 release/acquire semantics (`.relaxed`, `.acquire`,
     `.release`, `.acqRel`, `.seqCst`) and `isAcquire` /
     `isRelease` Bool selectors.
   - `AtomicLocation` struct (single `id : Nat` field) with three
     concrete encoding helpers (`nextTicketOf`, `servingOf`,
     `rwLockStateOf`) reserving slot offsets per lock instance.
   - `MemoryEvent` structure (6 fields capturing the per-event
     observation: which core, which location, isWrite, memory-
     order tag, value, per-core seqNum).
   - `MemoryTrace` structure (event sequence) plus `.empty` seed,
     `.append e` extension, and three structural witnesses.
   - `MemoryTrace.wellFormed` predicate (events Nodup +
     per-core Pairwise seqNum monotonicity) with auto-derived
     `Decidable` instance; `eventPos` (canonical position via
     `List.idxOf`) plus four bridging properties for
     positional reasoning.
   - `synchronizesWith` (9-conjunct relation per ARM ARM B2.3.7
     — both endpoints in trace, release-store + acquire-load,
     same location, observed=released value, positional
     ordering) with two relaxed-rejection witnesses.
   - `sequencedBefore` (4-conjunct relation — both endpoints in
     trace, same core, smaller seqNum); `happensBefore`
     inductive (3 constructors: `.seq`, `.sync`, `.trans`); the
     `happensBefore_in_trace` and
     `happensBefore_strict_positional` foundational lemmas.
   - The four canonical partial-order theorems
     (`happensBefore_irreflexive`, `happensBefore_transitive`,
     `happensBefore_antisymmetric`, aggregate
     `happens_before_partial_order`) plus
     `happens_before_strict_partial_order` (kernel-convenient
     form) and `happensBefore_no_cycle` (smoke-test form).

   **`tests/MemoryModelSuite.lean`** (NEW, ~675 LoC): 64
   surface anchors + 39 decidable examples + 50 runtime
   assertions via `lake exe memory_model_suite`, wired into
   Tier 2 (negative) and Tier 3 (invariant surface).  Module
   reachability: staged via `SeLe4n/Platform/Staged.lean`
   (allowlist entry per WS-RC R12.B partition gate); SM2.B
   (TicketLock) is the first runtime exerciser.

   **Audit-pass refinements** (included in v0.31.9):

   - Non-strict `≤` per-core seqNum monotonicity in `wellFormed`
     (not strict `<` as in the plan pseudocode) to support
     ARMv8.1-A LSE atomic RMW operations.  The plan §3.1.3
     commentary explicitly says RMW ops are modelled as two
     events sharing one `seqNum`; strict `<` would reject all
     RMW traces (including `TicketLock.acquire`'s `next_ticket
     .fetch_add(1, Acquire)`).  Strict ordering for
     `happensBefore.seq` is preserved by the strict `<` in
     `sequencedBefore`, so the partial-order theorems are
     unchanged.
   - Eight helper-theorem lifters added for SM2.B/SM2.C
     consumers: `sequencedBefore_implies_happensBefore`,
     `synchronizesWith_implies_happensBefore`,
     `MemoryTrace.wellFormed.nodup`,
     `MemoryTrace.wellFormed.pairwise`,
     `happensBefore_endpoints_in_trace_with_pos`,
     `MemoryTrace.singleton_wellFormed` (operational-semantics
     base case), `MemoryTrace.wellFormed_append` (inductive
     step that lets SM2.B/C build long well-formed traces from
     per-operation steps via structural fold).

   **Axiom budget for SM2.A**: 0 Lean axioms, 0 sorries.  All
   ARMv8.1-A LSE semantics enter operationally as constraints
   on the trace shape.

2.5. **WS-SM Phase SM2.B (post-v0.31.9) completes SM2.B** — the
   verified TicketLock primitive.  Closes the second sub-phase
   of SM2 ("Verified Lock Primitives") with all 16 sub-tasks
   landed.  See `docs/dev_history/planning/SMP_VERIFIED_LOCK_PRIMITIVES_PLAN.md`
   §5.2 for the full plan.

   **Abstract spec** (`SeLe4n.Kernel.Concurrency.Locks.TicketLock`):
   `TicketLockState` 4-field structure (`nextTicket`, `serving`,
   `pending`, `held`) with `Repr`, `Inhabited`, `DecidableEq`
   derived.  `unheld` canonical seed.  `TicketLockOp`
   3-constructor inductive (`tryAcquire`, `release`,
   `observeServing`).  Operational semantics:
   `observeServing`, `applyOp` (with fast-path immediate-promote),
   `promotePending`, `releaseAndPromote`.

   **8-conjunct well-formedness** (improvement over plan's 7):
   INV-T1 (counter monotonicity), INV-T2 (pending tickets in
   `(serving, nextTicket)`), INV-T3 (holder ticket = serving),
   INV-T4 (pending tickets Nodup), INV-T5 (holder ticket not in
   pending), INV-T6 (pending cores Nodup), INV-T7 (holder core
   not in pending), and the new **INV-T8 (count parity)**:
   `nextTicket = serving + |pending| + heldCount`.  The
   7-invariant form admits a non-reachable state
   `(held = some _, serving = nextTicket)` that
   `applyOp .tryAcquire` cannot exit via a wf-preserving step;
   INV-T8 (the natural structural invariant — every issued
   ticket is accounted for by being served, pending, or held)
   closes the gap exactly.  Decidable via `unfold` plus
   `inferInstance`, with Bool-encoded helpers
   (`pendingInRange`, `heldCount`, `holderTicketIsServing`,
   `holderTicketDisjointFromPending`,
   `holderCoreDisjointFromPending`) plus 4 `*_iff` bridge
   theorems for Prop-form use in proofs.

   **6 substantive theorems** (plan §10 catalogue T-01..T-06):
   * `ticketLock_mutex` — at most one holder per state.
     `Option.some` injectivity argument.
   * `ticketLock_wf_invariant` — wf preserved by every kernel-
     facing transition (`tryAcquire`, `releaseAndPromote`,
     `observeServing`).  Aggregates three per-op preservation
     theorems with 4-branch case analyses and 8-invariant
     verification per branch (~530 LoC total proof).
   * `TicketLockState.applyOp_nextTicket_monotone` — `applyOp` is monotone on `nextTicket`.
     `ticketLock_fifo_trace` folds over operation lists.
   * `ticketLock_bounded_wait` — `nextTicket ≤ serving + numCores`
     for any wf state.  Pigeonhole-style: pending cores plus
     optional holder form a Nodup CoreId list ≤ numCores; INV-T8
     gives the structural bound.
   * `ticketLock_release_acquire_pairing` — bridges to SM2.A
     `MemoryModel`.  Given matching events on the `serving`
     location with matching value + positional ordering, the
     events `synchronizesWith` per the abstract memory model.
     Companion `_happensBefore` lifts to happens-before.
   * `ticketLock_reachability` — every state reachable from
     `unheld` via kernel transitions is wf.  Uses a
     `KernelStep` inductive (3 constructors: `acquire` /
     `release` / `observe`; raw `applyOp .release` excluded
     because it doesn't preserve full wf) and `Reachable` (RT
     closure).  Proof by induction citing per-op preservation.

   Plus determinism witnesses (`ticketLock_applyOp_deterministic`,
   `ticketLock_promotePending_deterministic`).  The preservation
   theorems are `ticketLock_tryAcquire_preserves_wf` and
   `ticketLock_releaseAndPromote_preserves_wf`; their closure-form
   aliases were exact copies and were deleted (WS-SX SX50).

   **Rust impl** (`rust/sele4n-hal/src/ticket_lock.rs`):
   structural refinement of the Lean spec.  `TicketLock`
   `#[repr(C, align(64))]` (cache-line aligned), two
   `AtomicU64` fields, three public methods (`acquire`,
   `release`, `with_lock`), RAII `TicketLockGuard<'a>`.
   `next_ticket.fetch_add(1, Acquire)` captures the ticket;
   spin-loop on `serving.load(Acquire)` with `wfe_bounded`
   parks waiters in low-power state.  `release` does
   `serving.fetch_add(1, Release)` followed by `sev` broadcast.
   21 unit tests including panic-safety
   (`with_lock_releases_on_panic`), cross-thread mutex stress
   (4 threads × 1000 ops, no lost updates), cross-thread FIFO
   observation, cache-line alignment, signature pinning,
   100-cycle monotone counter.  Zero clippy warnings.

   **Axiom budget for SM2.B**: 0 Lean axioms, 0 sorries.
   `TicketLock.lean` ~1830 LoC of which ~640 LoC are
   substantive proofs (wf-preservation across all transitions
   plus helper lemmas).

2.6. **WS-SM Phase SM2.C (post-v0.31.9) completes SM2.C** — the
   verified RwLock primitive (reader-writer lock with bit-packed
   atomic state).  Closes the third sub-phase of SM2 with all 22
   sub-tasks landed.  See
   `docs/dev_history/planning/SMP_VERIFIED_LOCK_PRIMITIVES_PLAN.md` §5.3 for
   the full plan.

   **Abstract spec** (`SeLe4n.Kernel.Concurrency.Locks.RwLock`,
   which re-exports its state types from
   `SeLe4n.Kernel.Concurrency.Locks.RwLockState`):
   `AccessMode` inductive (`.read` / `.write`).  `RwLockState`
   3-field structure (`writerHeld : Option CoreId`, `readers :
   List CoreId`, `waiters : List (CoreId × AccessMode)`).
   `unheld` canonical seed.  The kernel-object model
   (`Model/Object/Types.lean`, `Reply.lean`, `SchedContext/Types.lean`)
   imports only the types-only `Locks.RwLockState` module, so the
   lock's operational specification and proofs are not in the
   model layer's import closure (v0.36.44).  `RwLockOp` 5-constructor inductive
   (`tryAcquireRead`, `releaseRead`, `tryAcquireWrite`,
   `releaseWrite`, `cancel`).  `cancel` (v0.34.51) is the
   withdrawal a two-phase-locking growing phase needs: it
   removes the core's entry from `waiters` and writes nothing
   else, so it is neither a release nor an admission.
   Operational semantics: `applyOp` with a
   uniform `coreInvolved` top-level no-op gate (audit-fixed —
   the plan's pseudocode had three separate "is core already
   involved" checks that missed sub-cases, allowing INV-R4
   violations; the consolidated check covers reader-set / writer-
   held / waiter-list membership in one decidable predicate).
   Promotion helpers: `promoteWaitersOnWriterRelease` (consumes
   contiguous reader prefix via `takeWhile (·.2 = .read)`, or
   the single writer head); `promoteWaitersIfReadersEmpty`
   (same shape, called from `releaseRead` after the reader-
   count drops to zero).

   **5-conjunct well-formedness** (improvement over plan's 4):
   INV-R1 (writer-readers exclusion: writerHeld.isSome → readers
   = []), INV-R2 (readers Nodup), INV-R3 (waiters cores Nodup),
   INV-R4 (waiters disjoint from current holders), and the new
   **INV-R5 (FIFO admission discipline)**: `waiters ≠ [] →
   writerHeld.isSome ∨ readers ≠ []`.  The 4-invariant form
   admits unreachable-but-locally-wf states with non-empty
   waiters and no holders, from which `tryAcquireWrite` could
   produce an INV-R4 violation by acquiring for a core already
   sitting in the waiters queue.  INV-R5 is the RwLock analog
   of SM2.B's INV-T8 — both close reachability gaps.
   Decidable via `unfold` + `inferInstance`, with Bool-encoded
   helpers (`writerReadersExclusion`, `waitersDisjointFromHolders`,
   `fifoAdmissionDiscipline`) plus 3 `*_iff` bridge theorems.

   **10 substantive theorems** (plan §10 catalogue R-01..R-10):
   * `RwLockState.wf_writerReadersExclusion` — INV-R1 in extracted form.
   * `rwLock_reader_multiplicity` — constructive existence
     witness: ∃ s, s.wf ∧ s.readers.length ≥ 2 (built by two
     sequential `tryAcquireRead` ops from `unheld`).
   * `rwLock_fifo_admission` — **substantive structural drop-
     prefix claim** (audit-fixed; the plan's pseudocode would
     have been a trivial tautology).  The theorem states:
     ∃ k, `s.promoteWaitersOnWriterRelease.waiters = s.waiters.drop k`.
     Three cases (empty / writer head / reader head with
     batch-promote) yield k = 0 / 1 / takeWhile-length
     respectively.  Companion `rwLock_fifo_admission_readers_empty`
     for the `releaseRead` promote path.  Corollaries
     `rwLock_promote_subset_of_waiters` and
     `rwLock_promote_pair_in_drop` derive order preservation.
   * `rwLock_bounded_wait_read` —
     `readers.length + waiters.length + (writerHeld ? 1 : 0) ≤
     numCores` for any wf state.  Pigeonhole-style: all involved
     cores are distinct (by INV-R2, INV-R3, INV-R4 + Nodup-fst
     witness), so the combined Nodup CoreId list has length ≤
     numCores.  The bound is on the queue the two modes share, so
     it is one theorem for readers and writers (a writer-specific
     bound would require runtime critical-section duration
     hypotheses outside the spec's scope).
   * `rwLock_release_acquire_pairing_read` — one theorem for both
     modes, which use the one packed lock word; bridge to SM2.A
     `MemoryModel`.  Given matching events on the
     `rwLockStateOf base` location with matching value +
     positional ordering, the events `synchronizesWith` per the
     abstract memory model.  Companion `_happensBefore_read`
     lifts to happens-before.
   * `rwLock_wf_invariant` — wf preserved by every kernel-facing
     transition (`tryAcquireRead`, `releaseRead`,
     `tryAcquireWrite`, `releaseWrite`, `cancel`).  Aggregates
     five per-op preservation theorems; the withdrawal's
     (`rwLock_cancel_preserves_wf`) is unconditional, since a
     cancel only shrinks `waiters` and INV-R5 can only be
     helped.  The release-side
     preservation uses a partial-wf intermediate
     (`wfPartial` = 4 invariants without INV-R5) because
     `releaseRead` / `releaseWrite` transiently violate INV-R5
     (readers dropped to zero with non-empty waiters; writerHeld
     cleared with non-empty waiters); the immediately-following
     promote step restores INV-R5.  Helpers
     `rwLock_promoteWaitersIfReadersEmpty_preserves_wf_partial`
     and `rwLock_promoteWaitersOnWriterRelease_preserves_wf_partial`
     take `wfPartial` to full `wf`.
   * `rwLock_reader_batching` + strengthened bounds
     `rwLock_reader_batching_admits_at_least_one`
     (`post.readers.length ≥ s.readers.length + 1`) and
     `rwLock_reader_batching_exact_count`
     (`post.readers.length = takeWhile-length + s.readers.length`)
     — audit-fixed.  The base structural theorem unfolds the
     definition; the strengthened bounds formalise the
     docstring's "many readers admitted at once" claim.
   * `rwLock_writer_safety_under_reader_acquire` — single-step
     safety form (audit-renamed from `no_writer_starvation` for
     honesty; the backwards-compat alias is retained).  Proves
     that a writer in the waiters queue is not displaced by a
     fresh reader's `tryAcquireRead`.  The full liveness claim
     ("writer eventually progresses under bounded reader / writer
     release time") is deferred to post-1.0 temporal reasoning;
     the bounded-wait theorem gives a structural bound on the
     queue size that combined with bounded-critical-section
     assumptions in the runtime is the v1.0.0 substitute.

   Plus determinism witnesses for all three transition functions
   (`rwLock_applyOp_deterministic`,
   `rwLock_promoteWaitersOnWriterRelease_deterministic`,
   `rwLock_promoteWaitersIfReadersEmpty_deterministic`),
   and bit-packed encoding
   (`encodeRwLock`, `decodeRwLock`, `writerBit = 2^63`,
   `readerMask = writerBit - 1`) with 5 round-trip / writer-bit /
   overflow-bound lemmas
   (`rwLock_encode_decode_roundtrip`,
   `rwLock_decode_encode_roundtrip`,
   `rwLock_encode_writer_bit_set`,
   `rwLock_encode_writer_bit_clear`,
   `rwLock_reader_count_no_overflow_under_numCores`).

   **Refinement bridge** (`SeLe4n.Kernel.Concurrency.Locks.RwLockRefinement`):
   `rwLockSim` relation between abstract `RwLockState` and the
   bit-packed `AtomicU64` `RwLockEncoded`; 5 witness theorems
   (`rwLockSim_unheld`, `rwLockSim_writer_only`,
   `rwLockSim_readers_only`, `rwLockSim_writer_bit_iff`,
   `rwLockSim_reader_count_iff`).  Documents the **FIFO
   divergence**: the CAS-retry `rw_lock.rs` satisfies the mutex +
   exclusion invariants but not the spec's FIFO admission — it has
   no waiters queue, so `rwLockSim` relates the writer bit and the
   reader count only, and says so.  **WS-RR RR6 (v0.34.50) closed
   the bridge in both directions.**

   *The bridge no longer assumes its own conclusion.*
   `rust_rwLock_refines_lean` used to take `ListBlockBisim` as a
   hypothesis, which is that theorem's own conclusion one block at
   a time.  `honestBlock` is the load-then-CAS trace-shape
   predicate that **derives** it — each CAS's `expected` is the
   value the block's own preceding load observed, and its `new` is
   what `rw_lock.rs` computes from that value — and
   `listHonestBlocks_listBlockBisim` composes the now-total
   `honestBlock_blockBisim` family over a chain.  The crux was the
   promoting release (`releaseWrite` batch-promotes the abstract
   queue head while `fetch_and(READER_MASK)` leaves the concrete
   word at `0`), closed by extending the block contract so a
   release block carries the promoted waiters' re-acquisition
   (`casPromoteOps`).  `rust_rwLock_refines_lean_honest` and
   `rust_rwLock_refines_lean_via_rustImplementsRwLock_honest`
   therefore carry **no** `ListBlockBisim` premise.

   *The deployed lock has its own bridge, and it is a FIFO one.*
   `STATIC_RW_LOCK_POOL` is `[QueuedRwLock; 4]` as of v0.34.50, so
   the lock the kernel runs is the ticket-FIFO implementation.
   `SeLe4n.Kernel.Concurrency.Locks.QueuedRwLockRefinement` relates
   it to the spec with `queuedSim`, which adds what the FIFO spec
   is *about*: the abstract `waiters : List (CoreId × AccessMode)`
   against the half-open ticket interval
   `[now_serving, next_ticket)`, in order, under a ghost ledger
   pinned to the machine words by `QueuedTicketWf`.  The capstones
   are `queuedRwLock_refines_rwLockSpec` and
   `queuedRwLock_admits_in_spec_order`; they were proved **before**
   the pool was repointed, so no released version carried an
   unrefined core lock.

   *The relation represents the holders, and the no-ops are derived.*
   `QueuedRwLock` keeps one held word per core (PR #890 review
   round 2), set at admission and cleared at release, and every
   entry point reads the caller's word before it touches anything
   else: a holder re-acquiring, a non-holder releasing and a holder
   withdrawing all return (the last since review round 3 — a writer
   still holds its ticket, so a withdrawal that reached the publish
   passed the turn under the set bit), and a guard that acquired
   nothing releases nothing.  `queuedSim`'s fifth conjunct
   `queuedHeldSim` relates the
   words to `readers` / `writerHeld`, so the holder no-op shapes of
   `queuedBlock` are the one held-word load and follow from the
   relation rather than being asserted of a stutter no code path
   performed — which is the identity the two-phase-locking unwind
   (`unwindAll`, WS-LC LC4 below) relies on at every footprint
   member the core did not hold.

   *The class behind rounds 2 and 3, closed at the cause.*  Both
   rounds, and the closure audit's stall, were the lock not knowing
   the executing core's own situation, so `QueuedRwLock` now carries
   a third word per core, `request` — the core's one live ticket,
   set at the issue and cleared at a reader's entry, the writer's
   release, a withdrawal's publish and a refused single attempt's
   pass — and every entry point decides the core's case (idle,
   queued, withdrawn, holding) on `held`, `request` and `cancelled`
   before it writes anything shared.  One outstanding ticket per
   core is a fact the lock establishes rather than a contract:
   `enqueue` by a queued core returns the ticket it holds, the fused
   acquisitions and the guards return on `involved`, and a
   terminator is verified against the lock's record (`own_request`),
   refusing a core with no request.  `queuedSim`'s sixth conjunct
   `queuedRequestsSim` relates the word to the live ledger — and its
   seventh, `queuedRequestModesSim` (PR #890 review round 5), pins
   a live request's mode word to the mode the spec queued it in —
   and every per-core branch hypothesis of `queuedBlock` is stated on
   the words the implementation reads (`c ∈ conc.heldRead`,
   `(c, t) ∈ conc.requests`), with the spec's branch derived from
   the relations in `queuedBlock_preserves_queuedSim` — so the
   derivation the round-2 text above describes is what the proof
   does, where before the step cases consumed the abstract
   hypothesis and consulted the relation nowhere.  The queued
   core's re-acquisition is the `acquireRead_queued` /
   `acquireWrite_queued` block; `cancel` has three shapes decided
   by the words.  `per_core_state_matrix` pins every per-core entry
   point in every state, and `build.rs` holds that matrix's list to
   the lock's `pub fn`s taking `core_id` and pins, for all twelve,
   that the words are loaded before the first shared write within
   the entry point's own brace-matched body.  The CAS-retry `rw_lock.rs` keeps
   no such word: its `honestBlock` has no `_noop` constructor, and
   its trace-level theorems cover exactly the traces that respect
   its caller contract (acquire only while uninvolved, release only
   what you hold).

   **Rust impl** (`rust/sele4n-hal/src/rw_lock.rs`): bit-packed
   `RwLock` `#[repr(C, align(64))]` with one `AtomicU64` `state`
   field.  Public API: `acquire_read` / `release_read` /
   `acquire_write` / `release_write`; RAII guards
   `RwLockReadGuard<'a>` / `RwLockWriteGuard<'a>`;
   `with_read` / `with_write` combinators.  Audit-pass
   release-build hardening: `release_read` uses
   `fetch_sub(1, Release)` (audit fix H-3: prior CAS-retry with
   `count - 1` arithmetic could wrap to u64::MAX in release
   builds, silently corrupting state); `release_write` uses
   `fetch_and(READER_MASK, Release)` (audit fix H-4: prior
   `store(0)` would wipe reader bits on misuse); SEV broadcast
   gated on `prev count = 1` for reader-release (M-3: avoids
   spurious wakeups under heavy reader contention); single-load
   debug asserts (M-7: avoids torn observations).  28 unit
   tests including panic-safety (`with_read/with_write_releases_on_panic`),
   debug-assert misuse detection, cache-line alignment,
   const-fn pinning, and 4 cross-thread stress tests (4-reader
   stress, mixed reader/writer with counter, deterministic
   reader-multiplicity via two-phase Barrier, deterministic
   writer-readers exclusion verifying `RwLockState.wf_writerReadersExclusion`
   at runtime).  Zero clippy warnings.

   **Axiom budget for SM2.C**: 0 Lean axioms, 0 sorries.
   `RwLock.lean` ~2300 LoC; `RwLockRefinement.lean` ~230 LoC.

2.7. **WS-SM Phase SM2.D (post-v0.31.9) completes SM2.D** — the
   FFI bridge and integration layer.  Closes the fourth sub-phase
   of SM2 with all 8 sub-tasks landed.  See
   `docs/dev_history/planning/SMP_VERIFIED_LOCK_PRIMITIVES_PLAN.md` §5.4 for
   the full plan.

   **Lean FFI layer** (`SeLe4n/Platform/FFI.lean` + new
   `SeLe4n/Kernel/Concurrency/LockBridge.lean`):
   - 16 `@[extern]` declarations expose the lock operations
     (`ffiTicketLockStaticHandle`, `ffiTicketLockAcquire`,
     `ffiTicketLockRelease`, `ffiTicketLockPeekHolder`,
     `ffiTicketLockAcquireCount`, `ffiTicketLockReleaseCount`;
     `ffiRwLockStaticHandle`, `ffiRwLockAcquireRead`,
     `ffiRwLockReleaseRead`, `ffiRwLockAcquireWrite`,
     `ffiRwLockReleaseWrite`, `ffiRwLockSnapshot`, plus four
     per-counter trace accessors).
   - Typed handles (`TicketLockHandle`, `RwLockHandle`) carrying
     structural bound proofs (`raw.toNat < staticTicketLockPoolSize`)
     so well-formed callers cannot trip the FFI's fail-closed
     panic.
   - Smart constructors (`mkTicketLockHandle` /
     `mkRwLockHandle`) take a typed `Fin staticTicketLockPoolSize`
     argument; round-trip witness theorems prove `raw.toNat`
     equals the input `Fin.val`.
   - Typed FFI wrappers (`acquireTicketLock`, `releaseTicketLock`,
     `peekTicketLockHolder`, `acquireReadLock`, etc.) wrap the
     raw FFI declarations.
   - RAII combinators (`withTicketLock`, `withReadLock`,
     `withWriteLock`) bracket a `BaseIO α` action with
     acquire/release; three `*_unfold` marker theorems pin the
     definitional unfolding for Tier-3 surface anchoring.
   - 14 `*_eq_ffi` marker theorems prove each typed wrapper is a
     direct FFI pass-through (`rfl`).

   **Rust FFI bridge** (`rust/sele4n-hal/src/lock_bridge.rs`
   ~1170 LoC + 16 exports in `ffi.rs`):
   - Two static lock pools (`STATIC_TICKET_LOCK_POOL: [TicketLock;
     4]`, `STATIC_RW_LOCK_POOL: [QueuedRwLock; 4]`) sized to match
     `PlatformBinding.coreCount = 4` so cross-core tests can
     exercise one lock per core.  The reader-writer pool is the
     **ticket-FIFO** `QueuedRwLock` as of v0.34.50 (WS-RR RR6.10),
     so the deployed lock is the one the Lean FIFO spec describes;
     `build.rs` pins the element type, so a revert to the
     CAS-retry `RwLock` fails the build.  The four `rw_lock_*`
     helpers pass the executing PE's id
     (`per_cpu::current_core_id_from_tpidr()`), which the ticket
     protocol needs and the CAS-retry lock did not.
   - Always-on Relaxed atomic trace counters (6 arrays × 4
     entries) recording acquire/release call counts per slot;
     wait-free, off the correctness path.
   - Fail-closed handle decoders (`decode_ticket_lock_handle` /
     `decode_rw_lock_handle`) — `Option`-returning `const fn`s
     that perform the bound check in `u64` space BEFORE the `as
     usize` cast (audit-pass-1 defense-in-depth narrowing).
   - 16 `#[no_mangle] pub extern "C"` FFI exports forwarding to
     the helpers; panic on malformed handle under
     `panic = "abort"` (fails-closed via clean kernel abort).
   - Public `TicketLock::peek_next_ticket` and `peek_serving`
     methods (audit-pass-1 fix) replace the pre-audit
     raw-pointer cast against `repr(C)` layout.

   **TicketLock refinement bridge** (NEW MODULE
   `SeLe4n/Kernel/Concurrency/Locks/TicketLockRefinement.lean`):
   defines `TicketLockConcrete` struct (two `UInt64` counters)
   mirroring the Rust impl, `ticketLockSim` simulation relation
   (φ : abstract `TicketLockState` ↔ concrete
   `TicketLockConcrete` via `.toNat` on both counters), and four
   per-operation preservation witnesses
   (`ticketLockSim_unheld` initial-state correspondence;
   `ticketLockSim_preserved_by_tryAcquire` /
   `_release` / `_observeServing`).  The F-01 aggregator theorem
   `rust_ticketLock_refines_lean` packages all four witnesses.
   Mirrors the `Locks/RwLockRefinement.lean` structure.

   **WS-RR RR6.12–RR6.14 (v0.34.50)** raised F-01 to the RwLock
   standard.  What landed originally related two counters by
   hand-written record updates on both sides, and its fourth
   conjunct was `∀ abs conc, ticketLockSim abs conc →
   ticketLockSim abs conc` — true independent of φ.  The module
   now carries an operational concrete step
   (`ConcreteTicketLockOp`, `TicketLockConcrete.applyOp`), a
   state-indexed block relation `ticketBlock` with a stutter
   prefix for the unbounded `now_serving` spin, and trace
   composition `ticketTrace_preserves_ticketLockSim` stated so it
   does **not** take its own per-block conclusion as a hypothesis.
   The step conjuncts read `TicketLockState.applyOp` rather than
   hand-written updates, the tautology is replaced by
   `TicketLockState.observeServing_noop` (a pure load leaves both
   states unchanged, over the concrete step), and
   `ticketLockSim_not_universal` exhibits a pair the relation does
   **not** relate — so φ is falsifiable rather than vacuous.

   **PR #890 review round 4**: the bridge covers exactly the calls
   the implementation defines.  `ticketBlock`'s `tryAcquire_noop`
   and `release_noop` mapped the spec's no-ops — a re-acquisition
   by a queued or holding core, a release by a non-holder — to
   observation-only blocks, but `ticket_lock.rs` has no per-core
   word and performs an atomic access on both (a re-acquiring
   holder parks forever; a non-holder's release admits the next
   waiter under the holder).  Both constructors are gone;
   `TicketLockState.callerContract` states the operations the
   bridge covers, `ticketBlock_respects_contract` proves every
   shape is inside it, and `ListTicketBlocks_contractTrace` every
   admitted trace.  The deployed `QueuedRwLock` alone implements
   the spec's no-ops as branches, because the two-phase-locking
   unwind relies on them there.

   **WS-LC LC2 — the ticket lock's withdrawal** (MODULE
   `SeLe4n/Kernel/Concurrency/Locks/QueuedRwLockRefinement.lean`,
   v0.34.52): `QueuedRwLockConcrete` gains a fifth machine word,
   `cancelled` — the implementation's per-core withdrawal slot
   array, abstracted to the published-and-unclaimed ticket set —
   and three ops (`cancelledLoad`, `cancelPublish`, the
   compare-exchange `cancelClaim`).  `now_serving` owes one
   advance per ticket ever issued, so a withdrawal *tombstones*
   its ticket rather than removing it: `ledgerTickets` still
   pins the ticket column to `[now_serving, next_ticket)`, and
   `liveLedger` — the ledger minus the withdrawn — is what
   `queuedSim`'s queue conjunct relates to the spec's waiters.
   `queuedSim` gains a fourth conjunct, `queuedHeadLive` (the
   served ticket is never a tombstone), which holds at block
   boundaries and is restored inside a block by the skip loop
   `skipDeadOps`; a turn may be passed only for a ticket nobody
   has withdrawn, so a skip claims the slot first and the
   compare-exchange arbitrates.  Promotion is read off the
   ledger (`promoteFrom` / `readerAdmitFrom`) rather than
   computed from the served ticket, because the old form gave
   promoted readers consecutive tickets and a mid-queue
   withdrawal falsifies that.  `queuedRwLock_admits_in_spec_order`
   is restated over live entries: the `i`-th waiter is the `i`-th
   live entry, which is what FIFO is about.

   **WS-LC LC3 — the deployed withdrawal** (MODULE
   `rust/sele4n-hal/src/queued_rw_lock.rs`, v0.34.53): the
   ticket-FIFO lock the kernel actually instantiates carries the
   withdrawal the refinement above describes.  `acquire_read` and
   `acquire_write` remain the *fused* spellings — one call takes a
   ticket and spins to completion, so there is no instant at which
   a caller holds an abandonable ticket.  A caller that may have to
   unwind calls `enqueue` with the request's mode, spins on
   `is_served`, and terminates the ticket with exactly one of
   `complete_read`, `complete_write` or `cancel`; because
   `next_ticket` is an unconditional `fetch_add` and `now_serving`
   owes one advance per ticket ever issued, a ticket that is never
   terminated stalls the lock.  A request ends in one of three ways
   (PR #890 review round 5): a completion followed by a release, a
   withdrawal that reports `Withdrawn`, or a withdrawal that reports
   `Holding` — the spec had already admitted the request (a served
   reader, a served writer with no reader, a reader with no live
   write request ahead of it), so the withdrawal *realises* the
   admission, decided on the lock's own words, and the core owes a
   release.  Before that round a withdrawal in the served-but-
   uncompleted interval retired the served ticket, and the spec's
   own `cancel` was the neutral filter while the lock's passed the
   turn on; the spec now promotes the reader run a withdrawn head
   uncovers (`RwLockState.cancelPromotes`), which is what makes the
   verdict decidable.  `cancel`
   publishes `ticket + 1` into the withdrawing core's own slot and
   only then asks whether it is being served; `pass_turn` skips
   withdrawn tickets, one iteration per withdrawal published while
   it runs.  Both directions
   carry a `SeqCst` fence: the shape is a store to one location
   followed by a load of another (Dekker's), which sequentially
   consistent *accesses* alone do not order — loom exhibited the
   interleaving in which neither side retired the ticket, and the
   fences are what removed it.  A compare-exchange on the slot is
   the arbiter, so exactly one of the withdrawing core and the
   previous holder's skip loop advances past a given ticket.
   Evidence: the withdrawal's loom models under `--cfg loom` (a
   mid-queue withdrawal skipped by the core ahead, a withdrawal
   racing a turn-pass from both sides, a served reader's withdrawal
   entering on a calm lock, writer exclusivity across a withdrawal,
   the two below, and the five round-5 models that race a served or
   promoted request's withdrawal against the release that admitted
   it, tallying that both outcomes occur), whose decisiveness is
   established by *relation-breaking* mutations rather than by
   deletion; miri
   under strict provenance; and a fifth Tier-5 alphabet letter
   driving both the Lean and the Rust oracle, with the
   ticket-interval check re-derived from the tombstoned invariant
   rather than patched.  The split acquisition crosses the FFI as
   six new symbols (`ffi_rw_lock_enqueue`, `_is_served`,
   `_complete_read`, `_complete_write`, `_cancel`,
   `_cancel_count`), taking the SM2.D bridge surface from 16 to 22.

   **The closure audit's finding** (v0.34.56): the slot is one word
   per core, and the first cut let a core take a second ticket while
   its first withdrawal was still unclaimed — so a second `cancel`
   overwrote the publication, the release ahead stopped
   `now_serving` on a ticket nobody held, and the lock stalled on
   the contract-respecting sequence enqueue, withdraw, enqueue,
   withdraw.  The four loom models above withdrew once per core and
   could not see it.  `enqueue` now parks until the core's slot is
   empty (`await_withdrawal_retired`), a wait that ends before any
   later ticket could be served; the non-blocking attempts are
   refused in that state; `cancel` refuses a ticket the lock has
   already passed, since a stale publication would park the next
   `enqueue` for good; and the skip loop's per-core iteration cap,
   which fired on a correct execution, is replaced by the invariant
   `now_serving ≤ next_ticket`.  On the Lean side the issue is
   enabled only for a core holding no ticket, `QueuedTicketWf`
   carries `ledgerCoresNodup`, `publish_slot_empty` is the theorem
   that the store never overwrites, and the `acquire*_enqueue`
   blocks require `¬ withdrawalPending`, so the model no longer
   admits the trace the lock refuses.  Two loom models
   (`double_withdrawal_by_one_core_does_not_strand_the_lock`,
   `pending_withdrawal_refuses_the_non_blocking_attempt`) and a
   fourth mutation pin it; the Tier-5 oracle gained the two checks
   that see a stalled lock — the served ticket is never a recorded
   withdrawal, and each core's slot holds exactly the spec's pending
   withdrawal — and excludes, counted and under a ceiling, a trace
   that asks a core to acquire while its own withdrawal is
   unclaimed, which no single-threaded replay can execute.  Since PR
   #890 review round 5 the oracle also holds each withdrawal's
   verdict to the spec's, mirrors the promoting withdrawal, holds the
   mode words, and both oracles print one identity line per state —
   `W=<core|->;R=<sorted reader cores>;Q=<core:r|w,...>` — read back
   out of the ticket lock's per-core words on the Rust side, where a
   flag, a count and a length had let a wrong-waiter promotion pass.

   **WS-LC LC4 — the two-phase-locking consumers** (MODULES
   `SeLe4n/Kernel/Concurrency/Locks/WithLockSet.lean`,
   `SeLe4n/Kernel/InformationFlow/FineLockFlow.lean`, v0.34.54):
   the withdrawal reaches the discipline that needs it.
   `withLockSet`'s shrinking phase and the revalidated entry's
   refusal path are one definition, `unwindAll`, which
   **withdraws before it releases**.  The order is load-bearing:
   two identities meet at each member — a release by a non-holder
   is the identity, and a withdrawal by a holder is the identity,
   since INV-R4 keeps holders out of the wait queue; on the deployed
   lock a withdrawal by a core the spec has admitted realises the
   admission and the release that follows releases it (PR #890
   review round 5) — so both
   orders are correct on a well-formed state, but the release
   arms promote *from* the wait queue, so under release-first a
   core still queued when its own release runs can be promoted
   into a holder slot the withdrawal has already passed.  The
   first identity is the deployed lock's and not only the spec's
   since PR #890 review round 2: `QueuedRwLock`'s held word makes a
   non-holder's `release_*` return before it touches the state
   word, and since the class closure behind rounds 2 and 3 its
   request word makes a queued core's second acquisition, and a
   withdrawal by a core with no request, return the same way (see
   the refinement bridge above).
   `unwindAll_leaves_no_queued_request` is the payoff: the
   unwinding core has no queued request at any member of the
   footprint, with no distinctness and no resolvability condition
   on it, because the withdrawal fold establishes the property
   everywhere and no release arm enqueues.  It deliberately does
   not claim the core holds nothing there — a core holding a
   write lock, unwound at a member declared read, keeps the
   writer bit, and ruling that out needs the growing phase's mode
   agreement threaded through.  The insensitivity predicate was
   named for the phase rather than one of its halves
   (`UnwindInsensitive`, two clauses, retired at WS-LS LS2.1 with
   the lock words' invisibility machinery), so no capstone could
   demand one operation's invisibility and silently ignore the
   other's; and the bracket stays projection-invisible, so the golden
   trace is byte-identical and the SM8 information-flow results
   carry across unchanged.  The strict-2PL and serializability
   results are untouched: both are statements about acquire and
   commit *times* and about conflict graphs over the declared
   pairs, and neither unfolds the shrinking fold.

   **WS-LC LC5 — the timed execution** (MODULES
   `SeLe4n/Kernel/Concurrency/Locks/RwLock.lean`,
   `Locks/ReleaseBudgetTiming.lean`,
   `SeLe4n/Kernel/InformationFlow/FineLockFlow.lean`, v0.34.55):
   `RwLockExecution` carries `stepCost : Nat → Nat`, the cycles
   between one step and the next, **with no default** — so each of
   the nine construction sites declares a cost model where a
   reviewer can see it, rather than inheriting one silently.  The
   field is plain data and the timing obligation is a Prop about
   it (`BoundedCriticalSection`), so no execution is refused for
   its cost model, every theorem quantifying over executions is
   unchanged, and the decidable fairness fixtures still reduce
   because nothing in `stateAt`, `FairTrace` or the admission
   machinery reads it.

   The point is that a delay figure now names its denominator.  A
   bound in **lock operations** is unconditional given fairness; a
   bound in **cycles** needs a per-critical-section ceiling, which
   is a fact about a deployment's code and is therefore a stated
   hypothesis (`rwLock_writer_admitted_within_cycle_budget` and
   its mode-generic twin; `lockContention_elapsed_bounded` for the
   CC-5 chain); a bound in **hardware ticks** needs a counter
   frequency, which is a fact about a board and therefore lives in
   a staged module beside the timer model, reusing that model's
   own counter-to-tick conversion rather than restating the
   division.  Each cycle-denominated result states its own
   collapse back to the step bound at unit cost, because a
   denomination that had quietly weakened a claim would look
   exactly like one that had not.  `MAX_RELEASE_DELAY`'s 1024 is
   accordingly 1024 *operations*: on the Raspberry Pi 5's 54 MHz
   counter with 1 ms ticks the same budget spans from under one
   tick to 1024 ticks depending on the ceiling assumed, which is
   why the step figure alone was never a time.

   **SM2.D.7 lockPrimitives aggregator** (MODULE
   `SeLe4n/Kernel/Concurrency/LockPrimitives.lean`):
   typed `LockPrimitiveTheorem` list aggregating **25** SM2
   theorems (1 memory-model + 6 TicketLock + 14 RwLock + 4
   refinement) with size + per-category count + NoDup witnesses.
   The four refinement entries are one per lock kind — TicketLock,
   the CAS-retry RwLock, the deployed `QueuedRwLock` — plus the
   deployed lock's FIFO-admission payoff.  WS-RR RR6.24 also
   repointed the R-10 aggregator entry at the theorem that proves
   writer *liveness* (`rwLock_writer_liveness`: admission under
   `FairTrace`, which WS-LC LC1 gave its explicit no-withdrawal
   premise); the single-step *safety* theorem it used to stand in
   for keeps its own entry under its accurate name, which is why
   the RwLock category went from 10 to 11.  RR6.23's release-count
   bound (`rwLock_writer_admitted_within_release_budget`) is the
   "leaves the queue" form and is not the entry.  WS-LC LC1 took
   the category to 14 with the withdrawal's three payoff entries
   (`rwLock_cancel_preserves_wf`,
   `rwLock_cancel_admits_only_the_head_reader_run` — the entry was
   `rwLock_cancel_admits_no_one` until PR #890 review round 5 made
   the withdrawal promote the reader run a withdrawn head uncovers —
   `rwLock_cancel_does_not_increase_wait_depth`), and WS-LC LC5 to
   16 with the two cycle-denominated admission bounds
   (`rwLock_writer_admitted_within_cycle_budget`,
   `rwLock_writer_cycle_budget_at_unit_cost`).  WS-SX SX50 took the
   inventory to 25: the writer-named bounded-wait and release-acquire
   entries were the reader theorems under a second name (RwLock 14),
   and the memory-model category is the one partial-order entry,
   which states irreflexivity, transitivity and antisymmetry
   together.
   Cross-language symmetry: the
   Rust-side `LOCK_THEOREM_COUNT = 25` constant in
   `lock_bridge.rs` is enforced equal via
   `scripts/check_lock_ffi_symmetry.sh` (wired into Tier 0
   hygiene).

   **SM2.D.5 cross-language symmetry**:
   `scripts/check_lock_ffi_symmetry.sh` verifies:
   1. Every expected FFI symbol is declared on the Lean side
      (`@[extern "ffi_*"]`).
   2. Every expected FFI symbol is exported on the Rust side
      (`#[no_mangle] pub extern "C"`).
   3. Every expected FFI symbol has a corresponding helper in
      `lock_bridge.rs`.
   4. The Lean `lockPrimitives_count` value matches the Rust
      `LOCK_THEOREM_COUNT` constant.
   5/6. Bidirectional orphan detection (no Rust export without
      a matching Lean declaration; no Lean declaration without
      a matching Rust export).
   Plus two `build.rs` scanners
   (`scan_lock_bridge_rs_intact`,
   `scan_ffi_rs_exposes_lock_ffi_exports`) catch the
   single-file case at elaboration time.

   **Test coverage**: 36 SM2.D Rust tests (24 handle/layout
   decoder + 9 FFI export pass-through + 3 cross-thread
   serialization tests on slot 3); 80+ Lean surface anchors
   in `tests/SmpSurfaceAnchors.lean`; 25+ decidable examples
   plus ~35 runtime structural assertions across
   `tests/LockBridgeSuite.lean` and `tests/SmpSurfaceAnchors.lean`.
   Zero clippy warnings.  Stress-tested 10/10 runs of
   `cargo test sm2d8` without flakiness; 10/10 runs of
   `cargo test sm2d` (full SM2.D set) without flakiness.

   **Audit-pass-1 refinements** (HIGH/MEDIUM/LOW):
   - **HIGH (encapsulation)**: replaced raw-pointer `repr(C)`
     cast with public `TicketLock::peek_*` accessors.
   - **MEDIUM (32-bit truncation defense)**: bound checks in
     `u64` space before `as usize` cast.
   - **MEDIUM (test concurrency)**: unified
     `LOCK_TRACE_TEST_MUTEX` across `lock_bridge::runtime_tests`
     and `crate::ffi::tests` (was: distinct mutex instances
     racing on shared pool slots).
   - **HIGH (refinement-theorem aliasing)**: implemented
     the missing F-01 `rust_ticketLock_refines_lean` theorem
     in NEW MODULE `Locks/TicketLockRefinement.lean` (per
     the implement-the-improvement rule); removed the
     LockPrimitives alias.
   - **LOW (cross-language symmetry)**: bidirectional orphan
     checks added to `check_lock_ffi_symmetry.sh`.

   **Audit-pass-2 refinements**: added 6 missing
   `*Count_eq_ffi` marker theorems for SM2.D.4 trace-counter
   accessors (symmetry with SM2.D.1/2 pass-through markers).

   **Axiom budget for SM2.D**: 0 Lean axioms, 0 sorries.
   `LockBridge.lean` ~552 LoC; `LockPrimitives.lean` ~252 LoC;
   `TicketLockRefinement.lean` ~257 LoC.

   **Items deferred past v1.0.0 with correctness impact**: NONE.

2.8. **WS-SM Phase SM3.A (post-v0.31.9) per-object lock fields** —
   *Superseded at WS-LS LS3.1 (`v0.36.70`): the fields, `objStoreLock`,
   `objectLockOf`, the frozen mirrors, `PerObjectLockInventory.lean` and
   `tests/PerObjectLockSuite.lean` described below are deleted; lock state
   is the ghost `LockState` (`Concurrency/Locks/LockState.lean`) beside the
   kernel state in `LockedSystemState`.  The passage is kept as the record
   of SM3.A until WS-LS LS3.2 re-reads this section against the tree.*
   wires SM2.C's abstract `RwLockState` into every kernel-object
   struct that seLe4n models, plus a table-level lock on the
   SystemState's object store, plus the per-variant `objectLockOf`
   projection function and the SM3.A.11 default-state theorems.
   Closes §5.1 of
   `docs/dev_history/planning/SMP_PER_OBJECT_LOCKS_PLAN.md` (11 sub-tasks; 9
   LANDED + 2 documented as N/A for seLe4n's object model).

   **Per-object lock fields**:
   - **SM3.A.1 — TCB.lock**: `lock : RwLockState := RwLockState.unheld`
     in `SeLe4n/Model/Object/Types.lean`.  Manual `BEq TCB` extended
     to compare 23 fields total; `TCB.ext` extensionality lemma
     extended with `hLock` hypothesis.
   - **SM3.A.2 — Endpoint.lock**: per-Endpoint lock with default
     unheld.  Retains derived `DecidableEq`.
   - **SM3.A.3 — CNode.lock**: per-CNode lock with default unheld.
     Manual `BEq CNode` extended; `CNode.beq_sound` rewritten with
     `obtain` for robustness against future BEq additions.
   - **SM3.A.4 — Notification.lock**: per-Notification lock with
     default unheld.  Retains derived `DecidableEq`.
   - **SM3.A.6 — SchedContext.lock**: per-SchedContext lock with
     default unheld in `SeLe4n/Kernel/SchedContext/Types.lean`.
   - **SM3.A.7 — VSpaceRoot.lock**: per-VSpaceRoot lock with
     default unheld in `SeLe4n/Model/Object/Structures.lean`.
     Manual `BEq VSpaceRoot` extended; `VSpaceRoot.beq_sound` and
     `VSpaceRoot.beq_refl` updated for the new conjunct.
   - **SM3.A.9 — UntypedObject.lock**: per-UntypedObject lock with
     default unheld.  Positional `UntypedObject.mk` calls converted
     to named-field syntax for robustness.

   **Skipped sub-tasks (N/A for seLe4n's object model)**:
   - **SM3.A.5 (Reply)**: seLe4n encodes reply discipline through
     TCB state (`blockedOnReply`, `pipBoost`) rather than a
     first-class Reply kernel object.
   - **SM3.A.8 (Page)**: seLe4n stores page mappings inline in
     `VSpaceRoot.mappings`; per-PTE locking is rejected by §4.3
     of the SM3 plan (single per-VSpaceRoot lock suffices for
     serializability).

   **SM3.A.10 — ObjStore table-level lock + objectLockOf projection**:
   - `SystemState.objStoreLock : RwLockState := unheld` field on
     `SystemState` in `SeLe4n/Model/State.lean`.  Per §4.4 of the
     plan, the underlying RobinHood hash table is held under a
     single table-level lock at the top of the SM0.I hierarchy
     (`LockKind.objStore`, level 0).
   - `KernelObject.objectLockOf : KernelObject → RwLockState`
     projection in `SeLe4n/Model/Object/Structures.lean` with 7
     `@[simp]` per-variant unfold lemmas
     (`objectLockOf_tcb`/`endpoint`/`notification`/`cnode`/
     `vspaceRoot`/`untyped`/`schedContext`).  SM3.B `LockId.lookup`
     and SM3.C `lockSetHeld` will consume this projection.
   - Frozen-state mirror: `FrozenSystemState.objStoreLock`,
     `FrozenCNode.lock`, `FrozenVSpaceRoot.lock` fields added;
     `freeze`, `freezeCNode`, `freezeVSpaceRoot` forward the lock
     state unchanged so the per-object lock state is preserved
     across the freeze boundary.

   **SM3.A.11 — Default-state theorems**:
   - `default_objStoreLock_unheld : default.objStoreLock = unheld`
     — proven by `rfl`.
   - `default_objects_locks_unheld` — the canonical SM3.A.11
     closure theorem: for every `id ∈ default.objects`,
     `objectLockOf o = unheld`.  Vacuously discharged via
     `RHTable.getElem?_empty` (default's `objects` is the empty
     hash table).  Base case for the SM3.C `lockSetHeld`
     per-state induction.
   - `default_objects_toList_empty` — computable `decide`-discharged
     witness that the default state's `toList` snapshot is empty.
   - `default_objects_locks_unheld_via_toList` — the `toList`
     membership form, discharged via `List.not_mem_nil`.

   **Production/staged partition updates**:
   `Kernel.Concurrency.Locks.RwLock` and
   `Kernel.Concurrency.MemoryModel` moved from the staged
   allowlist into the production import closure (now reachable via
   `Model.Object.Types`'s new import of
   `Concurrency.Locks.RwLock`).  The `STATUS: staged` markers in
   those files are removed in the same cut per the
   implement-the-improvement rule.  `RwLockRefinement` remains
   staged-only (not yet wired to a runtime consumer).

   **Test coverage**: NEW FILE
   `tests/PerObjectLockSuite.lean` (~646 LoC post-audit-pass-4)
   with 36 surface anchors, 36 decidable examples, and 41
   runtime `assertBool` assertions covering every public SM3.A
   symbol: per-object `lock` fields, `KernelObject.objectLockOf`
   + 7 per-variant `@[simp]` unfolds, `FrozenKernelObject.objectLockOf`
   + 7 per-variant `@[simp]` unfolds (audit-pass-2 M-1, full
   variant runtime coverage at audit-pass-4), four
   `freeze_preserves_*` witness theorems (exercised on every
   variant at audit-pass-4), four SM3.A.11 default-state theorems
   (with 3 non-vacuous post-insert witnesses added at
   audit-pass-4 to give the universal quantifier a non-empty
   exerciser), and `RwLockState.unheld` auxiliary properties.
   Runnable as `lake exe per_object_lock_suite`.  Wired into Tier 2
   (negative) and Tier 3 (invariant-surface) pipelines.

   **Axiom budget for SM3.A**: 0 Lean axioms, 0 sorries.

   **Items deferred past v1.0.0 with correctness impact**: NONE.

2.9. **WS-SM Phase SM3.B (post-SM3.A) LockSet, LockId projection,
   per-transition lockSet declarations, canonical sort theorems** —
   builds the abstract lock-set type and the per-syscall lock-set
   declarations on top of SM3.A's per-object lock fields and SM0.I's
   `LockKind`/`LockId` total order.  Closes §5.2 of
   `docs/dev_history/planning/SMP_PER_OBJECT_LOCKS_PLAN.md` (9 sub-tasks; all
   LANDED).

   **SM3.B.1 — `KernelObject.lockKind` + `LockId.fromObject`**:
   - `KernelObject.lockKind : KernelObject → LockKind` projects the
     SM0.I `LockKind` from a `KernelObject` variant
     (`SeLe4n/Kernel/Concurrency/Locks/LockIdProjection.lean`).  Total
     per-variant case dispatch; 7 `@[simp]` per-variant unfold lemmas
     plus a totality witness (`lockKind_exists`) and an agreement
     theorem with `objectType` (`lockKind_eq_of_objectType`).
   - `LockId.fromObject (oid : ObjId) (o : KernelObject) : LockId`
     pairs an external `ObjId` (the RHTable key) with the object's
     kind.  The plan's pseudocode signature `(o : KernelObject) →
     LockId` is adapted to seLe4n's data model: only `TCB` and
     `SchedContext` carry inner-struct IDs; the other variants are
     looked up by external ObjId in `SystemState.objects`.  Seven
     per-variant `@[simp]` convenience lemmas.

   **SM3.B.2 — `LockId.lookup`**:
   - `LockId.lookup (s : SystemState) (l : LockId) :
     Option (RwLockState × KernelObject)` resolves a LockId against
     a SystemState.  Returns `some (lockState, object)` iff the
     object exists at `l.objId` AND its variant matches `l.kind`;
     `none` otherwise.  The kind-mismatch arm prevents capability-
     confusion errors (e.g. resolving a `.tcb`-tagged LockId at an
     ObjId storing a non-TCB).
   - **AK7-cascade cleanliness**: the dispatcher routes through the
     typed `getX?` accessors (`getTcb?`, `getEndpoint?`, etc.) in
     `Model/State.lean` rather than performing a raw pattern-match
     on the object store directly — this consumes 7 AK7-typed
     accessors and adds zero raw `match ... objects[...]?` sites.
   - Six structural witness theorems: `lookup_some_of_kindMatch`,
     `lookup_fromObject_of_present`, `lookup_objStore`,
     `lookup_reply`, `lookup_page` (the three `@[simp]` fail-closed
     witnesses for the N/A `LockKind` variants), `lookup_kindMatch`,
     and `lookup_lockState_eq`.

   **SM3.B.5..B.8 — `LockSet` + `lockAcquireSequence` + theorems**:
   - `LockSet` structure
     (`SeLe4n/Kernel/Concurrency/Locks/LockSet.lean`) carries
     `pairs : List (LockId × AccessMode)` plus a Nodup-of-keys
     proof `hUniqueKeys`, enforcing plan §3.5's key-uniqueness
     invariant by construction.  Smart constructors `empty`,
     `singleton`, `insert?` (strict; rejects duplicate keys),
     `insertOrMerge` (merges via `AccessMode.lub`), `union`.
   - `AccessMode.lub` (write dominates read; idempotent,
     commutative, associative) and `AccessMode.conflicts`
     (symmetric; read/read is the only non-conflicting pair).
   - `lockAcquireSequence (S : LockSet) :
     List (LockId × AccessMode)` sorts `S.pairs` by `LockId`
     ascending via `List.mergeSort` with the `LockId ≤` comparator.
     Plus the three substantive theorems:
     * `lockAcquireSequence_ordered` (SM3.B.6) — the sort is
       `Pairwise (≤ on fst)` — discharged via
       `List.pairwise_mergeSort` + `LockId.le_trans` +
       `LockId.le_total`.
     * `lockAcquireSequence_complete` (SM3.B.7) — every input pair
       appears in the sorted output (and vice versa).
     * `lockAcquireSequence_canonical` (SM3.B.8, plan §3.5.1) —
       the sorted sequence is the *unique* `≤`-sorted permutation
       of `S.pairs` (uniqueness from key uniqueness +
       antisymmetry).
   - Helper theorem `LockSet.fst_inj_at_pairs` (key uniqueness
     forces pair uniqueness on shared `fst`) and the generic
     `list_fst_inj_of_nodup_keys`.

   **SM3.B.3 — Per-transition `lockSet_<τ>` declarations**:
   25 functions in
   `SeLe4n/Kernel/Concurrency/Locks/LockSetTransitions.lean`, one
   per `SyscallId` variant (`lockSet_endpointSend`,
   `lockSet_endpointReceive`, `lockSet_endpointCall`,
   `lockSet_endpointReply`, `lockSet_replyRecv`,
   `lockSet_notificationSignal`, `lockSet_notificationWait`,
   `lockSet_cspaceMint`/`Copy`/`Move`/`Delete`,
   `lockSet_untypedRetype` (since `v0.36.125`, the in-place
   retype's `lockSet_lifecycleRetype` is retired), `lockSet_vspaceMap`/`Unmap`,
   `lockSet_serviceRegister`/`Revoke`/`Query`,
   `lockSet_schedContextConfigure`/`Bind`/`Unbind`,
   `lockSet_tcbSuspend`/`Resume`/`SetPriority`/`SetMCPriority`/
   `SetIPCBuffer`).  Each takes post-cap-resolution `ObjId`s plus
   the caller's `ThreadId` and (where applicable) `Option ObjId`
   arguments for path-dependent locks (e.g.,
   `endpointSend`'s receiver TCB, `tcbSuspend`'s blocked
   endpoint/notification).

   **SM3.B.4 — `permittedKinds` + per-transition consistency**:
   - `permittedKinds (sid : SyscallId) : List LockKind` —
     declarative upper-bound on which `LockKind`s a transition may
     declare.  Per-syscall pattern match with `Decidable` instance.
   - 25 per-transition `lockSet_consistent_<τ>` theorems witness
     that every declared `(l, _) ∈ lockSet_<τ> args` has
     `l.kind ∈ permittedKinds <τ>`.  Discharged through three
     generic builder lemmas (`lockSet_consistent_of_extended_base`,
     `lockSet_consistent_extendOpt`,
     `lockSet_consistent_base_plus_opt`,
     `lockSet_consistent_base_plus_two_opts`) plus per-transition
     `simp only [<lockBuilder>_kind] + decide` discharge of the
     finite kinds-list membership.

   **SM3.B inventory (90 entries at audit-pass-5; `lockSetTheorems_count`
   pins the live figure, 99)**:
   `Concurrency/Locks/LockSetInventory.lean` mirrors SM3.A's
   `PerObjectLockInventory.lean` pattern with a typed
   `LockSetTheorem` struct, a `lkst!` macro that compile-time
   elaborates identifiers, and a 90-entry list partitioned across
   six categories:
   - `.projection` (22 entries): `KernelObject.lockKind` + 7
     per-variant simp lemmas + `lockKind_eq_of_objectType` + 4
     `lockKind_*` co-domain theorems (audit-pass-2) +
     `LockId.fromObject` + `LockId.lookup` + 4 lookup structural
     theorems + 3 N/A-kind fail-closed witnesses (audit-pass-1).
   - `.lockSet` (25 entries): one per `lockSet_<τ>`.
   - `.consistency` (25 entries): one per `lockSet_consistent_<τ>`.
   - `.acquireSort` (6 entries): `lockAcquireSequence` + three
     theorems + length + perm.
   - `.algebra` (9 entries): `AccessMode.lub` properties +
     `LockSet.insertOrMerge_mem` + `lockSetOfList_mem_inv` +
     `LockSet.fst_inj_at_pairs` + `LockSet.union_mem_inv`
     (audit-pass-1) + `LockSet.containsKey_iff` (audit-pass-2).
   - `.chainStart` (6 entries; 3 at audit-pass-5, a fourth at
     SM6.E, two more at WS-OD OD3.14):
     `pipChainStart_endpointCall`/`endpointReply`/`replyRecv`,
     `pipChainStart_tcbSuspend`, and OD3.14's
     `pipChainStart_replyRecvReceiveLeg` /
     `pipChainStart_endpointReceive` — structural signal to SM3.C
     that a transition invokes a dynamic PIP chain walk whose
     length is state-discovered.  The count is per **walk**, not
     per syscall: `.replyRecv` performs two, and its reply leg's
     marker names the *recorded server* it walks from rather than
     the receiver.

   Plus per-category count witnesses, partition-sum theorem,
   Nodup-on-identifiers and Nodup-on-descriptions witnesses
   (kernel-checked `decide` over packed keys, `SeLe4n/PackedString.lean`;
   the list size once forced `native_decide` here), and a
   coverage theorem `lockSet_consistent_aggregate_covers_every_syscall`
   pinning `consistency category count` to the syscalls that declare a
   **static** footprint (`declaresStaticLockFootprint`, `v0.35.190`).
   Stated over that classification rather than against `SyscallId.count`
   because `.cspaceRevoke` declares none: `cspaceRevokeCdtFinalising` walks the CDT
   across arbitrary CNodes, a set the state discovers and nothing bounds,
   while a `LockSet` is capped at `maxLockSetSize` — so a static footprint
   naming only the source CNode would be **false** of the transition, and
   demanding an entry for it would force a footprint to exist in order to
   satisfy a number.  `permittedKinds .cspaceRevoke` says which kinds a
   future declaration may contain, in the shape the PIP chain walk's
   `pipChainStart_<τ>` markers take for the same reason.

   **Production/staged partition**: all five SM3.B modules
   (`LockSet`, `LockIdProjection`, `LockSetTransitions`,
   `LockSetInventory`, and the `LockSet` re-export hub) staged via
   `Platform/Staged.lean`.  SM3.C's `withLockSet` 2PL combinator
   will promote them to production-reachable.

   **Test coverage** (audit-pass-1+2): NEW FILE
   `tests/LockSetSuite.lean` (~1000 LoC) with 110+ surface
   anchors for every public SM3.B symbol, decidable examples on
   small concrete LockSets exercising sort ordering and
   per-transition shape, and 83 runtime `assertBool` assertions
   across 15 sections (§1 empty/singleton, §2 acquire sort, §3
   AccessMode algebra, §4 permitted kinds, §5 lockKind helpers,
   §6 LockId projection, §7 per-transition shapes, §8 inventory
   aggregator, §9 lub-merging on duplicate keys, §10
   LockSet.union semantics, §11 runtime exercise of
   `lockSet_consistent_*` on concrete args, §12 canonical-sort
   determinism across insertion orders, §13 `LockId.lookup` on
   non-default fixture state including kind-mismatch fail-closed
   branches, §14 lockKind co-domain audit-pass-2 — verifies
   lockKind never returns `.objStore`/`.reply`/`.page`, §15
   `LockSet.fst_inj_at_pairs` structural witness).  Runnable as
   `lake exe lock_set_suite`.  Wired into Tier 2 (negative) and
   Tier 3 (invariant-surface) pipelines.

   **Axiom budget for SM3.B**: 0 Lean axioms, 0 sorries.

   **Items deferred past v1.0.0 with correctness impact**: NONE.

   **Audit-pass-1 refinements** (comprehensive deep audit;
   land in the same v0.31.9 release cut):

   * **Code-quality cleanup**: removed no-op `simp only at h` in
     `DecidableEq LockSet`, replaced `simp_all` workaround in
     `containsKey_iff`, dropped unused `_hSortedRef` parameter
     from `lockAcquireSequence_canonical_aux`.
   * **Proof-style refactor**: replaced 76 repeated `simp only
     [tcbLock_kind, ..., untypedLock_kind]; decide` across the
     25 `lockSet_consistent_*` theorems with clean `simp; decide`
     (the `*Lock_kind` lemmas are `@[simp]` globally); removed
     the `set_option linter.unusedSimpArgs false` workaround.
   * **Module-layering fix**: moved `LockSet.insertOrMerge_mem`
     from `LockSetTransitions.lean` to `LockSet.lean` (the
     defining module).
   * **Spec-gap closure**: added `LockSet.union_mem_inv` — the
     structural characterisation theorem for `LockSet.union`'s
     semantics that was missing from the initial landing.
   * **Inventory expansion**: 72 → 81 entries (+8 projection: 4
     lookup structural theorems + 3 N/A-kind fail-closed witnesses
     + `lockKind_eq_of_objectType`; +1 algebra: `union_mem_inv`).
   * **Test-coverage gap closures**: 5 new runtime check sections
     (§9..§13), +27 runtime assertions over the initial landing.

   **Audit-pass-2 refinements** (second deeper deep audit;
   land in the same v0.31.9 release cut):

   * **Code-quality cleanup**: removed duplicate theorem
     `fromObject_lockKind_eq` (literally identical to
     `fromObject_kind`); removed unused `[DecidableEq α]`
     constraint from `list_fst_inj_of_nodup_keys` (proof never
     invokes decidability of equality).
   * **Substantive co-domain theorems**: `KernelObject.lockKind_exists`
     is genuinely trivial; audit-pass-2 adds 4 useful co-domain
     theorems: `lockKind_in_modeledKinds`, `lockKind_ne_objStore`,
     `lockKind_ne_reply`, `lockKind_ne_page` (the last retired at
     WS-BP BP7.1, `v0.36.4`, when `.page` became the frame object's
     modelled kind — `lockKind_frame` replaced it).  These tell SM3.C
     consumers that a `KernelObject`-derived `LockId` will never
     refer to a SystemState-level or N/A kind.
   * **Donation-path scope** (initial audit-pass-2 form was
     documentation-only; **REPLACED by audit-pass-3 below** per
     CLAUDE.md's `Implement-the-improvement` rule).
   * **Inventory expansion** (audit-pass-2): 81 → 87 entries (+4
     projection: 4 `lockKind_*` co-domain theorems; +1
     acquireSort: `lockAcquireSequence_perm`; +1 algebra:
     `LockSet.containsKey_iff`).
   * **Test-coverage gap closures**: 2 new runtime check sections
     (§14 lockKind co-domain, §15 fst_inj structural witness),
     +11 runtime assertions (72 → 83).

   **Audit-pass-4 refinements** (deepest deep audit; closes one
   remaining defense-in-depth gap in audit-pass-3's donation fix
   and acknowledges PIP-chain dynamic locking; land in the same
   v0.31.9 release cut):

   * **`originalOwner` separated for defense-in-depth**:
     audit-pass-3's `lockSet_endpointReply` and
     `lockSet_replyRecv` assumed the well-formed invariant
     `originalOwner == replyTargetTid` and only declared a
     single Option for the donation SC.  Audit-pass-4 declares
     the originalOwner TCB lock as a SEPARATE
     `donatedOriginalOwnerTid : Option ThreadId` arg (per plan
     §4.1's "union over all paths" requirement).  Under the
     invariant, lub-merge collapses the duplicate entry — same
     behavior as before.  Under hypothetical invariant
     violation, both objects are correctly locked.  This makes
     the reply paths symmetric with `lockSet_tcbSuspend`.

   * **PIP-chain dynamic-locking acknowledged**: traced the live `.call`
     and `.reply` arms through
     `propagatePipChainCrossCore` /
     `revertPriorityInheritance`.  (Traced through the single-core
     `endpointCallWithDonation` when this note was written; that definition
     was deleted at `v0.35.192`, superseded by
     `endpointCallCrossCoreDispatch`.)  These walk arbitrarily-long
     blocking-graph chains, touching TCB `pipBoost` fields.
     Chain length is state-discovered, not statically
     pre-resolvable.  Plan §4.1's "variable number of locks"
     provision applies — SM3.C will handle PIP locks via
     dynamic ladder extension preserving the SM0.I lock-id
     total order's deadlock-freedom.  This is the
     genuinely-dynamic case explicitly permitted by the plan.

   * **Test-coverage expansion**: 95 → 96 runtime assertions
     (+1 for the invariant-drift defense-in-depth assertion).

   **Audit-pass-5 refinements** (structural PIP-chain
   obligation encoded at the type level; implements the chain-
   start signal audit-pass-4 only acknowledged as a doc note,
   per CLAUDE.md's `Implement-the-improvement` rule; land in
   the same v0.31.9 release cut):

   * **3 new `pipChainStart_<τ>` declarations** for the 3
     PIP-invoking transitions:
     - `pipChainStart_endpointCall` — mirrors `receiverTid`
       (no waiting receiver ⇒ no chain).
     - `pipChainStart_endpointReply` — always emits revertPIP
       at `callerTid`.
     - `pipChainStart_replyRecv` — always emits revertPIP at
       `callerTid`.
     Each returns `Option ThreadId` exposing the chain start
     point as structural metadata about the transition (a
     "follow this dynamic obligation" signal), not a lockSet
     element.  Defense-in-depth: the chain-start TCB is
     contained in the static lockSet (verified by 2 runtime
     assertions).
   * **Structural separation from `lockSet_<τ>`**: Plan §4.1's
     `lockSet : args → Finset` signature is preserved unchanged.
     The chain-start hint is separate, surfacing the dynamic
     obligation explicitly at the type level — SM3.C cannot
     forget to handle the chain.
   * **New SM3.C.11 sub-task** in
     `docs/dev_history/planning/SMP_PER_OBJECT_LOCKS_PLAN.md` §5.3
     covering the dynamic chain-walk locking design:
     `withDynamicChainExtension` combinator (optimistic walk +
     verify, `ObjId.val` ascending discipline, bounded
     retries; deleted at WS-LS LS2.4, the chain being declared
     statically since RR7.40), the held-chain properties,
     `dynamic_chain_deadlock_free` theorem, the termination
     result — **three theorems**, not the one `walkAndAcquire_terminates`
     this paragraph used to name, which was never authored under that
     spelling: `walkAndAcquireAux_terminated_length_le` (the fuel
     bound), `walkAndAcquire_terminated_length_bounded` (the top-level
     boundedness witness) and `walkAndAcquire_total` (totality) —
     per-transition wrappers, and 6 sub-sub-tasks (SM3.C.11.a..f).  SM3.C
     lifts from 4 PRs / 10 sub-tasks to 5 PRs / 11 sub-tasks.
   * **Inventory expansion**: 87 → 90 entries (+3 in the NEW
     `chainStart` category).  `lockSetTheorems_chainStart_count
     = 3` new witness; partition-sum updated to 6-way.  *(The 90
     is that cut's figure and is kept as the record of it; the
     inventory is now `lockSetTheorems.length = 99`,
     which `lockSetTheorems_count` pins by `decide`.  Quote the
     theorem, not this line.)*
   * **Test-coverage expansion**: 96 → 106 runtime assertions
     (+10 = +9 §16 `runPipChainStartChecks` + 1 inventory
     chainStart check).  3 new surface anchors + 6 new
     decidable examples + 4 new tier-3 surface anchors.

   **Audit-pass-6 refinements** (external Codex code-review
   closure on PR #793; 4 P1 high-severity + 1 P2 medium-severity
   lock-set under-approximations resolved by re-tracing the
   actual kernel operations and extending the static lock-set
   declarations; land in the same v0.31.9 release cut):

   * **P1 — `lockSet_tcbSetPriority`**: gains
     `boundSchedContextId : Option SchedContextId` arg.
     `setPriorityOp` → `updatePrioritySource` writes the bound
     SC's `priority` field when the target's binding is
     `.bound`/`.donated`.
   * **P1 — `lockSet_tcbSetMCPriority`**: gains
     `boundSchedContextId : Option SchedContextId` arg.
     `setMCPriorityOp` calls `updatePrioritySource` in the
     priority-capping branch.
   * **P1 — `lockSet_tcbSetIPCBuffer`**: gains an optional
     object argument.  Since WS-SX SX6.6 it is the buffer's frame
     (`bufferFrameObjId`, a `page` read lock), beside the
     state-level write the buffer slot's delete and copy take.
   * **P2 — `lockSet_serviceRegister`**: gains a mandatory
     `endpointObjId : ObjId` arg.  `registerService` reads
     `st.objects[epId]?` to verify endpoint kind.
   * **`permittedKinds` extensions**: `.tcbSetPriority` /
     `.tcbSetMCPriority` add `.schedContext`;
     `.tcbSetIPCBuffer` adds `.page` and `.objStore` (SX6.6); `.serviceRegister`
     adds `.endpoint`.  `.serviceRevoke` / `.serviceQuery`
     split out unchanged.
   * **Consistency proofs**: `_tcbSetPriority` /
     `_tcbSetMCPriority` / `_tcbSetIPCBuffer` use
     `lockSet_consistent_base_plus_opt` (Option discharge
     pattern from audit-pass-3); `_serviceRegister` gains a
     3rd literal-list rcases branch.
   * **Test-coverage expansion**: 106 → 133 runtime assertions
     (+27).  NEW §17 `runAuditPass6FootprintChecks` (+10).
     Plus +6 §4, +7 §7, +4 §11.

   **Audit-pass-3 refinements** (donation-path FIX implementing
   the improvement audit-pass-2 only documented; land in the
   same v0.31.9 release cut):

   * **Donation-path lockSet extensions**: per plan §4.1's
     "union over all paths" requirement, 4 syscalls now have
     pre-resolved `Option` args covering the donation
     footprint:
     - `lockSet_endpointCall` gains `donatedScId : Option
       SchedContextId` for `applyCallDonation`'s SC update.
     - `lockSet_endpointReply` gains `donatedScId : Option
       SchedContextId` for `applyReplyDonation`'s SC return
       (original-owner TCB == `replyTargetTid` already in
       lockSet, so only the SC is new).
     - `lockSet_replyRecv` gains `donatedScId : Option
       SchedContextId` (same as reply).
     - `lockSet_tcbSuspend` gains TWO new Options: `bindingScId
       : Option SchedContextId` AND `donatedOriginalOwnerTid :
       Option ThreadId` for `cancelDonation`'s `.bound`/`.donated`
       arms.
   * **Source-level tracing**: each extension verified against
     the actual kernel code (`donateSchedContext`,
     `returnDonatedSchedContext`, `cancelDonation` dispatch
     arms) to ensure the lockSets declare exactly the set of
     objects the underlying transition writes.
   * **`permittedKinds` extensions**: `.call`, `.reply`,
     `.replyRecv`, `.tcbSuspend` all gain `.schedContext`.
   * **New consistency-proof builders**:
     `lockSet_consistent_base_plus_three_opts` (for `replyRecv`)
     and `lockSet_consistent_base_plus_four_opts` (for
     `tcbSuspend`).
   * **Test-coverage expansion**: 83 → 95 runtime assertions
     (+12 for new donation-shape, donation-consistency-runtime,
     extended permittedKinds, and donation-aware acquireSort
     checks).

2.10. **WS-SM Phase SM3.C (post-SM3.B) two-phase-locking discipline,
   `lockSetHeld` predicate, dynamic PIP chain-walk locking** — closes
   §5.3 of the per-object-locks plan (11 sub-tasks; 10 LANDED, SM3.C.9
   deferred to SM5+).  Wires SM3.B's per-transition `lockSet`
   declarations into the verified 2PL combinator that SM3.D
   (deadlock-freedom) and SM3.E (serializability) build on.

   **SM3.C.1 — `withLockSet` 2PL combinator**:
   `withLockSet (S : LockSet) (core : CoreId) (action : SystemState →
   SystemState × α) (s : SystemState) : SystemState × α` acquires
   every lock in `S.lockAcquireSequence` (LockId ascending), runs
   `action`, then releases in reverse order.  Pure-function form (not
   `BaseIO`) because the abstract model tracks lock state as a pure
   `RwLockState` field-update; the BaseIO/FFI overload is deferred to
   SM5+.  `acquireAll` / `releaseAll` are the fold helpers; the
   `withLockSet_empty` / `_unfold` / `_fst` / `_snd` lemmas expose the
   three-phase decomposition.

   **SM3.C.2 — `acquireLockOnObject` / `releaseLockOnObject`**:
   per-object lock primitives dispatching on `l.kind`.  The
   `.objStore` arm advances `SystemState.objStoreLock`; the modeled
   kinds route through `updateObjectAt` + `KernelObject.updateLock`
   (which advances the inner per-object `RwLockState` via
   `RwLockState.applyOp`); the `.reply`/`.page` arms are no-ops
   (SM3.A.5/A.8 N/A).  `updateLock` carries 7 `@[simp]` per-variant
   unfolds plus `updateLock_preserves_lockKind` /
   `updateLock_preserves_objectType` / `objectLockOf_updateLock`.

   **SM3.C.3 — RAII discipline**: the abstract `withLockSet` is a
   total pure function with no panic paths, so the release fold
   *always* runs after the action (it is the next step in the total
   fold, not conditional on a success flag).  The Rust-side
   `panic = "abort"` discipline (SM2.D) covers the hardware panic
   case.

   **SM3.C.4 — `lockSetHeld` predicate** (SMP-migration precondition
   for Corollary 2.1.11): `lockSetHeld (c : CoreId) (S : LockSet)
   (s : SystemState) : Prop` witnesses that core `c` holds every lock
   in `S` on `s`.  Dispatches per-lock via `lockHeld` (routing
   modeled kinds through `LockId.lookup`, the `.objStore` arm through
   `s.objStoreLock`, failing closed on `.reply`/`.page`).  Decidable;
   `lockSetHeld_default_iff_empty` witnesses that a freshly-booted
   system holds no locks.

   **SM3.C.5 / SM3.C.6 — ordering theorems**:
   `lockSet_acquired_in_order` (the acquire order is `LockId`
   ascending, lifting SM3.B.6's `lockAcquireSequence_ordered`) and
   `lockSet_released_in_reverse` (the release order is descending).

   **SM3.C.7 — `lockSet_atomic_under_2pl`** (Theorem 2.1.10
   operational form; since WS-LS LS2.1 stated over the pair
   `LockedSystemState` and the ghost bracket `withLockSet`,
   `Locks/BracketSpec.lean`): the bracket's result is the action's
   output on the kernel half beside the bracket's lock trace on the
   ghost table — no external observer can interleave with the action
   phase, and `lockSet_observer_atomic` says so for *every* observer of
   the kernel state with no hypothesis, because the growing and
   shrinking phases change the table alone, by type.  (Before LS2.1
   the phases wrote lock words into kernel objects and the observer
   had to be lock-insensitive.)

   **SM3.C.8 — `withLockSet_invariant_preserved`** (Corollary 2.1.11;
   over the pair since LS2.1): a kernel invariant the bare action
   preserves is preserved by the bracketed action.  Before LS2.1 the
   corollary took three lock-insensitivity hypotheses and an
   acquire-fold form (`lockSet_invariant_preserved`) carried the growing
   phase, discharged for the kind-discipline class by the foundation
   lemmas `acquireLockOnObject_preserves_objStoreLock_of_modeled`,
   `releaseLockOnObject_preserves_objStoreLock_of_modeled` and
   `updateObjectAt_preserves_objectType_at`; over the pair the
   hypotheses are dropped (a strengthening) and the acquire-fold form has
   no state to be about, so it is deleted.  The lever is what it always
   was: every single-core kernel-transition theorem lifts to the
   bracketed form with its own proof (SM3.E.6).

   **SM3.C.9 — `@[export]` body migration**: DEFERRED at SM3.C.  At
   that point the kernel was modelled single-core, so wrapping each
   `@[export]` body in `withLockSet` would have been a no-op on the
   abstract model.  *(This paragraph used to say the migration "lands
   with SM5's per-core scheduler integration".  It did not: SM5 made
   the wrappers semantically meaningful without wrapping anything.
   The **syscall seam** brackets since WS-RR RR7.12 (`v0.34.65`), the
   raw `suspend_thread_cross_core` since SM3.C.9's own exception, and
   the three per-core scheduler entries do too since WS-RR RR7.39, which
   gave the `SchedLockId` domain a runtime.  The *syscall* seam's own
   scheduler writes — `UncoveredLockDomain.syscallSeamSchedulerDomain`,
   since `lockSetForSyscall` returns a `LockSet` whose `LockId` cannot
   name a run-queue lock — closed at WS-RR RR8.12 Cut C6h (`v0.35.181`),
   which brackets that seam over one unified footprint spanning both
   domains.  `ExportCommitDisciplineCensus` measures which is which:
   seven seams commit, five bracket.)*

   *Progress.*  The piece that connects the SM3 footprints to a
   running syscall is `lockSetForSyscall : SyscallId →
   SyscallLockOperands → SystemState → Option LockSet`, and it
   **declares eight of the thirty-five arms** as of WS-RR RR7.11
   (v0.34.64): `.tcbSuspend` plus the seven IPC hot-path arms
   `.send`, `.receive`, `.call`, `.reply`, `.replyRecv`,
   `.notificationSignal` and `.notificationWait`, each resolved
   through the SM6 state-resolved footprint its cross-core transition
   is already stated against, and each with its coverage — the
   membership statements a 2PL consumer needs, plus the *changed ⇒
   declared* capstones for the two capability-transferring arms.
   `.replyRecv` declares for a **delegated** reply too — one answered
   by a thread other than the one the Reply records as its server —
   since WS-OD OD3.5 (`v0.34.128`), which declares that recorded
   server's own TCB lock unconditionally.  PR #892 review round 6 had
   made the arm answer `none` there for want of room at nine of nine;
   OD3.5 found the arm short a member on *every* case, not only the
   delegated one, so the refusal is retired rather than merely
   relaxed.  The
   remaining twenty-seven answer `none`
   (`declaredFootprintSyscall`, `lockSetForSyscall_undeclared_none`),
   which is the fail-closed direction: a declared footprint that does
   not cover a write is not a smaller optimisation but a false
   footprint, and a caller reading `none` keeps whatever coarser
   serialisation it already has.

   *And the live syscall seam declares them* (WS-RR RR7.12,
   `v0.34.65`; WS-LS LS2.4, `v0.36.68`).  `syscallDispatchCrossCoreEntry`
   runs its atomic step as the seam's `BracketSpec`
   (`syscallDispatchBracket`): the footprint is resolved from the
   operands read off the capability the entry's own decode addresses
   (`abiEntryPlan_dispatches` ties the two), under a single-level
   CSpace guard, since a deeper walk selects the target through CNodes
   no declared footprint holds a lock on; the record's `covers` field is
   the proof that the footprint covers every write the step makes
   (`syscallDispatchCrossCoreStep_coversWrites`), and the executed path
   is the step by `rfl` (`syscallDispatchCrossCoreBracketedStep_run`).
   The RR7.12 word-level bracket — resolve, acquire, re-resolve at the
   state the growing phase ended in, refuse on change, unwind — is
   deleted at LS2.4 with the lock words it wrote; the growing and
   shrinking phases exist on the ghost lock table alone, where the
   guard holds under the entry lock by construction.  The
   **per-core scheduler path** brackets too since WS-RR RR7.39
   (`v0.34.89`), which gave `SchedLockId` the state words it never had
   and made the revalidating bracket shared between the two domains.
   The *syscall* seam's scheduler writes
   (`UncoveredLockDomain.syscallSeamSchedulerDomain`, owner RR8) closed
   at WS-RR RR8.12 Cut C6h (`v0.35.181`): the seam brackets over one
   unified footprint whose `SchedLockId` members name what a `LockSet`
   could not.  Live WCRT remains the global entry lock's until Track D
   retires it.

   *And how much of the kernel that is, is measured* (WS-RR RR7.13,
   `v0.34.66`).  `SeLe4n/Testing/ExportCommitDisciplineCensus.lean`
   derives the state-committing `@[export]` set from the elaborated
   environment — transitive `Expr.getUsedConstants` reachability from
   each export to a `kernelStateRef` write — and reconciles it against
   a registry in both directions, so an unclassified committing seam
   and a stale entry are each a build failure.  **Seven seams commit;
   five bracket** (WS-RR RR7.39; two before it).  A record of `bracketed` must be substantiated by
   reachability to a bracket form; one of `unbracketed` must carry a
   reason.  Building the module is the check, and its witnesses — a
   planted bare-commit body, a commit reached only through a helper, a
   read-only body — keep it from passing vacuously.

   Its counterpart walks the same graph the other way.
   `SeLe4n/Testing/KernelTransitionReachabilityCensus.lean` (WS-RR
   RR8.12, `v0.35.91`) derives every project declaration with a body
   whose **result type** transforms `SystemState` and asks which of them
   a committing export can reach, with the unreachable half pinned by
   name and reconciled in both directions — a new one is a build
   failure, and so is an entry that has become live.  **The census
   prints its own three counts** and they are deliberately not mirrored
   here: a hand-kept figure beside a derivation drifts on contact, and
   this one did, from `530 / 289 / 241` at `v0.35.91` through four
   domain widenings that each moved it.  It read `.defnInfo` alone until
   `v0.35.114`, when the same wildcard was found at four sites across
   three censuses: an `opaque` is executable and was silently outside
   four derived domains, so which declarations carry a body has one
   owner now (`SeLe4n/Testing/DeclarationKind.lean`, exhaustive over all
   eight `ConstantInfo` constructors with no `_` case).  The widening
   admitted one real constant — `Platform.FFI.kernelStateRef`, the
   `opaque IO.Ref SystemState` this census is defined over — which is
   reachable and so needs no pin entry; the other new member is a
   planted witness.  Two later widenings are the same *domain* defect in
   the type-alias arm, and both admit **nothing** on the live tree, so
   their plants are the whole measurement: a declaration's **result**
   spelled through an `abbrev` needs one reducible `whnf`, since
   `forallTelescopeReducing` stops at the alias constant (`v0.35.128`),
   and the sort a state alias **declares** needs the same normalisation,
   since a sort that is itself an `abbrev` is a `.const` and so neither
   a sort nor a `∀` (`v0.35.135`).  Reducible is the exact boundary in
   both: default transparency opens a dependent projection and files
   four records of proofs as carriers.  Each plant is paired with a
   control abbreviating a type that holds no state, so the pair decides
   that the alias is *normalised* rather than that anything spelled this
   way is a carrier.  It exists because `v0.35.90` found two verified
   behavioural steps in a composite no production path calls while the
   live `.tcbSuspend` re-composed that composite's parts and carried
   neither.  Its commit predicate and its auxiliary filter are imported
   from the two sibling censuses rather than restated, so the three
   cannot disagree about what installs kernel state.

   **What it decides and what it does not.**  Reachability sees a *new*
   non-executed transition; it cannot see a step added inside an
   already-registered one, which is the defect that motivated it.  The
   `standsBesideLive` rows are what can: each names the non-executed
   surface, the live definition that re-composes it, and a **pin
   theorem** that RELATES them, so a step added to one side alone fails
   the build.  *Relates*, not *mentions* (`v0.35.96`):
   `pinRelatesPrograms` requires an `Eq` or `Iff` conclusion with each
   program on exactly one side and the two on opposite sides, since a
   conjunction of reflexive equations mentions both and relates nothing;
   three witness theorems carry the shapes the superseded check accepted
   and the census asserts all three are refused.  A registered surface
   with no pin makes no agreement claim, and extending the pinned set is
   what closes the class rather than the instance.

   **SM3.C.11 — dynamic PIP chain-walk locking**: the 3 PIP-invoking
   transitions (`.call`/`.reply`/`.replyRecv`) walk a blocking chain
   whose length is state-discovered, so no static lockSet can contain
   the chain TCBs.  `withDynamicChainExtension` (deleted at WS-LS
   LS2.4; the chain's footprint is declared statically at the seams
   since RR7.40) consumed the SM3.B
   `pipChainStart_<τ>` signal and walks the chain via `walkAndAcquire`
   (a fuel-bounded — `MAX_PIP_RETRIES = 64` — pure function returning a
   `WalkOutcome`).  The deadlock-freedom witness
   `walkAndAcquire_path_ascending_in_ObjId_if_terminated` proves that
   any terminating walk produces a path whose `ObjId.val`s are
   strictly ascending — the SM0.I total-order discipline that closes
   any potential wait-cycle (two cores walking different chains
   cannot deadlock because each only ever holds locks at strictly
   ascending `ObjId.val`).  A held chain has four properties
   (write-locks held + ObjId-ascending + path-starts-at-start +
   path-follows-blockingServer), proven separately by the walker and
   the chain's lock acquisition.

   *Since WS-LS LS3.1 (`v0.36.70`) `WithLockSet.lean`, `LockSetHeld.lean`,
   `WithLockSetInventory.lean` and `tests/WithLockSetSuite.lean` are deleted:
   `withLockSet` is the bracket over `LockedSystemState` in `BracketSpec.lean`
   and `held` / `heldAll` live on `LockState`.*

   **SM3.C inventory (71 entries)**: `withLockSetTheorems` in
   `WithLockSetInventory.lean` aggregates the SM3.C theorems across 5
   categories (`.combinator` = 31, `.held` = 11, `.ordering` = 3,
   `.atomicity` = 9, `.dynamicChain` = 17) with a compile-time-checked
   `wlst!` macro, per-category count witnesses, partition-sum, and
   Nodup-on-identifiers / Nodup-on-descriptions.

   **Files**: `WithLockSet.lean` (~540 LoC), `LockSetHeld.lean`
   (~330 LoC), `LockSet2PL.lean` (~290 LoC),
   `DynamicChainExtension.lean` (~560 LoC), `WithLockSetInventory.lean`
   (~290 LoC), all under
   `SeLe4n/Kernel/Concurrency/Locks/`.  Staged via the LockSet
   re-export hub; SM5+ per-core scheduler integration is the first
   production runtime exerciser.

   **Test coverage**: `tests/WithLockSetSuite.lean` (~430 LoC) — 70+
   surface anchors, 12 decidable examples, 52 runtime `assertBool`
   assertions (runnable as `lake exe with_lock_set_suite`).  Tier-2
   (negative) + Tier-3 (invariant surface) wired.

   **AK7-cascade cleanliness**: the `withLockSet` / `lockSetHeld`
   definitions route through the `RHTable.get?` method form and the
   generic `default_objects_get?_none` helper rather than the bare
   `match s.objects[…]?` bracket idiom and the `.toObjId]?` boundary
   idiom; the cumulative `RAW_MATCH_TOTAL` floor stays at the v0.31.2
   baseline (122) and `RAW_LOOKUP_TID` drops from 759 to 757.  (That
   second metric was retired at v0.35.7: it summed store reads in
   *propositions* and store reads in *transitions* into one enforced
   ceiling, and 96.9% of what it counted was specification vocabulary.
   Its successors are `STORE_READ_CODE` — the executable population,
   **zero** and enforced as zero since v0.35.8 — and `STORE_READ_SPEC`,
   a diagnostic.  Since v0.35.12 that zero counts **both** spellings of
   the read, `s.objects[k]?` and `s.objects.get? k`, which the
   `GetElem?` instance makes one operation; it counted the bracket
   alone before, and forty executable reads were in the method form.
   The frozen execution surface is in scope on the same footing and is
   also at zero, through the accessor family in
   `SeLe4n/Model/FrozenState.lean`.  Since v0.35.76 the same classifier
   also counts raw object-table *writes*: `STORE_WRITE_CODE` is the
   executable population, **zero** and enforced as zero from its first
   measurement, with the bodies that write raw by design (`storeObject`,
   `rewriteObject`, `Builder.createObject`, `updateObjectAt`,
   `frozenWithObjectStored` and the reply-stack write census's planted
   witness) registered as `WRITE_PRIMITIVE_BODIES` and reconciled in
   both directions, and `STORE_WRITE_SPEC` the diagnostic.

   Since v0.35.97 both patterns are built from **one classification**.
   `WRITE` had named `set` in its qualified branch and not in its method
   branch, so `st.objects.set k v` — the frozen surface's ordinary
   store — walked around the enforced zero, and thirty-one executable
   raw writes sat behind it; the finding is v0.35.12's *a spelling is
   not a read*, one branch down.  `_TABLE_OPS` now classifies every
   operation of `RHTable` and `FrozenMap` as `read` / `write` / `sweep`
   / `other` and all three patterns are one alternation over it, with
   two reconciliations run in every mode: the operation set is derived
   from those two types' own sources and fails in both directions, and
   each classified kind must be recognised in the method spelling *and*
   the qualified one.  The whole-table traversals are reported as
   `STORE_SWEEP_CODE` / `STORE_SWEEP_SPEC` — a diagnostic, never
   enforced, because a fold is not a keyed access and a number beside
   the two zeros is what stops their silence reading as absence.)

   **Axiom budget for SM3.C**: 0 Lean axioms, 0 sorries.  Every
   theorem depends only on the standard Lean foundational axioms
   (`propext`, `Quot.sound`, `Classical.choice`).

   **Group-B deferred-gap closure** (post-landing audit): the gaps
   provable within SM3.C's abstract scope (i.e. not gated on the SM5+
   per-core FFI seam) are closed.  SM3.C.7 gained the observational-
   atomicity theorems (the `AcquireInsensitive` / `UnwindInsensitive`
   observer predicates, the per-fold invisibility lemmas and the
   `lockSet_observer_atomic` capstone) — a lock-insensitive observer
   sees exactly the action's effect, the 2PL machinery invisible.  WS-LS
   LS2.1 retired the predicates and the per-fold lemmas: over the pair
   the capstone is `rfl` for every observer, so there is nothing left for
   an observer to be insensitive to.
   SM3.C.8 gains the *establishment* lemmas
   (`acquireLockOnObject_establishes_lockHeld_modeled`, the multi-lock
   `acquireAll_establishes_lockHeld_of_distinct_present_unheld`, and the
   `LockSet`-level `acquireAll_establishes_lockSetHeld` with automatic
   ObjId-distinctness from `Nodup` keys + state resolution) — the
   growing phase genuinely establishes the `lockSetHeld` precondition.
   SM3.C.11.c gains conjunct-1 establishment
   (`chainLockSeq_acquire_establishes_pathHeld`) + the `blockingServer`
   transport (the full-four-conjunct capstone over the runtime
   combinator, `withDynamicChainExtension_establishes_dynamicChainHeld`,
   went with the combinator at WS-LS LS2.4).  SM3.C.11.d
   gains the two-core deadlock-freedom theorems
   (`dynamic_chain_deadlock_free` / `dynamic_chain_no_mutual_wait`).
   Tests gain RAII-release, populated-state establishment,
   observer-atomicity, and a real 3-TCB multi-step blocking chain
   (`5 → 7 → 10`).  Inventory grows 71 → 86; all new theorems
   axiom-clean.

   **Items deferred past v1.0.0 with correctness impact**: NONE
   (SM3.C.9, plus the C.1/C.2 FFI overloads and the SM3.C.11.b
   per-transition wrapper, are sequencing deferrals to the SM5 per-core
   FFI seam, not correctness gaps).

3. **Sequential memory model**: Under single-core operation, all memory
   operations are sequentially ordered. DMB/DSB/ISB barriers are emitted in the
   Rust HAL (`sele4n-hal/src/cpu.rs`) for hardware correctness but are
   semantically no-ops in the Lean model. The `BarrierKind` type and
   `barrierOrdered` theorems in `MmioAdapter.lean` (AG8-C) are trivially
   satisfied under the sequential model.

4. **Multi-core invariants (superseded limitation)**: at AG10 time the
   `crossSubsystemInvariant` (12 predicates) and `proofLayerInvariantBundle`
   were formulated for single-core state. WS-SM has since delivered the
   per-core state partitioning and cross-core invariant composition this
   item anticipated: the bundle now carries per-core conjuncts
   (`tlbInvalidationConsistent_perCore`, `icacheCoherent_perCore`), and
   per-core invariant families are proven across subsystems
   (`schedulerInvariant_perCore` suite, `ipcInvariantFull_perCore`, the SM4
   per-core `Vector` state migration).

### 6.5 Hardware Binding Architecture
The H3 hardware binding is structured as a layered architecture bridging the
abstract Lean kernel model to concrete ARM64 hardware:

```
┌──────────────────────────────────────────────────────────┐
│  Lean Kernel Model (pure functions, machine-checked)     │
│  - Transitions: SeLe4n/Kernel/API.lean (39 syscalls)     │
│  - Invariants: cross-subsystem, IPC, scheduler, etc.     │
├──────────────────────────────────────────────────────────┤
│  FFI Bridge (@[extern] declarations)                     │
│  - SeLe4n/Platform/FFI.lean (66 @[extern] functions)     │
│  - C calling convention, Lean ↔ Rust type mapping        │
├──────────────────────────────────────────────────────────┤
│  Rust HAL (sele4n-hal crate)                             │
│  - ARM64 instructions (WFE/WFI/NOP/ERET, barriers)      │
│  - System registers (MRS/MSR for SCTLR, TCR, MAIR, etc.)│
│  - PL011 UART, GIC-400, ARM Generic Timer               │
│  - MMU, exception vectors, trap entry/exit               │
├──────────────────────────────────────────────────────────┤
│  Hardware (Raspberry Pi 5 / BCM2712 / Cortex-A76)        │
└──────────────────────────────────────────────────────────┘
```

#### 6.5.1 Exception Handling

The ARM64 exception model (`SeLe4n/Kernel/Architecture/ExceptionModel.lean`,
AG3-C) defines the hardware exception dispatch path:

- **Exception types**: Synchronous (SVC, data abort, instruction abort,
  alignment fault), IRQ, FIQ (unsupported), SError (hardware fault)
- **ESR_EL1 classification**: The Exception Syndrome Register EC field
  (bits [31:26]) routes synchronous exceptions to handlers
- **SVC dispatch**: SVC instructions from EL0 enter `dispatchException` which
  classifies the exception and routes to `syscallEntryChecked` on the
  executing core, under the labeling context the caller passes (the one the
  live seams read from `Platform.FFI.getKernelLabelingContext`); since WS-RR
  RR4 (v0.34.44) every *other* lower-EL synchronous class routes to fault
  delivery instead of returning a `KernelError` — since `v0.37.22` the
  flow-checked `faultDeliverOnCoreChecked`, the arm the live fault entry runs —
  see the RR4 note below.  A current-EL abort (EC `0x25`/`0x21`, `.kernelAbort`, PR #887
  review round) is the kernel's own and is never delivered: the model answers
  `.illegalState` and the trap handler halts before classification
- **Exception levels**: EL0 (user) ↔ EL1 (kernel) transitions are modeled
  with `exceptionEntry_setsEL1` and `exceptionReturn_restoresEL0` proofs
- **Atomicity**: 8 preservation theorems prove kernel state consistency across
  exception and interrupt boundaries (context save/restore, thread selection,
  dispatch, scheduling, timer tick, and interrupt handling)

The Rust HAL implements the exception vector table (`sele4n-hal/src/vectors.S`)
with 16 entries (4 types × 4 execution states) and a trap frame
(`sele4n-hal/src/trap.rs`) that saves/restores all 31 general-purpose registers
plus SP_EL0, ELR_EL1, SPSR_EL1, ESR_EL1, and FAR_EL1 (288-byte `TrapFrame`;
16-byte aligned).

**The frame saves no FP/SIMD register, and that is sound because the kernel
touches none** (v0.36.2).  Both boot entries (`_start`, `secondary_entry`) write
`msr cpacr_el1, xzr; isb` as their first instructions at EL1 — right after
`.L_enter_el1` returns — trapping every FP/SIMD/SVE/SME access at EL0 and
EL1 before any other instruction runs on the PE at that level; the HAL is built for
`aarch64-unknown-none-softfloat`, whose code generation uses no vector register;
and `scripts/check_fp_simd_free_objects.py` disassembles the release objects in
the cross gate to prove it.  `build.rs` (`scan_fp_trap_prologue`) requires the
prologue at both entries and refuses any other `CPACR_EL1` write.  An FP access
from EL1 is therefore a kernel-origin exception and halts
(`halt_if_kernel_origin`); one from EL0 is EC `0x07`, classified
`.unknownReason` and delivered as a `userException` fault.  There is no
encoding that traps EL1 alone, so user threads cannot use FP/SIMD until they
carry an FP context — WS-BP BP7.9, with the lazy switch seL4 uses.

**AK5-F (v0.29.8)**: The TrapFrame grew from 272 → 288 bytes to include
read-only snapshots of `ESR_EL1` (offset 272) and `FAR_EL1` (offset 280).
`handle_synchronous_exception` reads these from the frame, not the live
registers — nested exceptions (SError during data-abort handling, etc.)
would otherwise mutate the live registers before the outer handler
inspected them. Compile-time `offset_of!` asserts in `trap.rs` lock the
layout; the Lean-side `trapFrameLayout` in `ExceptionModel.lean`
(`TrapFrameLayout` structure) documents the binary contract.

**AI1-A/AI1-B (v0.27.7)**: The Rust exception handler error codes match the
Lean model exactly. Alignment faults (`PC_ALIGN`, `SP_ALIGN`) and unknown
exceptions return discriminant 45 (`UserException`), matching
`ExceptionModel.lean`. The SVC handler now substantively dispatches
to `Kernel.syscallEntryChecked` via the FFI bridge — see §6.5.5 below.
Named constants in `trap.rs`
(`error_code::VM_FAULT`, `USER_EXCEPTION`, `NOT_IMPLEMENTED`) replace bare
numeric literals for cross-reference clarity.

**WS-RC R2 (v0.30.11)**: the FFI bridge that the audit tracked under
`DEF-R-HAL-L14` in `AUDIT_v0.29.0_DEFERRED.md` was substantively
wired: `@[export syscall_dispatch_inner]` read the live `SystemState`
from `kernelStateRef`, spilled the FFI register values into the
current TCB via `writeFfiRegistersToTcb`, invoked the verified
`Kernel.syscallEntryChecked`, encoded the result into a bit-63
error-flag UInt64, and wrote the post-state back to the IO.Ref.
`suspendThreadInner` is the analogous substantive bridge
into `Kernel.Lifecycle.Suspend.suspendThread` (its `@[export]` was
retired at **WS-RR RR5.17** — see §6.5.5).  The
`NotImplemented = 17` discriminant is no longer emitted by either
bridge on any non-error code path — every error corresponds to a
substantive kernel rejection.  **WS-RA (v0.33.37)** retired both the
bit-63 encoding and the vestigial `syscall_dispatch_inner` export:
the live SVC bridge is `lean_syscall_dispatch_cross_core` (§6.5.5
below), and results now cross the boundary as a full seL4 ARM64
return frame — `x0` = badge/primary result, `x1` = `MessageInfo`
whose label carries the error, `x2`–`x5` = message registers —
through a per-core return-frame mailbox.

**WS-RR RR7.17 (v0.34.68) — a blocking arm returns no frame, and the Rust
shape mirror agrees with Lean's.**  Which syscalls return a value is decided
from the caller's **post-state**, never from its number: a `.send` that finds a
waiting receiver returns, and one that parks does not.  The family in
`Platform/FFI.lean` states that both ways
(`syscallReturnOutcome_blocks_iff`), states the id-independence it rests on,
states that the staged registers are *not consulted* on the blocking arm — so a
blocked caller's own argument spill cannot reach the boundary as a return value
— and composes onto the exported seam
(`syscallDispatchFromAbi_blocked_returns_no_frame`), which is where the trap
layer reads it.  The Rust `ReturnShape` mirror is exhaustive (no wildcard, so
rustc plays the role Lean's totality plays) **and** cross-checked: both sides
render the same `id → shape` table against `tests/fixtures/syscall_return_shape.expected`,
so two independently maintained total functions cannot disagree silently.  The
`KernelError` encoding bound is `SeLe4n.Model.KernelError.kernelErrorEncodingBound`,
bounded from both sides so it is the least strict upper bound.  Discriminant `37`
(the former `allocationMisaligned`) is retired and reserved
(`retiredDiscriminants`, `ofDiscriminant?_retired`): it decodes to no error, in
Lean and in Rust (`KernelError::RETIRED`), and is never reassigned (`v0.36.125`).
Discriminant `56` (the former `declassificationDeniedAtReceiver`, the declassified
signal's second-hop refusal) is retired the same way at `v0.37.37`
(`ofDiscriminant?_retired_declassificationDeniedAtReceiver`), and discriminants
`24` and `25` (the former `childIdSelfOverwrite` and `childIdCollision`) at
`v0.37.102`, when every carve's id came to be drawn fresh
(`ofDiscriminant?_retired_childIdSelfOverwrite`,
`ofDiscriminant?_retired_childIdCollision`); the retired set is
`[11, 24, 25, 35, 37, 56, 57]`, and no other word moved.

**WS-SX SX1 (v0.37.20) — an error carries seL4's payload.**  Four
`KernelError` constructors take seL4's fields as machine words (`UInt64`, seL4's
`word_t`): `invalidArgument argNumber`, `invalidCapability capNumber`,
`rangeError rangeMin rangeMax` and `untypedRegionExhausted memoryLeft`; and
`failedLookup wasSource fault` (discriminant 60, formerly `depthMismatch`)
carries a `LookupFault` — `invalidRoot`, `missingCapability bitsLeft`,
`depthMismatch bitsLeft bitsFound`, `guardMismatch bitsLeft guardFound
bitsFound`, seL4's `lookup_fault`.  `invalidArgument` names the argument's word
index; a CNode invocation's refusals take seL4's lookup faults (an empty source
is `failedLookup true (missingCapability srcDepth)`, `cnode.c`), and an untyped's
`memoryLeft` is its free bytes.  `invalidCapability` names the capability that
failed, `0` for the invoked one and `i + 1` for argument capability `i` in the
current word layout (`KernelError.forArgumentCap`): a configure's context, a
bind's thread, a bound notification, a mapped frame, a page-table map's root, an
issue's destination CNode, an interrupt handler's notification, a fault
handler and the reply capability a receive or a reply-receive names are `1`, a
set-space's CSpace root `1` and VSpace root `2`; each number has one owner that
the specification and the compiled form both read, and every argument
capability is resolved through one boundary that applies it
(`syscallLookupArgumentCap` in the specification,
`KernelError.argumentCapRefusal` as the compiled forms' refusal continuation),
so only the invoked capability answers `0`.  A
configure's budget or period below the least or above `MAX_PERIOD` (`UINT64_MAX / 8`
ticks, since v0.37.21) is `rangeError` with
`configureMinBudget` and `configureMaxPeriod`, a deadline word above `MAX_PERIOD`
is `invalidArgument 4`, and a budget above its period
`rangeError` with the least budget and the period, all answered in the decode
before the context is looked up, as seL4-MCS's
`decodeSchedControl_ConfigureFlags` answers them.  The discriminant round trip is over codes, the
payload ignored (`ofDiscriminant?_toDiscriminant` with `erasePayload`).  The
error frame (`errorFrame`) writes the payload in seL4's message-register order,
`setMRs_syscall_error` and `setMRs_lookup_failure`: MR0–MR3 in x2–x5, MR4 to the
caller's IPC buffer at `msg[4]` when it has one, and the length in x1 as
`setMR` returns it (`errorFrame_payload_roundtrip`, `errorFrame_x1_decodes`).
The error path's frame theorem is restated: a refusal changes only the caller's
`msg[4]`, and only on a five-word payload with a buffer.  A compiled refusal
hands its payload on unboxed: the routed entry report keeps five word stacks
beside its code stack, each an unboxed `UInt64` top
(`entryReportWord0`–`entryReportWord4`) over the words beneath it
(`entryReportBelow0`–`entryReportBelow4`, `0` on every state the entry holds),
so no payload word is ever a `Nat` (a heap cell at or above 2^63), and the FFI
words entry (`abiEntryFinishW`) builds the frame from the discriminant and the
words, rebuilding the error only where the declassification ledger records it,
so a refusal reads 0 heap cells.  `syscallAbiVersion` is 5; the Rust mirror is
`sele4n_types::{LookupFault, SyscallError}` and `sele4n_abi::decode_error`.

**WS-SX SX2 (v0.37.23) — the guard in the capability, and seL4's
`resolveAddressBits`.**  A CNode capability carries its guard and guard size
(`cnodeGuard : UInt64`, `cnodeGuardSize : UInt8`, seL4's `cap_cnode_cap`
words, held unboxed); the CNode keeps only its radix, so two capabilities to
one CNode resolve through it with their own guards, and the resolver compares
the address's guard bits with the guard as a word (`CPtr.guardWord`).  One
resolver, `resolveAddressBits nodeCap cptr nBits`, follows `cspace.c`: a
non-CNode root is `invalidRoot`; at each level the guard is checked before the
depth (`guardMismatch bitsLeft guardFound guardSize`, then `depthMismatch
bitsLeft levelBits`); a level that consumes the last bits answers its slot; a
slot holding anything but a CNode capability stops the walk with the bits still
left.  `lookupSlot` resolves the full 64 bits from the thread's CSpace root
capability, and `lookupSlotForCNodeOp` refuses a walk that stops early as
`depthMismatch bitsLeft 0`.  A `LookupFault`'s `bitsLeft` and `bitsFound` are
`UInt8` (seL4's six-bit fields).  `cnodeCapGeometry` (guard size plus radix at
most 64, the guard below `2^guardSize`) is the fourth conjunct of
`capabilityInvariantBundle`.  A capability fault carries its `LookupFault`, and
its message is seL4's `seL4_CapFault_*` words, four to seven by the fault
(`IP`, `Addr`, `InRecvPhase`, `LookupFailureType`, then the fault's own words in
the receiver's IPC buffer), its length as `setMR` returns it.  Mint applies
seL4's `updateCapData` to the parent's kind, read from the store: an endpoint or
notification capability takes the data as its badge only when it carries none,
and a badged one is refused `illegalState` (seL4's `IllegalOperation`) whatever
the data, zero included (`mintDerivedCap_rebadge_refused`); a CNode capability
takes bits 63:6 as its guard and bits 5:0 as its size, refused when they do not
fit beside the radix (`mintDerivedCap_keeps_cnodeCapGeometry`).  SetSpace takes
a third word, `cspace_root_data` (`truncationMinimum .tcbSetSpace` is 3): when
nonzero, the CSpace root's copy takes its guard from it, refused `illegalState`
when it does not fit (`cspaceRootSourceAdmitted_dataFits`); zero keeps the
source capability's guard.  The compiled resolver (`resolveAddressBitsK`,
`resolveAddressBitsK_eq`) recurses only for the capability and the bits where
the walk stops (`resolveAddressBitsWalk`) and answers that one level with the
caller's continuations (`resolveAddressBitsLevel`), so a refused lookup of an
invoked or an argument capability builds no result on the heap.

**WS-RR RR7.14 (v0.34.67), restated by WS-SX SX4 (v0.37.27) — what a forcibly
unblocked thread resumes with.**  A thread taken out of a blocking IPC has no
value to receive.  A timed-out thread (`timeoutThread`) is staged
`Architecture.timeoutFrame` (`.ipcTimeout`).  A cancelled one is set to restart,
as seL4 sets it `ThreadState_Restart`: `cancelIpcBlocking`'s four blocked arms
(`restoreToReadyCancelled`, `TCB.restoredToRestart`) and `cancelAllIPC`'s
waiters (`cancelledEndpointWaiterTcb`) write `ThreadState.Restart` and move the
thread's saved program counter to its restart PC (`TCB.restartPc`, seL4's
`getRestartPC`): the `SVC` itself, four bytes before the PC its context resumes
at, as `lel_syscall` stores `FaultIP = ELR - 4`, or for a thread blocked on its
fault handler the fault's recorded `faultIp`.  The thread resumes at the `SVC`
with its own arguments and re-issues the system call.  The model has one
program counter, so the rewind is written when the thread leaves its blocked
state rather than at activation (`activateThread`'s `setNextPC(getRestartPC)`):
a rewind at activation would also rewind a Resume of a thread that was not in a
system call, where seL4's `FaultIP` equals its `NextIP`.  Its user-visible PC is
therefore seL4's `FaultIP` throughout.  The former `.ipcCancelled` error (and
`cancelledIpcFrame`) is retired; its discriminant 57 is reserved
(`KernelError.retiredDiscriminants`, which also holds 11 and 56) and decodes to no error in
Lean and in the three Rust crates.  Two paths move nothing: the `.ready` arm
(the thread was not blocked) and `restoreToReady`, the resume spelling of the
same field clear.  Resume sets `Restart` (seL4's `restart`), so a thread a
suspend took out of a system call re-issues it once resumed.  A thread already
`Inactive` stays so under the restart (`TCB.restoredToRestart`); no cancel
reaches one.

A receive whose reply object is busy cancels the thread it is busy with, as
seL4-MCS `receiveIPC` runs `cancelIPC(replyTCB)`: the caller the reply is
linked to, or another receiver that stashed it and still waits
(`busyReplyHolder?`), when the receiver flows to that thread.  The receive arm
runs the cancel in place after its checks (`cancelRecvBusyReply`,
`cancelReplyHolder`: the suspend's cancel and priority revert, then
`Inactive`), with no scheduling point, and the cancel commits: a refusal after
it reports the cancelled state (`cancelReceiveBusyReply`).  The receive's lock
footprints name the cancel's writes (`lockSet_receiveCancellingHolder`,
`schedLockSet_receiveCancellingHolderOnCore`).  The cancel keeps
`ipcInvariantFull` (`cancelReplyHolder_preserves_ipcInvariantFull`, given the
teardown's queue-connectivity premises at the holder), and under the same
premises it leaves the reply with no caller and no live stash
(`cancelReplyHolder_frees_reply`), so the receive's reply resolves on the
cancelled state and its `replyCapInvalid` refusal cannot fire
(`resolveRecvReplyId_cancelRecvBusyReply`).

A suspend of a thread already `Inactive` succeeds and writes nothing, as
seL4's `suspend` (`suspendThreadOnCore_of_inactive`): its IPC is cancelled
already, and it sits in no run or release queue and names no yield link.
The compiled `.tcbSuspend` admits such a target, and `suspendPerform` returns
the state it was handed, so that entry allocates nothing either.
The frozen suspend cancels a blocked thread through the same record step as
the live one (`TCB.restoredToRestart`), so `frozenResumeThread` resumes a
blocked thread at its `SVC`, as `restartThreadOnCore` does.  It cancels the
blocking itself in every arm too (`frozenCancelIpcBlocking`, the frozen
`cancelIpcKeepingContexts`): the endpoint queue at any position, the
notification wait queue, and the reply arm's head cut, frame cut, link consume
and reply-waiter unlink, then the server's boost revert.  Like the live cancel
it never refuses.  The `.tcbSuspend` branches of the frozen agreement registry
compare it whole against `suspendThreadOnCore`.

**WS-RR RR4 (v0.34.44) — a fault is delivered, never returned.**  Before RR4
the abort and alignment arms of the Rust trap handler wrote an *error frame*
back into the faulting thread's registers (`error_frame_regs(VM_FAULT)`,
`error_frame_regs(USER_EXCEPTION)`), and `dispatchSynchronousException`'s
non-SVC arms returned `.error .vmFault` / `.error .userException` — an EL0
thread that took a page fault was resumed at the faulting instruction with a
number in `x1` and no way to make progress, which is a livelock, not a fault
handler.  RR4 replaces that path with seL4's fault IPC:

- **The fault value** (`SeLe4n/Model/Fault.lean`, production) is seL4's
  `seL4_Fault_t` — `vmFault` / `capFault` / `unknownSyscall` /
  `userException` — carried on the TCB as `pendingFault : Option ThreadFault`
  (seL4's `tcbFault`), together with the `FaultContext` snapshot (`faultIP`,
  `sp`, `lr`, `spsr`, an 8-register GPR window) the handler needs to diagnose
  and restart.  It lives in `Model/` rather than `Architecture/` because the
  TCB carries it and `Model/Object/Types.lean` cannot import an architecture
  module — the same split seL4 makes between `shared_types.bf` and the arch
  fault encoders.
- **The wire format** (`Architecture/Fault.lean`, production) is seL4's
  `seL4_Fault_tag` numbering (`nullFault` 0, `capFault` 1, `unknownSyscall`
  2, `userException` 3, `vmFault` 6) with seL4's message lengths (4 / 4 / 13
  / 5).  `encodeFault` / `decodeFault` round-trip
  (`decodeFault_encodeFault`), and the label travels in the new
  `IpcMessage.label` field, which **only kernel-originated messages set** —
  a thread holding a send capability to a fault endpoint cannot mint a
  `seL4_Fault_tag`, and restoring seL4's sender-side label pass-through is
  registered debt rather than a silent omission.
- **Delivery** (`IPC/CrossCore/Fault.lean`, production) resolves the
  faulting thread's `faultHandler` CPtr through its own CSpace, requires the
  handler capability to carry **both** `.write` and `.grant` (seL4's send +
  grant/grantReply gate), and then performs a real `.call` through
  `endpointCallCrossCoreDispatch` — the live cross-core call chain — so a
  *passive* fault handler receives the faulting thread's SchedContext
  donation and can actually run.  A thread whose handler cannot be resolved,
  or whose call fails, is **suspended with its fault recorded**
  (`faultSuspend`), which is seL4's `handleDoubleFault` outcome: never
  resumed at the faulting instruction.
- **The reply that reaches it is the ordinary one.**  A fault handler holds
  nothing but the reply capability the fault Call gave it, so it answers with
  `seL4_Reply`; the live `.reply` dispatch arm is therefore seL4's
  `doReplyTransfer`, branching on the answered thread's `pendingFault`
  (`replyTransferOnCore`, `IPC/CrossCore/Fault.lean`, production).  On an
  unfaulted caller it is the pre-RR4 body verbatim — cross-core reply plus the
  WS-RA delivered-message staging — so every existing `.reply` theorem
  transfers under one pre-state hypothesis.  **`.replyRecv`'s reply leg gives
  the same answer** (since `v0.36.206`): fault delivery is a Call, so a
  faulted thread is the recorded caller of the handler's Reply, and the
  `.replyRecv` arm's transition `replyRecvTransferOnCore`
  (`IPC/CrossCore/EndpointReplyRecv.lean`) reads that caller's fault record
  off the pre-state, decodes the handler's label and payload with the same
  `decodeFaultReply`, runs the reply leg with the empty message, and ends
  with `faultReplyApplyOnCore` — restart or abandon, fault record cleared —
  in place of the delivered-message staging; the donation pop, the receive
  leg and the post-receive donation run unchanged between.  On an unfaulted
  caller it is `endpointReplyRecvOnCore` (`replyRecvTransferOnCore_of_no_fault`).
  The compiled arm tests for a fault before its in-place delivery paths
  (`replyRecvResolvedR`) and answers a faulted caller in place on the shapes
  whose writes stay in their slots — the reply-receive that blocks, the
  donated one and the one answering a caller recording no server
  (`replyRecvFaultArmR`) — with the answer the `.reply` arm applies
  (`performFaultAnswer`): the caller's fault kind and saved context read off
  its TCB, the reply's label and words off the register file, restart or
  abandon applied in place, nothing decoded or built
  (`faultReplyApplyOnCore_decode_eq_performFaultAnswer`); each composite is
  proven the transition's (`IPC/CrossCore/FaultAnswerInPlace.lean`).  The
  `.reply` arm applies it on every fault kind and reply shape
  (`faultReplyTransferChecked_inPlace`,
  `faultReplyTransferChecked_donated_inPlace`,
  `faultReplyTransferChecked_unheld_inPlace`).  Before this, a `.replyRecv` answer
  woke the faulted thread `.ready` with its fault record still set, so the
  next ordinary `.reply` it received — from any server it later called — took
  the fault branch and could set its PC.
- **Restart** decodes the handler's reply arm-for-arm with seL4's
  `handleFaultReply` (`decodeFaultReply`), yielding either
  `.restart frame` — a `FaultRestartFrame` staged through the *same*
  `RegisterFile.stageReturnFrame` the WS-RA syscall return uses — or
  `.abandon`, which suspends the thread and clears the fault.  `SPSR_EL1` is
  carried outbound but **never written back**, the fail-closed counterpart of
  seL4's `sanitiseRegister`: a fault handler cannot promote its client to
  EL1 or unmask its interrupts.
- **The policy** gates the delivery: the live entry calls
  `faultDeliverOnCoreChecked` (`IPC/CrossCore/Fault.lean`, production), which
  applies the same `endpointFlowGate` the `.call` syscall arm applies — the
  live SVC seam gates every endpoint operation through `syscallEntryChecked`,
  so an ungated fault delivery would be the one endpoint flow no deployment
  policy could refuse.  A denied flow takes the **fail-closed suspend, not an
  error**: returning an error would leave the faulting thread runnable at the
  faulting instruction, which is the livelock reintroduced through the policy
  layer.  `faultEntry` reads the deployment context through
  `Platform.FFI.getKernelLabelingContext`, exactly as
  `syscallDispatchCrossCoreEntry` does.
- **The handler capability** is gated by seL4's `sendFaultIPC` predicate —
  send, and grant **or** grant-reply (`faultHandlerCapAuthorized`,
  `resolveFaultHandler_authorized`).  The reply link is structural in this
  model, so the disjunct is a policy gate rather than a mechanism
  prerequisite; the audit round replaced a send-and-grant reading that would
  have refused the idiomatic `seL4_CapRights_new(0, 1, 0, 1)` handler
  capability and suspended its clients.
- **The register window** the message reports and a resume reinstalls is the
  trap frame's, not the register mirror's: `lean_handle_fault` takes the
  core and the trap's two syndrome words (`ESR_EL1`, `FAR_EL1`) and reads
  everything else — `ELR_EL1`, `SPSR_EL1`, `x0`-`x7`, `SP_EL0` and `x30` —
  once from the published in-flight frame (`faultEntryFrame?` over
  `ffi_trap_context`, `v0.36.47` audit; before it the HAL passed the window
  as fifteen scalars and the entry re-captured the same frame), and the entry
  spills the window into the faulting thread's `registerContext` before
  building the context (`writeFaultRegistersToTcb`;
  `faultContextOfThread_writeFaultRegistersToTcb` says the context *is* the
  window).  The mirror is partial and between syscalls holds the last
  syscall's arguments, so a context built from it alone would report a stale
  argument window and reinstall it over the thread's live registers on a
  payload-free resume.  The entry's cross-core pokes are the remote cores
  whose `SchedulerState.reschedulePendingOnCore` flag the delivery raised
  (`rescheduleSgisFromFlags` over the flag vector captured before it, the
  KSC-1 accumulator of `docs/REGISTERED_DEBT.md`), as the syscall seam's are,
  and the executing core's successor runs through `scheduleLocalSuccessorFrom`
  (live since WS-BP BP7.6, `v0.36.19`).  The pre/post diff
  (`computeCrossCoreSgis`) is the specification: every core it names is poked
  or was already pending (`faultEntryDeliver_sgis_cover_diff`).
- **The return ABI is version 3**: a delivered fault message's label is its
  `seL4_Fault_tag`, so the kernel status moved to the top of the label range
  (`errorLabelBase = 2^52 - 256`; `faultLabel_lt_errorLabelBase`,
  `ofErrorLabel?_none_of_lt_base`, `returnMessageInfo_label_lt_errorLabelBase`)
  and a handler's decoder reads a successful receive carrying the tag.
- **What reaches hardware registers** is `MR0`-`MR3`: no receive path writes
  `MR4` onward into the receiver's IPC buffer yet (the WS-RA four-register
  residual, with its first consumer here), so an `unknownSyscall` or
  `userException` handler on hardware sees its first four words until that
  write lands — registered debt, closure target RR7.
- **Progress** is the payoff: `faultDeliverOnCore_not_dispatchable`
  (`IPC/Invariant/FaultProgress.lean`, production) proves that after fault
  delivery the faulting thread is neither on any core's run queue nor any
  core's current thread — on *both* dispositions, delivered and suspended —
  so the fault cannot re-fire in a loop.  The theorem needed a lemma the
  tree did not have: the cross-core priority-inheritance chain walk
  (`propagatePipChainCrossCore`) never adds a run-queue member, proven by
  induction on its fuel.  `faultDeliverOnCoreChecked_not_dispatchable` carries
  it through the policy gate, so a refusal cannot reintroduce the livelock.

The hardware seam is `@[export lean_handle_fault]`
(`SeLe4n/Kernel/FaultEntry.lean`, production), invoked by `trap.rs`'s
`deliver_fault` under the per-core `lean_ready` gate and inside the global
kernel-entry lock.  Classification is exported too — `@[export
lean_classify_synchronous_exception]` — and `trap.rs` calls it on the
hardware target instead of running its own `esr_ec` match, so the routing
decision (SVC → syscall dispatcher, everything else → fault entry) and the
delivered fault's kind cannot disagree: there is one classifier, in Lean, for
every core that may enter it.  A core whose Lean runtime is not yet
initialized classifies through the Rust mirror pinned to that table (PR #887
review round 2), because the readiness contract admits no Lean-emitted symbol
before the runtime is up, pure or not; `build.rs` derives every Lean upcall
in the HAL from the Lean tree's exports (`scan_lean_upcalls_readiness_gated`)
and fails the build on an ungated one — since review round 3 the guard has to
*dominate* the upcall (`readiness_guard_dominates`), so a readiness result
stored and never consulted, or a guard block closed above the call, no longer
passes.  The same round gave `Fault.capFault` its producer: a syscall whose
capability lookup fails at the SVC seam is delivered as a capability fault
(`syscallCapFaultOf` / `deliverSyscallCapFault`, `Platform/FFI.lean`;
`syscallDispatchFromAbi_capFault_blocks`) through this same flow-checked
delivery, on every syscall the refusal ledger does not record
(`capFaultReceivePhase?_none_iff_records`), with the `SVC` instruction as the
restart PC so a payload-free reply re-issues the syscall; and the SVC arm
reads the syscall number at full width.  The same round made the not-ready
abort fallback halt (`halt_abort_before_lean_ready`) instead of returning a
frame into the faulting instruction — a fallback may publish a frame only on
a seam whose exception advanced the PC — defined `faultHandlerCapAuthorized`
from its clause inventory (`faultHandlerRequiredRights`), added the validated
endpoint to `lockSet_tcbSetFaultHandler`, and registered the interior of a
multi-level CSpace walk as `UncoveredLockDomain.cspaceWalkInteriorCnodes`.
A fault raised at the SVC seam is a distinct outcome (`SyscallOutcome.faulted`,
tag 2; review round 5) on which the trap layer halts pending SM10.1, as it
does after every other delivered fault — never a resume, which would `eret`
the caller past the `SVC` its handler restarts it at.  A caller left blocked
or not runnable with no context restored halts the same way
(`halt_after_unrestored_block`): no frame is written for it, so no `x1` label
is reserved and a receive returns every label as data.
Review rounds 6 and 7 bound the build-time scanners that pin these
relations to the statements they stand for: the readiness guard's argument
must name the executing PE, an aliased upcall fails the build, exemptions
reconcile by occurrence, and the tag-2 decode and the `Faulted` arm are
located in `dispatch_svc`'s and the handler's own terminal matches.
`build.rs` pins the classifier relation (`scan_trap_rs_classifies_via_lean` —
the call after the gate, not the declaration; since round 6 each branch
bound to its value, `classifier_status`), and the Rust host tests replay
all 64 EC values against the Lean table.

**The SM10.1 residual, stated plainly**: a core that delivers a fault has
descheduled the faulting thread and cannot install a successor, because
per-core Lean runtime initialization — the thing that would flip
`lean_ready` — is SM10.1's obligation.  `deliver_fault` therefore prints the
delivery and takes `cpu::fatal_halt()`.  This path is unreachable at
v0.34.44 (no core sets `lean_ready` anywhere in the tree, so the trap
handler takes the pre-RR4 error-frame branch on hardware), and it is a halt
rather than a resume because resuming a faulted thread at its faulting
instruction is precisely the livelock RR4 exists to remove.

**Review round (PR #887), same version.**  Five findings, all fixed in code:

- `TCB.faultHandler` had no writer outside the test fixtures, so on a live
  system every fault took the fail-closed suspend and the mechanism above was
  verified and unreachable.  `.tcbSetFaultHandler` (syscall id 34, seL4
  `TCB_SetSpace`'s `fault_ep`) is the writer: `setThreadFaultHandlerOp`
  (`IPC/Operations/Fault.lean` §7) resolves the candidate CPtr through the
  **target's** CSpace and refuses at set time anything
  `faultHandlerCapAuthorized` would refuse at fault time, so "configured" and
  "usable" are the same thing; the authority is the TCB capability's write
  right.  It is capability-only in the enforcement boundary (44 entries), has
  a lock set (caller's TCB, target's TCB, target's CNode root in read mode),
  preserves `ipcInvariantFull`, `objects.invExt` and the low projection, and
  is mirrored in `sele4n-types` / `sele4n-abi` / `sele4n-sys`
  (`tcb_set_fault_handler`; 36 syscalls since WS-RR RR8.16 added
  `.cspaceRevoke`, 37 since WS-BP BP7.1 added `.untypedRetype`, 38 since
  it added `.untypedReset`, and 39 since it added `.tcbSetSpace`).
  Since WS-SX SX6.5 the writer is seL4-MCS's own: `.tcbSetSpace` takes the
  fault endpoint as extra capability 0 (the CSpace and VSpace roots are extra
  capabilities 1 and 2, the two root data words MR0 and MR1) and copies it into
  the thread's fourth space slot (`TCB.faultHandlerSlot`, seL4-MCS's
  `tcbFaultHandler` CTE), whose spare record the carve builds so the copy
  allocates nothing.  An empty slot leaves the thread without a handler; a
  capability that names no endpoint, or lacks the rights fault delivery needs,
  is `seL4_InvalidCapability` 1.  Fault delivery reads the slot and answers
  `missingCapability 0` when it is empty (`faulthandler.c`).  Syscall 34,
  `setThreadFaultHandlerOp` and its lock set, enforcement entry and Rust
  wrapper are retired; the ABI holds 46 syscalls.
- A current-EL abort (EC `0x25`/`0x21`) or an EL1-origin frame was delivered
  as the current *user* thread's fault, carrying the kernel's register window
  to a handler whose reply would `eret` into the kernel frame.  The syndromes
  classify as `.kernelAbort` (no fault; `dispatchSynchronousException`
  answers `.illegalState`), the entries are inert unless `SPSR_EL1.M[3:2] = 0`
  (`ExceptionContext.takenFromEl0`, `faultEntryStep_kernel_origin_inert`),
  and `trap.rs` halts first (`halt_if_kernel_origin`, the `KERNEL_ABORT`
  arm; `build.rs` pins the gate-before-classify order).
- A handler already blocked in receive woke without the fault message in its
  return frame: `faultDeliverOnCore` now stages it (`stageWokenDelivery`, the
  `.call` arm's write), with the bundle carried through.
- `.tcbResume` left a double-faulted thread's stale fault on the TCB, so its
  next ordinary Call was answered through the fault branch.  The arm runs
  `retirePendingFaultForResume` (seL4's `restart`: re-execute the faulting
  instruction with the trap-time window, fault cleared) before the resume;
  a thread carrying no fault is untouched.
- An unknown syscall number was returned to the thread as an
  `invalidSyscallNumber` frame; it is delivered as an `unknownSyscall` fault
  (`lean_handle_unknown_syscall`, `trap.rs::deliver_unknown_syscall`), seL4's
  `handleUnknownSyscall`.  Its restart PC is the `SVC` itself
  (`unknownSyscallContext`, `Platform.FFI.svcFaultIP`), seL4's `FaultIP`
  (`lel_syscall` stores `ELR - 4` for every `SVC`), as for a syscall's
  capability fault: a reply that keeps the PC re-issues the syscall, and an
  emulating handler advances it in MR8.  A VM fault's and a user exception's
  restart PC is the faulting instruction, the abort's `ELR_EL1`.

#### 6.5.0 Panic Discipline
**Added in v0.29.8**: the `rust/Cargo.toml` workspace manifest sets
`panic = "abort"` for both `[profile.dev]` and `[profile.release]`.
The default `panic = "unwind"` is undefined behavior across `extern "C"`
boundaries and requires a landing-pad implementation the bare-metal HAL
does not provide. Under `panic = "abort"`:

- A panic in any Rust HAL function calls the platform abort handler
  (which the kernel implements as an infinite `wfe` loop via
  `cpu::wfe()`), stopping the kernel deterministically. This is the
  correct behavior for invariant violations — halting is safer than
  continuing with corrupted state.
- The `EoiGuard` introduced in AK5-B relies on this discipline to
  guarantee that the GIC end-of-interrupt fires even when a handler
  panics: the compiler inserts the `Drop` call on the unwinding /
  aborting scope exit before control reaches the abort handler.
- `ffi.rs` carries a `#[cfg(all(not(panic = "abort")), not(debug_assertions))]
  compile_error!` guard so a future maintainer cannot accidentally
  re-enable unwinding on a release build.

The `[profile.test]` panic setting is intentionally omitted: Rust's
stable test harness requires unwind semantics for `#[should_panic]` tests
(the MMIO alignment and UART baud=0 regression tests use this).
`cargo test` therefore compiles every crate with unwind, while
`cargo build` / `cargo build --release` uses abort.

#### 6.5.2 Interrupt Dispatch

The GIC-400 interrupt dispatch model
(`SeLe4n/Kernel/Architecture/InterruptDispatch.lean`, AG3-D) implements the
acknowledge → dispatch → EOI sequence:

- **Acknowledge**: Read GICC_IAR to get the INTID; spurious INTIDs (≥ 1020)
  are dropped
- **Dispatch**: Timer PPI (INTID 30) → `timerTick`; mapped SPIs → endpoint
  `notificationSignal`; unmapped → error
- **EOI**: Write GICC_EOIR to signal completion (no-op in abstract model)
- **INTID space**: SGIs (0–15), PPIs (16–31), SPIs (32–319) for BCM2712
  (`InterruptId := Fin 320`; 288 SPIs, the highest `bcm2712.dtsi` wires
  being UARTA at `GIC_SPI 276`).  The HAL's `init_gic` reads
  `GICD_TYPER.ITLinesNumber` before programming the distributor and halts
  the boot if it reports fewer lines than the board's `gic_intid_count`

The `handleInterrupt` operation is the 35th `KernelOperation` constructor
with a corresponding non-interference step in the information flow model.

The Rust GIC-400 driver (`sele4n-hal/src/gic.rs`) initializes the distributor
(GICD_CTLR, IGROUPR, IPRIORITYR, ITARGETSR, ICPENDR, ISENABLER) and CPU
interface (GICC_PMR, BPR, CTLR), with a generic `dispatch_irq<F>()` handler.

#### 6.5.3 Timer Binding

The hardware timer model (`SeLe4n/Kernel/Architecture/TimerModel.lean`, AG3-E)
bridges abstract timer ticks to the ARM Generic Timer:

- **Hardware registers**: CNTPCT_EL0 (54 MHz physical counter), CNTP_CVAL_EL0
  (comparator), CNTFRQ_EL0 (frequency)
- **Mapping**: One model `timerTick` = one timer interrupt event (counter ≥
  comparator). At 1000 Hz tick rate: 54,000 counter increments per tick
- **Monotonicity**: `hardwareTimerToModelTick_monotone` proves the hardware-to-
  model conversion is monotonically non-decreasing
- **Durations convert by the ceiling** (PR #890 review round 4):
  `hardwareDurationToModelTicks` is the number of ticks an interval of
  counter cycles can span, and `hardwareTimerToModelTick_sub_le_duration`
  bounds the ticks elapsed from any start counter across an interval by it —
  the absolute conversion floors and under-counts an interval that begins
  mid-tick by one; `releaseBudgetTicks` (WS-LC LC5) is its consumer
- **`TimerInterruptBinding`**: Structure capturing the bidirectional relationship
  between hardware timer events and model timer ticks

The Rust timer driver (`sele4n-hal/src/timer.rs`) uses system register
accessors and counter-relative reprogramming for evenly-spaced interrupts.

**AI1-C (v0.27.7), per-core since SM5, commit-coupled since the v0.34.1
review closure**: The timer tick accounting path has been unified —
single-path, one owner, one site. The IRQ path
(`trap.rs::handle_irq_per_core` → `timer::per_core_timer_tick_isr`) re-arms
the hardware timer via `reprogram_timer()`, records the per-core diagnostic
tick counter, and drives the verified Lean per-core scheduler tick under the
kernel-entry lock, gated on the per-core Lean-runtime readiness mask
(`lean_ready`); it never touches the global `TICK_COUNT`. That counter
shadows the Lean model clock, and its sole incrementer is
`ffi_timer_advance_tick_count`, called by the Lean entry
(`perCoreTimerTickEntry`) **iff the atomically-committed run-loop step
advanced `machine.timer`** (the flag is definitionally the committed
state's clock delta — `perCoreTimerTickStepWithClockAdvance_flag_def`), so
the shadow equals the model clock on every arm: pre-readiness ticks,
non-boot cores and fail-closed entries advance neither.
`ffi_timer_reprogram()` is re-arm-only, so a second incrementer cannot
reappear — preserving the M-26 fix that eliminated the dual-path bug where
both the IRQ handler and FFI bridge incremented the tick count, causing
double-counting on hardware; a `build.rs` scanner additionally fails the
build if the ISR body regrows an incrementer.

#### 6.5.4 Memory Management (ARMv8)

The ARMv8 page table model (`SeLe4n/Kernel/Architecture/PageTable.lean`, AG6)
provides a formal model of the 4-level translation table structure:

- **Page table levels**: L0 (512 GB regions) → L1 (1 GB) → L2 (2 MB) → L3
  (4 KB pages). 48-bit VA space, 4 KB granule
- **Descriptor types**: Invalid, Block (L1/L2 huge pages), Table (next-level
  pointer), Page (L3 leaf entry)
- **Attributes**: `PageAttributes` captures access permissions (RW/RO/None,
  user/kernel), shareability (Non/Inner/Outer), and the access flag
- **W^X enforcement**: `hwDescriptor_wxCompliant_bridge` bridges hardware
  descriptor AP/UXN/PXN bits to the abstract VSpace W^X invariant
- **Walk**: `pageTableWalk` uses structural recursion (no fuel) with
  `pageTableWalk_fault_on_non_table_l0` (L0 fault condition) and
  `pageTableWalkPerms_wx_bridge` (W^X compliance transfer) proofs

The VSpace ARMv8 instance (`VSpaceARMv8.lean`, AG6-C/D) provides the
`VSpaceBackend` typeclass implementation using a shadow `VSpaceRoot` with
refinement proofs: `simulationRelation`, `lookupPage_refines`,
`vspaceProperty_transfer`.

The AG6-H ASID manager (`AsidManager.lean`, a bump allocator) was retired at
v0.37.111: ASIDs come from seL4's two-level pools (`AsidPoolTable`, WS-SX
SX53.2), assigned by `seL4_ARM_ASIDPool_Assign`.

#### 6.5.5 FFI Bridge (Lean ↔ Rust)

The FFI bridge (`SeLe4n/Platform/FFI.lean`, AG7 + WS-RC R2) crosses the
Lean ↔ Rust boundary in two directions:

**Lean → Rust** (`@[extern]` `opaque` declarations): the verified Lean
kernel calls into the Rust HAL.  After WS-RC R2 the surface remains
the same set of HAL primitives:

- **UART**: `ffi_uart_putchar`, `ffi_uart_getchar`
- **Timer**: `ffi_timer_get_count`, `ffi_timer_set_comparator`,
  `ffi_timer_get_frequency`
- **GIC**: `ffi_gic_acknowledge`, `ffi_gic_eoi`, `ffi_gic_enable_irq`
- **MMU**: `ffi_mmu_enable`, `ffi_mmu_set_ttbr0`, `ffi_mmu_invalidate_tlb`
- **CPU**: `ffi_cpu_wfe`, `ffi_cpu_dsb`, `ffi_cpu_isb`, `ffi_cpu_dmb`
- **Context switch**: `ffi_context_switch`
- **Interrupts**: `ffi_interrupts_disable`, `ffi_interrupts_restore`

**Rust → Lean** (`@[export]` declarations, WS-RC R2 → WS-SM →
WS-RA): the Rust HAL calls back into the verified kernel after
handling an exception bracket.  The live bridges:

- `@[export lean_syscall_dispatch_cross_core]`
  (`SeLe4n/Kernel/SyscallDispatchEntry.lean`) — the SVC bridge.  A
  BaseIO wrapper around the pure typed-ABI entry point
  `syscallDispatchFromAbi`, which spills the FFI register values
  into the current TCB and invokes `syscallEntryChecked` with the
  deployment's `LabelingContext`, `arm64DefaultLayout`, and the
  executing core read from TPIDR_EL1.  Since WS-RA (v0.33.37) the
  result crosses the boundary as a full seL4 ARM64 return frame:
  the entry publishes the frame's six words (`x0` = badge/primary
  result; `x1` = `MessageInfo` whose label carries the error —
  label 0 = success, label = discriminant + 1 on error; `x2`–`x5`
  = message registers) to a per-core mailbox via the
  `ffi_syscall_return_frame` extern, then returns an outcome tag:
  `0` = frame published, the trap handler restores it to the trap
  frame; `1` = caller blocked, no register writeback (the frame is
  delivered when the blocked thread is resumed — the context
  restore, SM10.1).  The former `syscall_dispatch_inner` export and
  its bit-63 error-flag UInt64 contract are retired.
- `@[export lean_per_core_timer_tick]`
  (`SeLe4n/Kernel/PerCoreTimerEntry.lean`, SM5) — the per-core CNTP
  ISR seam.
**WS-ZA ZA6.10** (`v0.36.173`) retired `@[export suspend_thread_cross_core]`
(`suspendThreadCrossCoreEntry`, SM6.E): it had no in-tree caller and skipped
the residency settle and its deferral, the restore target, the FP/SIMD owner
release and the HAL current-thread record; the live suspend is the
`.tcbSuspend` arm of the syscall seam, which runs all four.
**WS-RR RR5.17** retired `@[export suspend_thread_inner]`.  The
boot-pinned single-core suspend entry committed kernel state through a
bare `kernelStateRef.set` with no kernel-entry bracket, and `@[export]`
made it a live C symbol in the linked image — so its only protection was
that no Rust source declared it.  `Platform.FFI.suspendThreadInner`
survives as a Lean-side reference path the dispatch suite exercises; the
symbol does not, and a Tier-3 negative anchor keeps it retired.  Every
C-callable kernel entry a linked image carries is now bracketed by
`kernel_entry::with_kernel_entry` and gated on `lean_ready`.

Hardware-mode kernel state lives in two `IO.Ref` cells:

- `kernelStateRef : IO.Ref SystemState` — the live kernel state.
  Initialised by `bootAndInitialiseFromPlatform` (which composes
  `bootFromPlatformCheckedWithIdleThreads` with the IO.Ref seed) on
  hardware boot.  **WS-RR RR5.14** switched the composed entry from
  `bootFromPlatformChecked`, which installs no idle threads: every core
  now comes up with its own idle thread **stored**, and, as in seL4,
  on no run queue: the boot installs each core's idle TCB
  (`storeIdleThreadOnCore`, `readyIdleThread`, `.Ready`) and writes no
  scheduler field, so every queue is empty and no core's current slot
  is set (`bootFromPlatformCheckedWithIdleThreads_scheduler_eq`,
  `…_runQueueOnCore_eq`, `…_idle_resident`).  A core runs its idle
  thread only when its queue holds no eligible thread
  (`idleFallbackOnCore`), so each core's first scheduling point
  dispatches idle (`…_idleDispatchableOnCore`), and the scheduler never
  stalls (`schedulerNoStall_smp`: a scheduling point on a core whose
  idle thread is dispatchable always leaves a current thread).  The
  classification infers `.Ready` for an idle thread neither current nor
  queued; every config TCB is `.Inactive`
  (`bootSafeObjectCheck`); so the production boot state is
  `threadStateConsistent` with no hypothesis beyond the boot
  (`bootFromPlatformCheckedWithIdleThreads_threadStateConsistent`).  The
  idle slots are reserved by `PlatformConfig.wellFormed`
  (`idleSlotsReserved`), so a successful checked boot has them empty
  (`bootFromPlatformChecked_ok_idleSlotsFreshAt`) and the idle fold
  overwrites no config object.  The per-core store the boot folds
  **is** the kernel model's `storeIdleThreadOnCore` applied to the
  intermediate state's `state` (`Platform.Boot.storeIdleThread_state`,
  by `rfl`), with the four `IntermediateState` witnesses the
  operation's own preservation theorems — one body for the boot and the
  scheduler.  That consistency is a **boot-state
  theorem**, not a preserved invariant (PR #889 review round 2): the
  dispatch writes no `threadState`, so the relation the live decisions
  read — the stored flag says `.Inactive` iff the classification does —
  is stated as `threadInactiveFlagConsistent`, proved of the boot state
  (`bootFromPlatformCheckedWithIdleThreads_threadInactiveFlagConsistent`),
  and owed across the transitions as registered debt (RR7.36).  The
  reservation also covers every object a config entry *references*
  (`bootObjectReferencesReservedIdleSlot`) and is refused with its own
  diagnostic, and the idle objects are unreachable by user authority at
  all: `syscallResolveCap`, the one resolution every invoked capability
  passes through, refuses a capability naming one
  (`capTargetsReservedIdleObject`, `syscallResolveCap_ok_not_reserved`),
  so no `.tcbSuspend` can remove a core's only guaranteed runnable
  thread.  An idle thread never traps: it runs the kernel's own loop at
  EL1, so the syscall seam refuses a syscall attributed to one with the
  `.illegalState` frame, as on a core with no thread, and the fault
  entry delivers nothing for one.  The boot also establishes the
  scheduler's placement invariant `currentDequeuedUnique` (seL4's
  `ct_not_in_q`, current uniqueness and `valid_idle`: every core's
  current thread is on no run queue, current on that core alone,
  runnable and active; no idle thread is ever queued; an idle thread
  runs only on its own core and is always runnable; every TCB's two
  state fields agree), for the idle boot
  (`bootFromPlatformCheckedWithIdleThreads_currentDequeuedUnique`) and
  for the started boot, every initial-thread start being a run-queue
  stage (`bootFromPlatformCheckedStartedFor_allCores_currentDequeuedUnique`).
  Every kernel entry carries it (`RunQueueEntryStage`).  Since `v0.36.136`
  the IPC dispatch payoffs need neither it nor a bare premise: no IPC
  bundle conjunct reads the scheduler, so a requeue of the current thread
  has nothing in the bundle to re-establish.
  `bootAndInitialisePlatform platform config` is the same entry under
  the platform binding's own labeling (§6.7).
- `kernelLabelingContextRef : IO.Ref LabelingContext` — the
  deployment's information-flow labeling policy.  **WS-RR RR5.3**: it
  now defaults to `Kernel.defaultLabelingContext`, which the
  `isInsecureDefaultContext` gate **rejects**, so every checked entry
  fails closed until a boot installs a real deployment context.  It
  defaulted to `Kernel.testLabelingContext`, chosen because it *passed*
  that gate; combined with the boot wrapper's optional labeling argument,
  a hardware boot that supplied no context came up with information-flow
  enforcement vacuous.  The argument is now mandatory, and an
  inadmissible context fails the boot closed before any state is
  committed.

The IO.Ref design was chosen over thread-local register-decoded
snapshots and pure functional reconstruction because (a) the Rust
HAL serialises every SVC entry through `with_interrupts_disabled`,
giving the IO.Ref the sequential semantics it needs without
atomicity overhead; (b) thread-local snapshots would multiply FFI
symbols per syscall; (c) pure reconstruction would force
serialise/deserialise of the full `SystemState` (object store,
scheduler, CDT, …) at every syscall, making cost unbounded in
object-store size.

Production `AdapterProofHooks` (`rpi5ProductionAdapterProofHooks` in
`Platform/RPi5/ProofHooks.lean`) provides substantive preservation proofs
for all 4 adapter paths. The `proofLayerInvariantBundle` (23 conjuncts; the 18th, `liveMappingsRecorded`, says every live mapping is recorded on a capability to its frame and no thread's space slot holds a record, the 22nd, `bookkeepingAgrees`, that the ghost index, index set and type table agree with the object table, and the 23rd, `notificationLinksAgree`, that a notification's bound context and a context's bound notification name each other)
and `ipcInvariantFull` (20 conjuncts; the first 15 form `ipcInvariantCore`
after the WS-RC R4.C.7 close-out) are preserved through the FFI boundary.

**AI1-D (v0.27.7)**: The `BOOT_UART` global in `sele4n-hal/src/uart.rs` is now
synchronized via an `AtomicBool`-based `UartLock` spinlock, which disables
interrupts before acquiring the lock and restores them after release, preventing
IRQ-handler deadlock on single-core systems. This eliminates the M-27 unsafe
`static mut` that produced undefined behavior after interrupts were enabled. All
UART access (including `kprint!` macro and FFI `ffi_uart_putc`) flows through
the lock. The original `pub static mut BOOT_UART` has been replaced with
module-private `BOOT_UART_INNER` guarded by `UART_LOCK`.

#### 6.5.6 TPIDR_EL0 / TLS is thread context (v0.36.30)
`RegisterFile` (`Machine.lean`) models GPRs (x0-x30), PC, SP, the saved
processor state and the thread pointer `TPIDR_EL0` (`RegisterFile.tpidr`).

This section recorded the register as an unmodeled gap to be closed "when
context switching of system registers is implemented".  WS-BP BP7.6 made the
context restore live without closing it, and from then until v0.36.30 the gap
was a **security defect**: EL0 writes `TPIDR_EL0` with no trap and nothing saved
or restored it, so a thread read the value the previous thread on its core had
written — a 64-bit storage channel between threads sharing a core, across
domains, invisible to the non-interference theorems because the model lacked the
register.  It is trap-frame word 34 now (`trapFrameTpidrWord`), saved at every
entry and restored at every exit in the 304-byte `TrapFrame` (offset 288), and
a context restore installs the incoming thread's own value.

The other EL0-reachable controls are closed on every PE before it unmasks IRQs
(`cpu::lock_el0_system_access`): `CNTKCTL_EL1 = 0` (no EL0 counter or timer
access, so a thread cannot switch off the preemption tick), `PMUSERENR_EL0 = 0`
where a PMUv3 exists, `MDSCR_EL1 = 0`, and `TPIDRRO_EL0` and `TPIDR_EL0` cleared
of any firmware value.  Every other register EL0 can write is either in the trap
frame or in the lazily switched FP/SIMD context (BP7.9).

### 6.6 Platform Testing Limitations
The simulation platform contract (`Sim/Contract.lean`) uses a permissive
runtime contract (`True` for register context stability and memory access)
but substantive boot and interrupt contracts (AI5-A/B, v0.27.11).

**Boot contract** (`simBootContract`): Validates the empty initial object
store — matching the RPi5 production pattern.  (Its capability-reference-table
clause was retired with the table at `v0.35.78`.)

**Interrupt contract** (`simInterruptContract`): Restricts supported IRQs
to GIC-400 INTID range 0–319, with handler mapping required for supported
lines — matching the RPi5 production pattern.

**Remaining limitations**:
- The RPi5 `registerContextStable` check (6 conditions: stack alignment,
  PC kernel range, budget positivity, SP mapped, return address valid,
  TLS pointer valid) is NOT exercisable under simulation
- Cache coherency model proofs: the single-view `CacheModel.lean` predicates
  are trivially satisfied under simulation, but the SMP layer
  (`PerCoreCacheModel.lean`, WS-SM SM7.D) is **not** — its `icacheCoherent_perCore`
  (the 14th `proofLayerInvariantBundle` conjunct) distinguishes a stale cached
  line from a maintained one, and its broadcast-reach theorems separate the
  PE-local `IC IALLU` from the domain-wide `IC IALLUIS` / `IC IVAU`
- Interrupt disable/enable semantics are sequential-model approximations

**Recommendation**: Use the `Sim.Restrictive` contract for property
validation (it imposes some structural constraints). For production-
representative testing, use the RPi5 contract (`RPi5/Contract.lean`).

### 6.7 Insecure Default Labeling Context Guard
The `defaultLabelingContext` assigns `publicLabel` to all entities, defeating
all information-flow enforcement. This is formally proven insecure by
`defaultLabelingContext_insecure` and `defaultLabelingContext_all_threads_observable`.

**Runtime guard** (AI5-C, v0.27.11; **exact since WS-RR RR5.4, v0.34.48**):
`syscallEntryChecked` rejects contexts `isInsecureDefaultContext` flags,
returning `.error .policyDenied`, and `bootAndInitialiseFromPlatform` runs the
same guard before it commits anything.

The detector was a *sample*: three sentinel ids (0, 1, 42) across the four
entity classes, flagging a context only when all twelve lookups returned
`publicLabel`.  A sample cannot decide a property of a total function, and the
gap was not hypothetical — `testLabelingContext` labelled id `0` alone and
passed, while every entity that can actually run stayed `publicLabel`.

It is now an **exact** check of a *declared* witness.
`LabelingContext.separatedThreads` names two **admissible** threads the
deployment claims its labeling separates — neither the reserved sentinel nor a
per-core idle thread (`separationWitnessAdmissible`; an idle thread runs but
never originates or receives a flow, so a labeling that differs only on the
idle range separates nothing observable) — and the kernel evaluates that
inequality: a context declaring nothing is refused (fail-closed), one declaring
a pair it does not separate is refused too, and so is one whose witness names
an inadmissible id.  So `isInsecureDefaultContext ctx = false` *entails*
`LabelingContextValid.labelNonTriviality`
(`isInsecureDefaultContext_false_implies_labelNonTriviality`) with an
admissible witness (`…_false_implies_real_witness`,
`…_false_implies_witness_not_idle`) — the runtime guard discharges a
deployment obligation rather than approximating it.  It is O(1): one `Option`
match, two range checks and one label comparison.

**Production contexts** (WS-RR RR5.1): `deploymentLabelingContext` is the
constructor production code uses.  Its output is `LabelingContextValid`
unconditionally (`deploymentLabelingContext_valid`): thread/object coherence
holds by reflexivity because the constructor derives a thread's label and its
own TCB object's label from the same assignment, and non-triviality is the
structure's own field.  The source also carries the four policy fields —
`memoryOwnership`, `endpointPolicy`, `declassificationPolicy`,
`auditMonitorClearance` — with their fail-closed defaults
(`deploymentLabelingContext_policy_fields`; PR #889 review round 2), so a
platform binding configures them where it declares its labeling and the
production boot entry installs them; none bears on validity, and their own
obligations (`endpointPolicyRestricted`, `auditMonitorClearanceIsTop`) stay
where the live gates consume them.  `confinedLabelingContext` is the canonical two-domain
instance, built from the two *incomparable* corners of the lattice
(`lowTrusted` / `highUntrusted`), so neither domain can observe or influence the
other — unlike a `publicLabel` / `kernelTrusted` split, which confines in one
direction only.  The index-partitioned family stays total across the idle
range: its upper witness is `upperWitnessIndex` — the boundary, lifted past the
idle ids when the boundary falls among them — so every boundary yields an
admitted context.

**What a hardware boot installs is bound in the platform contract.**
`PlatformBinding` carries the `DeploymentLabeling` **source**
(`deploymentLabeling`), and `PlatformBinding.labeling` is
`deploymentLabelingContext` of it — so admission by the boot-time guard
(`PlatformBinding.labeling_admitted`) and full `LabelingContextValid`-ity
(`PlatformBinding.labeling_valid`) are theorems of every binding, not
obligations a binding carries.  The guard decides non-triviality alone; a
binding that stored a bare context the guard admits could still have labelled
a thread and its own TCB object incompatibly, and the non-interference
theorems would have stopped applying to that deployment without any check
noticing.  The RPi5 binding's source is `confinedDeploymentLabeling
rpi5UpperDomainBase rpi5LowerWitnessIndex …`, so its labeling is
`confinedLabelingContext rpi5UpperDomainBase rpi5LowerWitnessIndex …`
(`rpi5_deploymentLabeling`, by `rfl`; `rpi5UpperDomainBase = 0x10_0000` clears
the boot VSpace root and the idle range,
`rpi5UpperDomainBase_clears_bootVSpaceRoot` / `…_clears_idle_range`, so every
entity the boot image creates is `lowTrusted`); the three simulation bindings
carry `harnessLabelingContext`.

**The lower separation witness is the deployment's parameter, held off the
boot VSpace root by the binding** (PR #889 review round 5).  The
index-partitioned family used to fix its lower witness at thread `1`, and `1`
is the boot VSpace root's object id on every binding (`rpi5BootVSpaceRootObjId`,
`simBootVSpaceRootObjId`); a witness must be an installed thread of the boot
state, and a config carrying the canonical root cannot install a TCB at the
root's id (`bootVSpaceRootObjIdDistinct`), so every hardware boot carrying its
own root was refused for an uninstalled witness.
`indexPartitionedDeploymentLabeling` and `confinedLabelingContext` take
`lowerWitness` with its admissibility and its position below the boundary as
the caller's obligations; the RPi5 binding declares `rpi5LowerWitnessIndex`
(`2`, `rpi5LowerWitnessIndex_ne_bootVSpaceRoot`) and the harness
`harnessLowerWitnessIndex`; and `PlatformBinding.witnessesOffBootVSpaceRoot` —
neither declared witness is the binding's boot root's id — is a class
obligation every binding discharges by evaluation
(`witnesses_ne_bootVSpaceRoot` is its Prop form), because the root is not
visible where the labeling is built.  The binding's core count is bounded by
the model the same way: `PlatformBinding.coreCountLe : coreCount ≤ numCores`
is a class obligation, so `PlatformBinding.declaredCores` (the prefix
`allCores.take coreCount`) has exactly `coreCount` members
(`declaredCores_length`), membership is `c.val < coreCount`
(`mem_declaredCores_iff`) and the boot core embeds in the model
(`bootCoreModelId`); the idle-slot reservation stays model-wide, and an
undeclared core's slot is absent after the boot
(`bootFromPlatformCheckedWithIdleThreadsFor_undeclared_idle_absent`).

**The hardware entry is fixed at the RPi5 binding and boots the binding's
own configuration** (PR #889 review round 7).  `Platform.FFI.bootAndInitialiseRPi5`
is `bootAndInitialisePlatform RPi5Platform` by definition
(`bootAndInitialiseRPi5_eq`), and the boot-entry contract requires
`lean_kernel_main` (`SeLe4n.Platform.RPi5.kernelMain`, §6.2.9) to execute it and
no other kernel-state installer — the
generic entry included, so the platform cannot be varied by the entry.  The
platform entry boots `bindPlatformConfig platform config`: the caller's IRQ
table and initial objects under the binding's `bootVSpaceRoot` and the machine
configuration the binding binds for the caller's account
(`PlatformBinding.bindMachineConfig`; `bindPlatformConfig_machineConfig`,
`bindPlatformConfig_bootVSpaceRoot`, `bindPlatformConfig_initialObjects`,
`bindPlatformConfig_irqTable`, all definitional; `bootAndInitialiseRPi5_bound_config`
pins the RPi5 pair), so a caller can neither omit the canonical ASID root nor
describe hardware the image does not run on.  **The account selects among the
binding's declared configurations and never becomes one** (PR #892 review
round 2): the Raspberry Pi 5 ships in 1, 2, 4, 8 and 16 GiB (`rpi5Variants`),
the binding installs the largest variant the account covers and the smallest
when it covers none (`rpi5VariantFor`, `rpi5BoundMachineConfig`;
`rpi5VariantFor_maximal`, `rpi5VariantFor_of_uncovered`), and the bound
configuration is a member of the family whatever the caller said
(`bootAndInitialiseRPi5_bound_config_mem_family`) with the binding's PE count on
every member (`bindMachineConfig_declaredCoreCount`, read off the live boot
state by `bootAndInitialisePlatform_checked_declaredCoreCount`).  The DTB bridge
validates the board against the same function the binding installs
(`rpi5PlatformConfigFromDtb_ok_binds_detected_variant`), so a 1 GiB board boots
its own map where the fixed 4 GiB check refused it, and a board covering no
variant is refused (`rpi5PlatformConfigFromDtb_refuses_uncovered_family`).  The
coverage predicate both decide by, `machineConfigCovers`, lives in
`Platform/Boot/MemoryCoverage.lean` upstream of the bindings, with the union
reading of "covered" (`memoryRegionCoveredByUnion`) and its soundness theorem.  And a boot TCB is stored under
its own thread id: `PlatformConfig.wellFormed`'s fourth conjunct
`tcbIdentitiesMatchSlots` requires every `.tcb` entry's `tid.toObjId` to be
its `id` (`tcbIdentitiesMatchSlots_tid_eq`), the reference check reads the
`tid` directly (`idleSlotsReserved_no_idle_tid`), and a config that fails
either is refused with its own diagnostic.
`Platform.FFI.bootAndInitialisePlatform platform config` boots under the
binding's labeling on the binding's declared cores (`PlatformBinding.declaredCores`;
the RPi5 binding declares every model core, `rpi5_cores_eq_allCores`, so its
boot is the all-cores form), refuses a boot whose labeling's declared
separation witnesses are not installed threads of the boot state
(`declaredWitnessesInstalled`, PR #889 review round 3 — the guard decides
that two admissible ids are separated, only the boot state can say they are
threads), refuses a boot whose notifications queue or bind a thread of another
label (`notificationLabelsCoherent`, decided beside the witness check and before
any physical write or install; `bootAndInitialiseFromPlatformOn_incoherent`,
`incoherentNotificationLabelsBootError` — the base case of the coherence the
two-way `notificationFlowGate` keeps at every Wait and bind, under which a
declassified signal's receiver is at its notification's label; the RPi5 and
QEMU virt deployments are proved coherent under every labeling), and is
provably the checked idle boot followed by the witness and coherence checks and
the two installs with the labeling-refusal arm unreachable
(`bootAndInitialisePlatform_eq_checked_boot`); `lean_kernel_main` is its caller,
through `bootAndInitialiseRPi5OrHalt` (§6.2.9).

**The readiness guard resolves to the gate, and the boot entry handles a
failed boot** (PR #889 review round 9).  An unqualified `lean_ready(..)`
counts as the gate only where the file imports `crate::lean_ready::lean_ready`
and defines no function of that name (`bare_ready_call_resolves`) — a
same-scope helper of that name satisfied every other readiness question while
being a different predicate.  A release-surviving tripwire's fail-closed
branch must dominate every exit of its helper, not merely appear in it
(`statement_may_exit`).  And `lean_kernel_main` had to **branch** on
`bootAndInitialiseRPi5`'s `Except` and halt on `.error`
(`boot_entry_handles_failure`, the round-9 scanner check, retired at round
17 for `BootEntryContract.lean`'s `approvedBootCall`): a failed boot installs no kernel state, so
returning to the Rust caller would leave the image idling as though it had
booted.  The check parses the match's arms, so the `.error` arm's own body
must halt; a diverging statement before the handling match, or a rebinding of
the result's name, is refused (review round 10), and the halt must be the
arm's terminal action rather than a token inside it (review round 11).

**A raw id operand is refused at its lift point** (PR #889 review round 11),
**and since `v0.35.204` the bind has no raw thread operand at all.**
`syscallResolveCap` refuses a *capability* naming a reserved idle object,
which covers every arm whose operand is the resolved capability's target;
`validateThreadIdArg` and `validateObjIdArg` — the lift points every raw
operand passes through — refuse a reserved idle id
(`validateThreadIdArg_ok_not_reserved`).  Until `v0.35.204` `.schedContextBind`
resolved its capability to the SchedContext and took the thread from a raw
`args.threadId`, which is why the idle refusal had to be repeated at that lift
point — and why a holder of an ordinary SchedContext capability could bind it
to any unbound same-domain thread it could name, rewriting that thread's base
priority through the bind's Z5-G3 propagation with no TCB authority at all
(seL4-MCS's `seL4_SchedContext_Bind` takes the TCB as a capability).  MR0 is a
TCB **capability address** now (`SchedContextBindArgs.tcbCPtr`), resolved
through the caller's own CSpace with `.write` by
`resolveSchedContextBindThread` — one resolver read by the live arm and by the
scheduler-domain operand builder — exactly as `.tcbBindNotification` resolves
its notification.  `resolveSchedContextBindThread_ok_authorised` is the
authority fact (the thread bound is one the caller holds a writable TCB
capability to), `dispatchCapabilityOnly_schedContextBind_eq` pins the arm to
the resolved bind, and the idle TCB is unreachable through the bind because the
chokepoint refuses the capability
(`resolveSchedContextBindThread_refuses_idle_capability`,
`dispatchCapabilityOnly_schedContextBind_idle_capability_refused`).

**The raw suspend seam refused idle ids, and the reservation is pinned by
constructor arity** (PR #889 review round 8; the seam is retired since
`v0.36.173`, WS-ZA ZA6.10).  `suspend_thread_cross_core`
took a raw thread id and no capability, so the chokepoint's refusal never
reached it; its whole step was the pure `Kernel.suspendThreadCrossCoreStep`,
which refused an idle id with the sentinel's `.invalidArgument` before the
transition ran, and `suspendThreadCrossCoreStep_idle_refused` proved the
refusal commits nothing.  `bootObjectReferencesReservedIdleSlot` dispatches
to per-kind helpers that destructure each kernel object's constructor
(`tcbReferencesReservedIdleSlot` and seven siblings), so a new field of any
kind fails the build until it is classified; the sweep added `queuePPrev`
(`idleSlotsReserved_no_idle_queuePPrev`), a TCB's reply references and
carried capabilities, a Reply's `replyId` and `prev`, and a SchedContext's
`scId`.  `bootSafeObjectCheck` requires all three queue links of a boot TCB
empty, and the fourth `wellFormed` conjunct is `embeddedIdentitiesMatchSlots`:
every TCB, SchedContext and Reply is stored under the id it carries
(`schedContextIdentitiesMatchSlots_scId_eq`,
`replyIdentitiesMatchSlots_replyId_eq`).

**Test helper**: `testLabelingContext` is retained as a **negative fixture** —
the all-public-except-the-sentinel labeling the guard now rejects
(`isInsecureDefaultContext_testLabelingContext = true`).  Harnesses exercising
`syscallEntryChecked` use `harnessLabelingContext` (a real two-domain deployment
labeling whose lower domain covers every id the fixtures allocate, so no fixture
flow decision changes) or `uniformFixtureLabelingContext` when a fixture wants
one label over its whole id range.

### 6.8 SMP-Latent Single-Core Assumptions
WS-AN Phase AN9-J landed the secondary-core bring-up infrastructure
(`rust/sele4n-hal/src/psci.rs`, `rust/sele4n-hal/src/smp.rs`) merged
behind the runtime flag `SMP_ENABLED`, initially default-off. Since
v0.32.142 (SM5.I's serialised kernel entry) the kernel-cmdline default is
`smp_enabled=true`, so v1.0.0 ships SMP-on and operators opt *out* (see
the WS-SM binding decisions). AN12-B records the per-site inventory of kernel transitions
that depended on a single-core ordering invariant before AN9-J and now
share the AN9-J runtime gating.

The canonical inventory lives in
`SeLe4n/Kernel/Concurrency/Assumptions.lean` as
`def smpLatentInventory : List SmpLatentAssumption` with 7 entries
(`smpLatentInventory_count : smpLatentInventory.length = 7` is the
machine-checked size witness). Each entry carries five fields
(`identifier`, `singleCoreWitness`, `smpDischarge`, `sourceTheorem`,
`auditReference`).

| # | Site | Audit reference |
|---|------|-----------------|
| 1 | `cspaceLookupMultiLevel` resolved-CNode validity | H-05 / AN4-D |
| 2 | `cspaceCopy/Move/Mutate` CDT post-state composition | AK7-F.cascade / AN10-B |
| 3 | `lifecyclePreRetypeCleanup` sequential cleanup ordering | C-M04 / AN9-D |
| 4 | `timerTickOnCore` replenishment pipeline | AK2-K / AN5-D |
| 5 | `typedIdDisjointness` invariant | H-10 / AN2-D |
| 6 | `Architecture/Assumptions.lean` single-core kernel model | AG-* baseline |
| 7 | `bootFromPlatform` boot-core / current-core | CX-M03 / AN6-F |

The service graph's traversal (`serviceHasPathTo`, SVC-M01 / AN4-H) was an
eighth entry until `v0.36.145`, when the graph was removed from the kernel.

The inventory is wired into `SeLe4n.Platform.Staged` so `lake build
SeLe4n.Platform.Staged` (and therefore tier-1 CI) forces the module to
compile. Future SMP activation (flipping `SMP_ENABLED = true`) does not
require any new entries to land; instead each entry's `smpDischarge`
field documents the runtime invariant that AN9-J's bring-up code
preserves on a per-core basis.

#### WS-SM SM4.E — single-core witness retirement + retirement ledger

WS-SM **SM4.E** (plan `docs/dev_history/planning/SMP_PER_CORE_STATE_PLAN.md` §5.5)
begins discharging the inventory as the SM4 path-a per-core migration
lands. SM4.B replaced the singular `SchedulerState` fields with per-core
`Vector α numCores`, so the boot-core-only single-core witness
`bootFromPlatform_singleCore_witness` (formerly in `CrossSubsystem.lean`)
became structurally too weak to characterise the per-core shape and was
**retired** (SM4.E.1). Its replacement is the per-core SMP-shape witness
`SeLe4n.Platform.Boot.bootFromPlatform_smp_witness` — `∀ c : CoreId`, the
booted scheduler's `currentOnCore c` is `none ∨ = some (idleThreadId c)` —
with the substantive companion `bootFromPlatform_smp_currentAllNone`
(`currentOnCore c = none` on **every** core at boot). Naming the per-core
idle thread makes the witness non-vacuous (it excludes `current = some t`
for non-idle `t`) yet forward-compatible. Inventory entries 7 and 8 are
repointed to these two theorems (SM4.E.3 / SM4.E.4) and their `smpDischarge`
reads "implemented in SM4 path-a".

**WS-SM SM4.G (v0.31.36)** then installed the per-core idle threads (plan
§3.7): `idleThreadId` / `createIdleThread` /
`bootFromPlatformWithIdleThreads` (a wrapper leaving the base
`bootFromPlatform` unchanged), with `bootFromPlatformWithIdleThreads_all_cores_have_idle`
(`∀ c`, `currentOnCore c = some (idleThreadId c)` + idle TCB present — the
live `some` branch of the witness),
`…_schedulerInvariantBundle` (the installed state is scheduler-valid), and
`…_valid` (the four structural boot invariants).  All axiom-clean.

**WS-SM SM4.G audit-pass-1 (v0.31.37)** strengthened the idle-state soundness
to the **full** 9-conjunct bundle and closed a phantom-symbol gap:
`bootFromPlatformWithIdleThreads_schedulerInvariantBundleFull` proves the
installed state satisfies `schedulerInvariantBundleFull` (not merely the base
triad) — and, unlike the plain `bootFromPlatform` Full bundle (which discharges
the current-thread conjuncts vacuously via `current = none`), the idle path
discharges `currentTimeSlicePositive` and `contextMatchesCurrent`
*substantively* against the live idle TCB; bonus
`…_currentThreadInActiveDomain` places the idle thread in the boot active
domain.  The `idleThreadIdBase` docstring's `idleSlotsFreshAt` freshness
hypothesis — previously a phantom reference — is now a real predicate, with
`bootFromPlatformWithIdleThreads_preserves_platform_objects` (under freshness
the install is purely additive — no config object clobbered) and
`idleSlotsFreshAt_of_initialObjects_below_base` (freshness discharged for any
config whose objects live below `idleThreadIdBase` — the canonical RPi5/Sim
case), making the 16-bit disjointness rationale a *proven* property rather than
a convention.  All axiom-clean.

`SeLe4n/Kernel/Concurrency/Assumptions.lean` also adds the **retirement
ledger** `def smpRetiredInventory : List SmpRetiredAssumption` (SM4.E.5):
a 7-entry list mirroring `smpLatentInventory` one-to-one by `identifier`
(`smpRetiredInventory_covers_latent`), tracking the retirement of each
latent assumption toward the v1.0.0 SMP release. Each entry carries a
`SmpRetirementStatus` — `.pathARetired` for the two assumptions SM4 path-a
genuinely retires (the scheduler-state shape and the boot-core current),
`.perCoreBracketGated` for the five whose single-core property is preserved
per-core by the FFI interrupt-disabled dispatch bracket (full cross-core
retirement gated on SM5+). The honest current disposition is pinned by the
full partition `smpRetiredInventory_pathARetired_count` (= 2 at SM4.E) /
`smpRetiredInventory_perCoreBracketGated_count` (= 5) and the size by
`smpRetiredInventory_count` (= 7); WS-SM SM10 (release closure) flips the
gated entries and proves `smpRetiredInventory_complete` once SM5..SM8 land.
The ledger's per-entry names are build-anchored in `Concurrency.Anchors`
alongside the latent inventory (closing SMP-H3).

2.11. **WS-SM Phase SM3.D (post-SM3.C) deadlock-freedom, wait-graph
   acyclicity, bounded-wait, and lock-discipline grounding** — closes
   §5.4 of `docs/dev_history/planning/SMP_PER_OBJECT_LOCKS_PLAN.md` (3 PRs, 7
   sub-tasks, all LANDED) within the v0.31.9 release cut.  Proves the
   architectural keystone of SM3: **no execution of the verified
   microkernel can deadlock** when every kernel transition acquires
   its locks under SM3.C's two-phase-locking discipline in the SM0.I
   `LockId` total order.  New file
   `SeLe4n/Kernel/Concurrency/Locks/Deadlock.lean` (~584 LoC) +
   `DeadlockInventory.lean` (37-theorem inventory aggregator); three
   `LockId` strict-order helpers added to the SM0.I `Kind.lean`.

   **SM3.D.1 — `KernelExecution` model + `noDeadlock`**: the abstract
   per-core lock-state snapshot (`held : CoreId → List LockId`,
   `blocked : CoreId → Option LockId`) with `blockedAt` / `heldBy`
   predicates; `noDeadlock e` is the two-core mutual-block deadlock-
   freedom predicate.  `Decidable (noDeadlock e)` is derived via the
   finite reformulation `noDeadlockDec` + `noDeadlock_iff_dec`: the
   spec's `∃ l₁ l₂ : LockId` are pinned by the `blocked` fields, so
   the existential collapses to a decidable per-pair `mutualBlocked`
   test (no unbounded search over the infinite `LockId` type).

   **SM3.D.3 — `lockOrder_strict`**: the `LockId` strict order is
   irreflexive ∧ transitive, bundling the new `Kind.lean` helpers
   `LockId.lt_irrefl` / `LockId.lt_trans` / `LockId.lt_asymm`.
   (`Irreflexive` / `Transitive` are mathlib typeclasses unavailable
   in the core-only toolchain, so stated with explicit `∀`.)

   **SM3.D.4 — `deadlockFreedom_under_2pl_and_ordering` (Theorem
   2.1.9)**: no execution satisfying `executionFollows2PL` AND
   `executionAcquiresInLockIdOrder` reaches a two-core deadlock.  The
   proof factors through the **ladder invariant**
   `ladder_of_2pl_and_order`: every lock a blocked core holds is
   *strictly* below the lock it waits for.  This is the exact point
   where the two hypotheses combine — ordering gives `held ≤ wanted`;
   2PL (a core never blocks on a lock it already holds, `wanted ∉
   held`) upgrades it to the strict `held < wanted` that closes the
   cycle.  Both hypotheses carry genuine, non-redundant content.

   **SM3.D.5 — `waitGraph_acyclic_under_2pl`**: the dual, N-core form
   — the wait-for graph among blocked cores is a DAG.  Formalised with
   a mathlib-free transitive closure `ReachesPlus` and `Acyclic R := ∀
   c, ¬ ReachesPlus R c c`.  The wanted lock strictly increases along
   every wait edge (`blockedWaitsFor_wanted_lt`) and hence every path
   (`reachesPlus_wanted_lt`), so a cycle would force `w < w`.  The
   coherence corollary `noDeadlock_of_waitGraph_acyclic` derives the
   two-core SM3.D.4 from the N-core SM3.D.5 (a 2-cycle is a closed
   walk c₁ → c₂ → c₁).

   **SM3.D.6 — `boundedWait_under_2pl`** (full form): under the 2PL +
   ordering hypotheses, an execution is deadlock-free AND every kernel
   operation's worst-case response time is bounded —
   `noDeadlock e ∧ WCRT e c op tCs ≤ maxLockSetSize · (numCores − 1) ·
   T_cs`.  `WCRT` is contention-sensitive: for each lock in the
   operation's footprint, `contendersAhead e c` counts the cores
   actually holding it (`≤ numCores − 1`).  `KernelOperation` carries a
   `LockSet` footprint plus a `sizeWithinBound` proof, and
   `lockSetTransitions_within_bound` discharges that proof for all 25
   SM3.B `lockSet_<τ>` declarations (size `≤ maxLockSetSize`) — so the
   bound is never vacuous.  **WS-RR RR7.11 (v0.34.64) moved
   `maxLockSetSize` from 8 to 9**, and moved the constant itself to
   `Locks/LockSet.lean` beside the datatype whose cardinality it
   bounds.  The widest declared footprint was a `.replyRecv` that both
   returns a donation and installs capabilities, and its ninth member
   is the state-level lock the capability install's CDT write needs —
   a member RR7.7 had declared on the two *sending* arms and neither
   receiving one, though all four reach the same
   `ipcTransferSingleCap`.

   **WS-OD OD3.5 (v0.34.128) moved it from 9 to 11**, on the same
   footprint and for the same class of reason.  `endpointReplyRecvOnCore`
   performs *two* SchedContext hand-offs — the recorded server's
   return, then `applyCallDonationOnCore nextThread tid` when the
   receive leg dequeues a queued `Call` — and declared one, so the
   passive-server steady state wrote a SchedContext object under no
   declared lock; the eleventh member is the recorded server's own
   TCB, which is what lets a *delegated* reply declare a footprint at
   all (PR #892 review round 6 had made that case refuse for want of
   room).  In the same cut every donation-carrying footprint gained
   the state-level lock for `SystemState.scThreadIndex`, an `RHTable`
   whose insert may rehash the whole table and therefore does not
   decompose by object.

   **WS-OD OD3.7 (v0.34.130) moved it from 11 to 13**, on the same
   footprint again, and for the first time on objects the transition
   *reads* rather than writes.  `returnDonatedSchedContext` at call
   depth ≥ 2 walks one link past the reply-stack head to find the
   outer caller, and then reads that caller's TCB to validate it
   before binding a scheduling context to it — a validate-then-commit,
   so reading it unlocked is a time-of-check/time-of-use window on
   exactly that thread.  Both members are **read**-mode, and the pop
   remains O(1) at any chain depth, so this is a constant `+2` rather
   than a bound that grows with the chain.  **Only `.replyRecv`
   required the raise**: `lockSet_endpointReply` reaches nine with the
   same two members and the cancellation reply arm ten.

   **PR #894's review moved it from 16 to 21**, on that same footprint
   for the fifth consecutive time and for the same class of reason
   once more.  `.replyRecv`'s receive leg *is* `.receive`'s
   transition, so when the endpoint has no queued sender it runs
   `cleanupPreReceiveDonationChecked` on the **invoking** thread — and
   the arm's own donation return runs *after* the receive leg, so the
   invoker still carries whatever `.donated` binding it entered with.
   On a non-delegated reply the recorded server *is* the invoker and
   the reply leg has just made it `.unbound`, so that second pop is
   inert; delegation is exactly what breaks the coincidence, and
   OD3.5 had already retired the refusal that used to keep the
   delegated shape out of the declared set.  Two threads cannot be
   bound to one scheduling context, so the recorded server's members
   provably never alias the invoker's: a delegated `.replyRecv` wrote
   a SchedContext, the previous owner's TCB and two Reply objects
   under no declared lock.  The five are the same five
   `lockSet_endpointReceive` declares, because it is the same pop
   (`lockSet_endpointReplyRecvOnCore_covers_preReturn`).

   *How much of that ceiling is slack is stated rather than left to be
   re-derived.*  The re-donation members are live exactly when the
   endpoint has a queued sender and the invoker's pre-receive return
   exactly when it does not, so **no reachable state carries both
   groups**: `lockSet_endpointReplyRecvOnCore_size_le_sharp` bounds
   every state at eighteen with no hypothesis at all.  Twenty-one is
   what the *definition* can produce over all argument values, which is
   what `boundedWait_under_2pl` and the WCRT surface must consume.

   WS-HP HP6.2 (`v0.35.44`) retired the sharper `…_size_le_seventeen`
   and made the eighteen above unconditional, which is the whole of what
   repointing the footprints onto the pop's own trigger costs and buys.
   The seventeen's single merge was that the returned donation's *owner*
   is the answered caller; the head-driven trigger's second component is
   the thread **running on** the context while the answered caller is
   `.blockedOnReply`, so the coincidence occurs on no state this arm
   reaches — the merge is false rather than unproved.  In exchange the
   eighteen lost both of its coherence hypotheses, because a frame that
   heads a context provably has no frame above it.  WS-HP HP7
   (`v0.35.46`) then **deleted** both predicates, the repoint having left
   them with no consumer (§8.12.12), so a sharper reachable bound cannot
   be rebuilt on either.

   **At HEAD, the declared lock-set ceiling is **32**, the RPi5 tick admits **10 µs** per lock, and the uniform 60 µs envelope is **5760 µs**.**
   All three are *derived* — from `maxLockSetSize`, `numCores` and
   `rpi5TickBudgetMicros`, through `admissibleCriticalSection`'s own
   formula.  No gate checks prose copies of them, so a raise updates
   every live copy in the same cut; narrative may name a superseded
   value freely.  Quote the theorem
   (`admissibleCriticalSection_rpi5Tick`), never this paragraph.

   The WCRT headline is parametric in the constant, so
   `admissibleCriticalSection` for the RPi5's 1 ms tick falls
   **37 µs → 30 µs → 25 µs → 23 µs** across the four cuts, and the CC-5
   contention bound widens in proportion.  The alternative in every
   cut was a declared footprint that does not cover the objects it
   touches, or a lock acquired outside the declared set, which is
   invisible to the deadlock-freedom and serializability theorems.

   **SM3.D.5b — mode-aware deadlock-freedom**: the plan-signature
   `noDeadlock` / `waitGraph_acyclic_under_2pl` use bare `LockId`,
   which over-approximates blocking.  `conflictWaitGraph_acyclic_under_2pl`
   refines this — an edge fires only on a genuine
   `AccessMode.conflicts` (two readers never block) — and is proved
   acyclic via `Acyclic_mono` (it is a subgraph of the plain wait
   graph).

   **SM3.D §7b — model↔kernel bridge**: `lockSetHeld_realizes_heldBy`
   connects the abstract `KernelExecution.heldBy` (via `executionOfHeld`)
   to SM3.C's concrete `lockSetHeld` / `lockHeld`, which read the actual
   per-object `RwLockState` of a `SystemState` — so a deadlock-relevant
   abstract "held" edge is realised by a genuine kernel lock holding.

   **SM3.D §7 — grounding**: `execution_satisfies_hypotheses_of_all_prefix`
   discharges both abstract hypotheses from the SM3.B
   `lockAcquireSequence` canonical sort.  A blocked core in
   `withLockSet`'s growing phase holds a `Nodup`-keyed ascending
   *prefix* (`CorePrefixOf`) of its transition's acquire order and
   waits on the next element, which forces 2PL
   (`coreFollows2PL_of_prefix`, via the `Nodup` split) and ordering
   (`coreAcquiresInOrder_of_prefix`, via `lockSet_acquired_in_order`).
   This realises plan §3.7's "By 2PL, H_c is the prefix of c's
   `lockAcquireSequence(S_c)`" step: the deadlock-freedom hypotheses
   are *consequences* of `withLockSet`, not assumptions.

   **Tests**: `tests/DeadlockFreedomSuite.lean` (~357 LoC) — surface
   anchors for every SM3.D symbol, decidable examples on concrete
   `KernelExecution` fixtures, compile-time theorem-inhabitation
   `example`s, and 30 runtime `assertBool` assertions.  Includes a
   non-vacuity witness: a genuine 2-core deadlock fixture that IS a
   mutual block AND necessarily violates the ordering hypothesis
   (every deadlock state falsifies a hypothesis).  Wired into Tier 2
   (negative) + Tier 3 (invariant surface).  **Axiom budget for
   SM3.D**: 0 Lean axioms, 0 sorries.

2.12. **WS-SM Phase SM3.E (post-SM3.D) serializability, conflict-graph
   acyclicity, single-core proof preservation — SM3 CLOSED** — the
   second architectural keystone of SM3 (after SM3.D's deadlock-freedom):
   **every interleaved execution of kernel transitions under strict
   two-phase locking is conflict-equivalent to a serial execution**
   (Bernstein et al. 1987, Theorem 2.1.10), the serial order being the
   commit-time order.  New module
   `SeLe4n/Kernel/Concurrency/Locks/Serializability.lean` (~1857 LoC) +
   `SerializabilityInventory.lean` (111-theorem inventory), staged via
   `Concurrency.LockSet`.

   - **SM3.E.1 — `conflictOrder`**: the `KernelTransitionInstance`
     schedule model `(lockSet, core, commitTime, acquireTime, action)`;
     two instances conflict-order on a shared `LockId` in conflicting
     modes when the first commits no later than the second acquires it.
     Decidable via the Bool `ktiConflictsB` (+ `ktiConflictsB_iff`).
   - **SM3.E.2 — `serialEquivalent`**: `applySequential` folds the
     schedule's actions; two schedules are serial-equivalent when they
     produce the same final state.  Under strict 2PL each transition
     commits atomically (SM3.C.7), so `applySequential` on the commit
     order computes the interleaved net effect.
   - **SM3.E.3 — `serializability_under_2pl` (Theorem 2.1.10)**: every
     strict-2PL execution is serial-equivalent to the commit-sorted
     serial order (a permutation, commit-ascending = topological sort).
     Reduces to `conflictGraph_acyclic` (the acyclic conflict graph,
     proved like SM3.D's wait-graph via strict-`<`-along-edges over
     commit times) plus the commuting-transposition reordering
     (`commitSort_commutingReorder` under the strict-2PL
     `outOfOrderCommute` hypothesis).
   - **SM3.E.4 — `strictly_2pl_preserved`**: every `withLockSet`-built
     transition holds all its locks until commit
     (`conflictOrder_commit_le` forces conflict resolution in commit
     order).
   - **SM3.E.5 — commutativity**: ≥8 lemmas at two honest fidelities —
     structural `actionsCommute` for read-only and disjoint-subsystem
     pairs; observational `objStoreEquiv` for write/write on distinct
     objects (the Robin-Hood store's slot layout is insertion-order-
     dependent, and conflict-serializability is an observational
     property, so this is faithful).
   - **SM3.E.6 — `singleCore_proof_preservation` (Corollary 2.1.11)**:
     the pre→post meta-theorem lifting single-core theorems to SMP,
     reusing SM3.C.8's `withLockSet_invariant_preserved`.  Over the pair
     since WS-LS LS2.1 and hypothesis-free: the single-core argument's
     "no other core mutates the footprint" is the bracket's guard
     (`BracketSpec.guard`, obligation O4), established under the entry
     lock by `guard_of_unheld`; the word-level
     `withLockSet_growing_phase_establishes_lockSetHeld` stays beside it
     until LS3.1.
   - **SM3.E (audit-pass-3) — atomicity bridge + observational
     serializability + second Cor 2.1.11 instantiation**: closes the
     three gaps the initial landing documented as deferred but did not
     implement.  (a) `withLockSet_observation_eq_action` +
     `applySequentialWithLockSet_observation` connect the bare-action
     `applySequential` model back to SM3.C.7's `withLockSet` atomicity,
     so the headline theorem reasons about real 2PL-wrapped transitions.
     (b) `serializability_under_2pl_obs` proves serial-equivalence up to
     `objStoreEquiv` for write/write-to-distinct-object schedules (the
     structural headline reorders via `Eq`, which write/write pairs do
     not satisfy), threading `invExt` through the `commitSort` reorder;
     `objStoreWriteInstance` is the canonical covered instance.
     (c) `withLockSet_preserves_objectType_at` proved the 2PL machinery
     preserves a second real invariant (per-key kind-tag equality bundled
     with `invExt`), demonstrating the Cor 2.1.11 lever generalises
     beyond `objStoreLock.wf`.
   - **SM3.E (audit-pass-4) — atomicity-bridge non-vacuity (§9b)**: a
     comprehensive `#print axioms` sweep over all 106 inventory theorems
     confirmed they are axiom-clean.  The §9 bridge's `AcquireInsensitive`
     / `ReleaseInsensitive` hypotheses had no concrete witness (unlike
     §8b/§8c/§10), so §9b exhibited the `scheduler` projection as a genuine
     non-trivial observer discharging both unconditionally and applied the
     bridge non-vacuously (`withLockSet_observation_scheduler_witness`).
     Inventory 106 → 111.
   - **WS-LS LS2.1 — the bridge and the lever over the pair**: the §9
     bridge is `applySequentialWithLockSet_kernel` — the bracketed
     execution's kernel half *is* `applySequential`, as a state equality —
     and `withLockSet_observation_eq_action` /
     `applySequentialWithLockSet_observation` hold for every observer with
     no hypothesis; §8b, §8c and §9b, which witnessed the dropped
     lock-insensitivity hypotheses, are deleted (inventory 111 → 98).
   - **SM3.E.7/E.8 — tests**: `tests/SerializabilitySuite.lean`
     (60+ surface anchors + 18 decidable examples + 6 theorem-application
     witnesses + 27 runtime assertions) + 8 major-theorem `#check`
     anchors in `tests/SmpSurfaceAnchors.lean`.  Tier 2 + Tier 3 wired.

   **Non-vacuity**: `serializability_of_readOnly_schedule` proves a
   hypothesis-free family (read-only schedules) is serial-equivalent to
   its commit sort.  **Axiom budget for SM3.E**: 0 Lean axioms, 0
   sorries.  **SM3 CLOSED** — all five sub-phases LANDED (SM3.A–SM3.E);
   the `@[export]`-body migration (SM3.C.9) remains deferred to SM5+.

2.13. **WS-SM Phase SM4.A (v0.31.11) per-core `Vector` bootstrap +
   PlatformBinding** — opens SM4, the path-a replacement of the singular
   `SchedulerState` fields with `Vector α coreCount` indexed by
   `CoreId`.  All eight sub-tasks landed in one cut; SM4.A.1 + SM4.A.2
   are the new Lean-side work, SM4.A.3..SM4.A.8 confirm/recap the SM0
   deliverables the per-core `Vector` machinery rests on.

   - **SM4.A.1 + SM4.A.2 — `SeLe4n.PerCoreVector` bootstrap** (`Prelude.lean`):
     per plan §4.2 the implementation uses Lean core's `Array`-backed
     `Vector α n` (not `List.Vector`) — the only choice giving
     compile-time length safety (`CoreId = Fin n` indexing in-bounds by
     construction), O(1) random access, decidable equality, AND an
     `Array`-backed runtime.  Lean core's vector lemmas are stated in
     `getElem` (`Nat`-indexed) form; the SM4 per-core accessors index
     with a `Fin n` value via `Vector.get`, so the block re-expresses
     them in `Vector.get` form on top of the definitional bridge
     `get_eq_getElem` (`v.get i = v[i.val]`, by `rfl`).  Six helpers
     (`namespace SeLe4n.PerCoreVector`): `get_set_eq` (read-after-write at the
     same core), `get_set_ne` (a per-core write frames every other
     core's slot), `toList_length` (`v.toList.length = n`), `replicate_get`
     (every slot of a replicate holds the value — the SM4.B.9 default-
     init workhorse), `ext` (per-core `Vector.get`-form extensionality;
     intentionally not `@[ext]`-tagged so the core `_root_.Vector.ext`
     keeps firing under the `ext` tactic), and `nodup_of_finRange`
     (`(List.finRange n).Nodup` for arbitrary `n` — Lean core has
     `nodup_range` but no `nodup_finRange`; proved by induction via
     `finRange_succ` + `Fin.succ_ne_zero` + `Fin.succ_inj`, generalising
     `Concurrency.allCores_nodup`'s literal-4 `decide` to a platform-
     parameterised `coreCount`).
   - **SM4.A.3 — runtime efficiency**: `Vector α n` is `Array`-backed
     (`structure Vector where toArray : Array α`) with `@[inline,
     expose]` `get`/`set`/`replicate`, so it compiles to O(1) `Array`
     operations.  Backed by two layers of evidence: the codegen
     (emitting the C shows `Vector.get` → `lean_array_fget`, `set` →
     `lean_array_fset`, `replicate` → `lean_mk_array`, no `lean_list_*`
     ops) and the persistent
     type-level witness `get_eq_toArray_getElem` (`v.get i =
     v.toArray[i.val]`, so `.get` indexes `toArray` directly — a future
     refactor breaking the array routing fails the build).  (The full
     `lake exe sele4n` per-core-access trace lands at SM4.B.15, once
     `SchedulerState` is itself `Vector`-shaped.)
   - **SM4.A.4 — RPi5 `coreCount = 4`**: confirmed, pinned to
     `Concurrency.numCores` via `numCores_eq_rpi5_coreCount` (`rfl`).
   - **SM4.A.5 — simulation bindings**: added the single-core sim
     `SimSingleCorePlatform` (`coreCount := 1`) alongside the 4-core SMP
     sims (`SimPlatform` / `SimRestrictivePlatform`, `coreCount := 4`),
     realising the single-core variant the SM0.G code comment
     anticipated — the minimal non-degenerate per-core topology and the
     SM4.B.15 byte-identical single-core trace target.  Exercised at
     runtime: a topology-parametric per-core read-fold drives the
     binding's `coreCount` through the `Vector` machinery end-to-end.
   - **SM4.A.6 / SM4.A.7 / SM4.A.8 — recaps** of `CoreId = Fin
     numCores`, `bootCoreId`, and `allCores` (`allCores_length`,
     `allCores_nodup`).  `allCores_nodup` is rewired to prove via the
     SM4.A.2 `nodup_of_finRange numCores` (replacing its literal-`4`
     `decide`), so the generalisation is load-bearing in production.

   **Test coverage**: `tests/PerCoreVectorSuite.lean`
   (`lake exe per_core_vector_suite`) — 22 surface anchors, 40 decidable
   examples, 34 runtime assertions across seven sections (incl. SM4.A.1
   instance anchors verifying `Vector (Option ThreadId) numCores` carries
   `DecidableEq`/`Repr`/`Inhabited`/`BEq`); Tier 2 + Tier 3 wired.
   **Axiom budget for SM4.A**: 0 Lean axioms, 0 sorries.

   **SM4.B — `SchedulerState` path-a `Vector` replacement (v0.31.12).**
   The seven singular per-core `SchedulerState` fields (`runQueue`,
   `current`, `replenishQueue`, `activeDomain`, `domainTimeRemaining`,
   `domainScheduleIndex`, `lastTimeoutErrors`) flip from scalars to
   `Vector α Concurrency.numCores` indexed by `CoreId`, with
   `Vector.replicate numCores <neutral>` defaults; `domainSchedule` and
   `configDefaultTimeSlice` stay system-wide. The seven `…OnCore`
   accessors are now `Vector.get`-backed and gain seven matching
   `set…OnCore` writers, governed by a 70-lemma `@[simp]` store/load
   algebra (7 read-after-write + 7 same-field cross-core independence
   `_ne` + 42 cross-field frame + 14 system-wide-field frame). Because
   `Vector.get (Vector.set …)` is not
   definitional, these proved lemmas — not `rfl`/iota — drive every
   post-write read reduction, which is how the whole production import
   closure (scheduler operations + preservation, SchedContext,
   lifecycle, IPC, priority inheritance, information-flow projection +
   NI, architecture invariants, cross-subsystem, boot, freeze) re-proves
   without behavioural change. `default_state_perCoreInitialized`
   (SM4.B.9) and `SchedulerState.ext_perCore` (SM4.B.10) anchor the
   per-core defaults and extensionality. The executable trace remains
   **byte-identical** to `main_trace_smoke.expected` (SM4.B.15) because
   the boot core behaves exactly as the former scalar. Axiom budget for
   SM4.B: 0 axioms, 0 sorries. Follow-on: SM4.C/SM4.D (theorem
   migrations), SM4.E (`bootFromPlatform_smp_witness` + witness
   retirement).

   **The reschedule-pending flag (`v0.36.51`, KSC-1 PR A).**  An eighth
   per-core field, `reschedulePending : PerCoreFlags` (one bit per core in a
   word since `v0.36.82`, so a snapshot of it is a scalar), read through
   `reschedulePendingOnCore` and written only by `markReschedulePendingOnCore`
   / `markReschedulePendingOnCoreIf` (set) and `clearReschedulePendingOnCore`
   (clear), with the same store/load algebra, `ext_perCore` hypothesis and
   `default_` pin as the seven.  It means "a scheduling point is owed on this
   core": every transition that writes a remote core's run queue or
   `current` slot, or changes the effective scheduling key of a
   thread queued or current there without a run-queue write
   (`markKeyChangeFor`, over the captured pre-state key), sets it, and the
   flagged core's own scheduling points — `handleRescheduleSgiOnCore` and
   `scheduleEffectiveOnCore` — clear it as their last write.  The flag is not
   in the information-flow projection.  In this cut nothing on the dispatch
   path reads it: `computeCrossCoreSgis` remains the decider and the Tier 2
   differential suite holds `rescheduleSgisFromFlags` to it (a superset on
   every scenario, equal for the exact writers); the row's PR B proves the
   flags cover the diff and PR C switches the seams.

   **Coverage (`v0.36.52`, KSC-1 PR B1).**  A step `pre → post` on
   executing core `e` covers a remote core when that core's flag is up
   afterwards or its decision was not staled (nothing joined its queue, no
   queued thread's key moved, its `current` slot is unchanged and its
   occupant's key did not weaken) — `reschedulePendingCovers`.  Coverage
   composes across steps that lower no remote flag, and on a covering step
   every core `computeCrossCoreSgis` names is in `rescheduleSgisFromFlags`
   or was already pending (`computeCrossCoreSgis_mem_flags_of_covers`).
   The flags may over-approximate the diff; they never miss a core.
   `markKeyChangeFor` checks every core's queue and `current` slot rather
   than the thread's routed home, so its coverage needs no placement
   invariant.

   **Binding writers (`v0.36.53`, KSC-1 PR B2a).**  Lending and returning a
   scheduling context rewrite two threads' bindings, and so their effective
   deadlines, with no run-queue write.  Both end in `markKeyChangeFrom pre
   post tid` for each thread: the key is read on `pre` and every core whose
   queue holds the thread when its key moved, or whose `current` slot holds
   it when its key weakened, is flagged (`markKeyChangeFrom_flagged`).  Their
   scheduler frames, and those of the operations built on them, say the
   scheduler is unchanged except the flags.

   **Coverage through the dispatcher (`v0.36.54`, KSC-1 PR B2b).**  The
   bound unbind and resume's boost write end in the same hook.  `stepCovers
   e pre post` (every core the diff names is flagged by the step or was
   already pending, and no flag is lowered) is proved on the executing core
   for every arm the checked dispatcher routes, for the checked dispatch, the
   checked entry and `syscallDispatchFromAbi`, and for the state pair each
   committing seam diffs: the syscall step (dispatch, return staging, local
   successor, residency settlement), the fault entry and the suspend entry.
   With the post-state's TCB self-identity,
   `computeCrossCoreSgis_mem_flags_of_covers` turns that into
   what PR C's seam switch needs.  The retype arm assumes its target is
   detached (`retypeTargetDetached`), the precondition the dispatch's
   invariant payoff already consumes.

   **The seams read the flags (`v0.36.55`, KSC-1 PR C).**  The syscall
   step, the fault entry and the suspend entry fire
   `rescheduleSgisFromFlags` over the flag vector they captured before the
   transition (`reschedulePendingSnapshot`), and each seam's SGIs are proved
   to cover the diff, which stays as the specification
   (`syscallDispatchCrossCoreStep_sgis_cover_diff`,
   `faultEntryDeliver_sgis_cover_diff`).  The syscall step reads nothing
   else of its pre-state after the dispatch: the caller's return staging,
   the local successor and the three shootdown reads take the captured
   caller and `tlbShootdown` record (`stageCallerReturnFor`,
   `scheduleLocalSuccessorFrom`, `shootdownPostedTargetsFrom`,
   `shootdownRoundWindowFrom`; each two-state form is defined through its
   capture form), and the dispatch's unreachable
   error arm is discharged (`syscallDispatchFromAbi_ne_error`).  Since the
   flags over-approximate the diff, single-core inertness of the flag seam
   is not yet a theorem (a registered debt row); the suspend entry's refusal
   arm still returns its pre-state (another).

   **The key includes the domain (`v0.36.57`).**  The selector admits a
   thread only when `tcb.domain` is the core's active domain, so a domain
   move changes eligibility as surely as a priority or deadline move.  The
   key `markKeyChangeFor` compares and `crossCoreSgiBody` diffs is now
   `effectiveSchedParams` (`priority × deadline × domain`): a queued
   thread's key moved when any of the three changed, and a current
   thread's weakened when its priority dropped, its deadline grew later or
   its domain changed.  Reconfiguring a scheduling context that moves its
   bound thread's domain therefore pokes the core the thread is queued or
   running on; before, neither the diff nor the flags did.  The receiver
   (`handleRescheduleSgiOnCore`) re-selects over the queue, so a queued
   thread that moved into the active domain can preempt, and it drops an
   incumbent outside the active domain (`currentOutsideActiveDomainOnCore`):
   any in-domain candidate displaces it whatever their priorities, and with
   none the incumbent is re-queued and the core left idle
   (`dropCurrentOnCore`).  The core's idle thread is never dropped.

   **The executing core pokes itself (`v0.36.57`).**  A flag a step
   raises on the core it ran on (a writer that weakened the caller's own
   key, or an enqueue that may outrank it) and leaves up is a scheduling
   point the core owes itself, so `rescheduleSgisFromFlags` names every
   core whose flag rose, the executing core included.  The core takes that
   SGI as the entry returns, and the reschedule entry runs the receiver
   under the core's own lock.  It is not run inline: a key writer's lock
   footprint (configure, bind) holds the thread's home core, which need not
   be the core it runs on.  The seams' inline reschedule stays for a
   vacated core, whose handler lowers the flag, so no self-poke follows.
   Before, the flag stayed up until the core's next scheduling point and
   swallowed the `false → true` edge a later remote writer needs.

   **An empty core resumes the idle loop (`v0.36.57`).**  A core with no
   current thread resumes the kernel's wait loop
   (`restoreTargetOnCore` names `.idle`), not nothing.  The trap layer
   returns through the frame it captured when no restore is installed, and
   on an empty core that frame belongs to the thread the model just took
   off it.  Before, a domain window with nothing runnable (the idle thread
   is domain 0, so it is not admitted in any other domain) let the previous
   window's thread run on through it, as did a thread that blocked or was
   evicted there.

   **SM4.C — per-core scheduler invariant migration (v0.31.13).**  Lifts
   the scheduler invariant *predicates* from the single-core forms (pinned
   to `bootCoreId` after SM4.B) to per-core forms parameterised by an
   explicit `(c : CoreId)` (plan §5.3 / §5.6, migration pattern §3.4).
   The migration is **additive and soundness-preserving**: every per-core
   form at `bootCoreId` is *definitionally* the existing single-core
   predicate (proved as `Iff.rfl`), so the live `schedulerInvariantBundle*`
   / `crossSubsystemInvariant` surface stays green and SM4.C strictly
   adds the per-core layer SM5 consumes.  New module
   `SeLe4n/Kernel/Scheduler/Invariant/PerCore.lean` (~380 LoC, staged
   via `Platform/Staged.lean`):
   - **§1 (16 per-core predicate forms)** — the full per-core slice of
     `schedulerInvariantBundleExtended`'s genuinely-per-core conjuncts:
     `queueCurrentConsistentOnCore` / `runQueueUniqueOnCore` /
     `currentThreadValidOnCore` / `currentThreadInActiveDomainOnCore` /
     `timeSlicePositiveOnCore` / `currentTimeSlicePositiveOnCore` /
     `edfCurrentHasEarliestDeadlineOnCore` / `contextMatchesCurrentOnCore`
     / `runnableThreadsAreTCBsOnCore` / `schedulerPriorityMatchOnCore` /
     `domainTimeRemainingPositiveOnCore` / `currentBudgetPositiveOnCore`
     / `budgetPositiveOnCore` / `replenishmentPipelineOrderOnCore` /
     `replenishQueueValidOnCore` / `effectiveParamsMatchRunQueueOnCore`.
   - **§2 (16 boot-core bridges)** — each `…OnCore_bootCore_iff` is
     `Iff.rfl`, the non-orphan defeq grounding to the live single-core
     predicates.
   - **§3 (SM4.C.29 aggregate)** — `schedulerInvariant_perCore st c` is
     the 10-conjunct per-core analogue of `schedulerInvariantBundleFull`
     (minus the system-wide `domainScheduleEntriesPositive`);
     `schedulerInvariant_smp st := ∀ c, schedulerInvariant_perCore st c`;
     `schedulerInvariant_perCore_aggregateForall` bridges the two
     (plan §5.6); 10 per-conjunct projections mirror the
     `schedulerInvariantBundleFull_to_*` family.
   - **§4 (bundle bridges)** —
     `schedulerInvariantBundleFull_to_perCore_bootCore` (and the
     `Extended` lift) proves the existing single-core preservation work
     yields a per-core preservation at the boot core *for free*; the
     converse `…_bootCore_to_bundleFull` reassembles the full bundle
     from the per-core slice plus the system-wide
     `domainScheduleEntriesPositive`.
   - **§5 (default-state)** — `default_schedulerInvariant_perCore (c)`
     proves every core satisfies the per-core invariant on the freshly-
     booted system; `default_schedulerInvariant_smp` is the full SMP form.
   - **§6 (frame + SM4.C.30 pairwise independence)** — the substantive
     cross-core-independence content.  `schedulerInvariant_perCore_frame`
     is the general frame lemma (core `c`'s invariant depends only on
     core `c`'s `current`/`runQueue`/`domainTimeRemaining` plus `objects`
     and `machine.regs`); `…_frame_idle` is the regs-independent variant
     for idle cores (used when a boot operation re-writes `machine.regs`,
     e.g. `schedule`'s context restore — the idle cores' invariants stay
     preserved because their current-dependent conjuncts are vacuous);
     three cross-core independence corollaries
     (`_independent_of_setCurrentOnCore`, `…setRunQueueOnCore`,
     `…setDomainTimeRemainingOnCore`) instantiate the frame via the SM4.B
     `set…OnCore_…OnCore_ne` algebra; **`schedulerInvariant_perCore_pairwise`**
     (the SM4.C.30 deliverable) *strengthens* the plan's documentation-
     only `P ↔ P` form per the implement-the-improvement rule into a
     substantive theorem: for `c₁ ≠ c₂`, overwriting all three of core
     `c₂`'s invariant-read slots leaves core `c₁`'s invariant unchanged.
   - **§7 (SMP-preservation skeleton)** —
     `schedulerInvariant_smp_of_bootCore_and_idle_frame` is the SM5
     migration bridge: a per-core operation's preservation needs to be
     reproven only at the core it writes; every other core discharges
     by the idle frame lemma.

   **Test coverage**: `tests/SchedulerInvariantPerCoreSuite.lean`
   (`lake exe scheduler_invariant_per_core_suite`) — 60+ Tier-3 surface
   anchors, 12 elaboration-time `example`s applying every headline
   theorem to verified inputs, and 16 runtime `assertBool` assertions
   across four sections (default-state per-core foundations on every
   core in `allCores`; theorem-application checks; cross-core pairwise
   independence; boot-core bridge reflexivity).  Tier-2 + Tier-3 wired.
   **Axiom budget for SM4.C**: 0 Lean axioms, 0 sorries — every theorem
   depends only on `propext` / `Quot.sound` / `Classical.choice`
   (verified via `#print axioms` on the headline theorems).  Follow-on:
   SM4.D (cross-subsystem theorem migrations), SM4.E
   (`bootFromPlatform_smp_witness` + single-core witness retirement).

---

## 7. Acceptance Expectations

### 7.1 Per-Workstream Acceptance Gates

Each workstream has defined entry/exit criteria. Common acceptance patterns:

1. implementation compiles and passes tiered validation,
2. new/modified theorems are non-tautological and non-trivial,
3. executable trace evidence captures semantic breadcrumbs,
4. documentation is synchronized across all canonical surfaces,
5. no regressions in previously-completed workstream contracts.

### 7.2 Milestone-Moving PR Requirements

Every milestone-moving PR should include:

1. workstream ID(s) advanced,
2. objective and exit-criterion delta,
3. command evidence,
4. synchronized docs updates (README/spec/development/GitBook as needed),
5. explicit deferrals (if any) and destination workstream.

---

## 8. Model Fidelity & Type Safety

### 8.1 Object Capacity Bounds

The abstract model uses unbounded `Nat` for object indices. For the RPi5
hardware target, the expected maximum object count is `maxObjects = 65536`.

- **Ghost bookkeeping** (since `v0.37.15`, WS-UC UC2): the object index,
  the object-index set and the lifecycle type table are proof-only ghosts
  (`SeLe4n.Erased`; fields `objectIndexGhost`, `objectIndexSetGhost`,
  `LifecycleMetadata.objectTypesGhost`; the set and the type table are plain
  functions, `GhostSet`/`GhostMap`, since `v0.37.133`), so the compiled kernel stores none
  of them and a carve builds none of their cells.  Their agreement with the
  object table is `SystemState.bookkeepingAgrees` (the index lists exactly the
  stored identifiers without duplicates, the set contains exactly them, the
  type table is consistent), the proof-layer bundle's 22nd conjunct, carried
  by the default state and boot and kept by every kernel entry
  (`syscallDispatchEntryState_preserves_bookkeepingAgrees` and its timer,
  reschedule, interrupt, fault, unknown-syscall and FP/SIMD siblings, through
  each step's `MappingStage`) and by the taint-word frame; every compiled read
  that used to walk them reads
  the object table instead (the capacity check, the PIP-chain fuel, the
  information-flow index, the SGI and admission walks, `storeIsFresh`, the
  store-locality kind checks), each proven independent of the table's
  iteration order.
- **Bound predicate**: `objectCountBounded st` asserts
  `st.objects.size ≤ maxObjects` (defined in `Model/State.lean`); the ghost
  index has the same length wherever the bookkeeping agrees
  (`SystemState.bookkeepingAgrees.objectIndex_length`).
- **Capacity enforcement** (since `v0.37.99`, WS-SX SX53.1 part 3): no
  global count is checked.  A retype window draws its objects' ids from its
  untyped's label's range and returns `objectStoreCapacityExceeded`, before
  any write, when the range has too few free ids; the objects and the free ids
  together fit `maxObjects` on every reachable state
  (`SystemState.idPoolsCounted`), so the object count is bounded
  (`SystemState.bookkeepingAgrees.countBounded`).  The window that fills the
  store to `maxObjects` succeeds without a resize and the next finds its range
  empty (`runObjectStoreCapacityBoundaryChecks`). In-place updates of existing
  objects are always permitted; `storeObject` is infallible.
  **Machine-checked (AF2-A)**: `storeObject_existing_preserves_objectIndex_length`
  proves in-place mutations preserve `objectIndex` length exactly.
- **Boot-sized tables** (since `v0.37.16`, WS-UC UC3): the boot builds the
  object table at `bootTableCapacity` = 2^17 slots, which holds `maxObjects`
  objects below the 75% load at which `RHTable.insert` resizes.  On such a
  table in bound `insert` equals `insertNoResize`
  (`SystemState.objects_insert_eq_insertNoResize`), so a live insert never
  rebuilds a slot array.  The capacity fact (`SystemState.tablesPresized`) is
  `bookkeepingAgrees.presized`, part of the bundle's 22nd conjunct, and every
  kernel entry keeps it: no step shrinks the table (`ghostsKept`'s
  `objectsCapacity`).  Corollary
  `proofLayerInvariantBundle.objects_insert_eq_insertNoResize`; the carve's heap
  model reads no growth there for any child id below `maxObjects`
  (`storeInsertGrowHeapBytes_objects_eq_zero`).
  The ASID pool table is a fixed-size vector, so it never resizes (since
  v0.37.108, when it replaced the ASID Robin Hood table).  Only the boot's
  own state holds a boot-sized table: the boot starts from
  `SystemState.bootEmpty ()` (through `mkEmptyIntermediateState ()`), which
  builds it where the boot calls it (`RHTable.emptyFresh`,
  `never_extract`), so the boot owns and fills it in place; the default
  state keeps 16-slot tables, so no closed state a module initializer builds
  holds a boot-sized table.  The bundle's base case is the empty boot
  (`emptyBoot_proofLayerInvariantBundle`, from `emptyBoot_bootLinkedShape`).
- **A carve owns its cells** (since `v0.37.17`, WS-UC UC4): no cell a carve
  builds comes to hold another object.  A capability copy writes its target
  into the destination record's own target cell whatever either names
  (`CapTarget.copyOver`, through `CapTarget.over`; `copyOver_eq` keeps it equal
  to `src`).  Every target constructor carries one word, a CNode slot its CNode
  and slot paired into one (`CapTarget.cnodeSlotWord`, `SeLe4n.pairWords`,
  `unpairWord_pairWords`), so every constructor has the same cell and no change
  of constructor allocates; `CapTarget.over` matches the destination against
  its own constructor in every branch (an out-of-line constructor test,
  `CapTarget.tagOf`), because a match whose arms all build the same thing is
  folded into one arm that matches nothing and so reuses nothing.  So does a capability record built where no
  spare record is kept (`Capability.ofFields` through `CapTarget.fresh`,
  `Capability.ofFields_eq`).  The compiled Robin Hood insert moves a displaced
  entry (`RHEntry.bumpDist`) rather than rebuilding it (`insertCellLoop_eq`).
  The queue unlink and the slot lookup run out-of-line fast forms
  (`queueUnlinkPredecessor_eq_impl`, `queueUnlinkSuccessor_eq_impl`,
  `cspaceLookupSlot_eq_impl`, all `@[csimp]`), so their compiled reset/reuse
  writes no object's fields into another's cell.  Each of these forms is
  proven equal to its specification; that it builds or reuses its own cell is
  how it is written, not a theorem, and no gate reads the generated C for it.
  `ModelIntegritySuite` checks `copyOver` in place across every pair of
  constructors by cell address, and the QEMU heap gate's owned-CNode window (a capability copied into the carved CNode and
  out of it into the root CNode, where it outlives the CNode's retire) holds
  the cells a CNode's carve-to-retire allocates and frees each to the CNode's
  carve pin.
- **The region allocator** (since `v0.37.18`, WS-UC UC5, inert): the HAL's
  `region` module serves cells from a range in an untyped's memory: a
  naturally aligned power-of-two block of at least 512 B.
  - **The map.** A range is found through a map kept outside every range, one
    byte per 512 B granule of the RAM the untypeds cover (`region::map`;
    decision D7). The byte is the log2 size of the range holding the granule,
    so no lookup reads region memory.
  - **The reservation.** The map's storage is reserved from physical RAM at
    boot, never from the kernel heap. The Lean boot lays it out
    (`Platform.Boot.RegionMapReservation`): each RAM extension's top
    `regionMapReserveBytes` (the fewest whole pages `R` with `513 · R ≥ S`)
    hold its map. Its untyped covers the rest, but on the last extension the
    root server's four pages lie between them (`untypedExtentsOf`, §6.2.20).
    `extendBootRamMap` hands the HAL each layout (`ffi_reserve_region_map`).
    The HAL checks it (`region::reservation_layout`) and halts the boot on one
    that does not fit, rather than shrinking the map. It then zeroes and
    registers the map (`region::register_reserved_map`). Every thread-memory
    decode takes `region::thread_ram_covered`, which refuses a reservation's
    pages (through `region::thread_ram_admitted`), so the map is kernel-only.
    QEMU `virt` reserves 1.5 MiB at `[0x7FE8_0000, 0x8000_0000)`, with the
    root server at `[0x7FE7_C000, 0x7FE8_0000)` below it
    (`qemuVirtRegionMap_layout`).
  - **The header.** A range's header holds its log2 size, an atomic live
    count, a bump cursor, a cell-start bitmap and a live bitmap. It is
    `24 + size / 32` bytes (`region::header_bytes`).
  - **Free and size.** A free clears its cell's live bit and decrements the
    count with atomics, without a lock, and the bytes are not reused. A cell's
    size runs to the next cell start or to the cursor.
  - **Classification.** The heap's free and size entries classify by address,
    the arena's to the heap and every other address to the region.
  - **The backstop.** Beginning a range (`Region::begin_range`) or zeroing a
    page (`admit_page_zero`, called by `apply_physical_write`) over bytes of a
    recorded range whose live count is above 0 halts. Otherwise those ranges
    are unrecorded whole.
  - **Inert.** Allocations go to a range only while a core holds an
    allocation context (`region::enter_context`, interrupts masked while it is
    held), and nothing sets one yet. So every carve still reads its heap pin.
- **In-place rewrite** (`v0.35.64`): a transition that rewrites an
  existing object of the same, bookkeeping-neutral kind uses
  `SystemState.rewriteObject` (and the typed `updateTcb` /
  `updateSchedContext` over it, whose lookup is the witnessed
  `getTcbWitnessed?` / `getSchedContextWitnessed?` — `getTcb?` carrying its
  own equation, matched on the store and erased to the value, `v0.35.65`)
  rather than `storeObject`: its body is the
  bare table insert with the admissibility proof erased, so the hot
  scheduler and IPC paths pay one insert, and the bookkeeping `storeObject`
  maintains — the index, the kind table, the ASID table — is proved
  unchanged once, of the primitive
  (`rewriteObject_preserves_objectIndexSetComplete`,
  `rewriteObject_preserves_objectTypeMetadataConsistent`,
  `rewriteObject_preserves_asidBindingsConsistent`,
  `rewriteObject_preservesFieldsOutside`).  CNodes and VSpace roots are
  refused by `KernelObjectType.rewriteNeutral`, because their contents are
  bookkeeping; a key that may hold nothing is stored, through `storeObject`
  or its pure spelling `withObjectStored`.  The migration of the raw
  `objects.insert` sites onto these primitives is tracked in
  `docs/REGISTERED_DEBT.md`.

### 8.2 Word-Boundedness Invariants

The Lean model bridges abstract `Nat` semantics to 64-bit hardware:

- **Register values**: `RegValue` holds a `UInt64` word (`RegValue.word`, since
  v0.37.21), so every register value is valid by its type; `RegValue.val` reads
  the word back as a `Nat` for the specifications.  A decode tests a bound on
  the word (`wordLtNat`) before it makes a `Nat`, and the syscall number, message
  info and capability address are decoded from the word (`@[csimp]`
  `decodeSyscallId_eq_word`, `decodeMsgInfo_eq_word`; `decodeCapPtr` reads the
  word as the address, `decodeCapPtr_readReg`), so
  a register word `≥ 2^63` costs no heap number on those paths.
- **Badges**: `Badge` holds a `UInt64` word (since v0.36.77), so every badge is
  valid by its type (`Badge.valid_of_word`) and a badge `≥ 2^63` costs no heap
  number; `Badge.ofNatMasked` reduces a `Nat` modulo `2^64`, and `Badge.val`
  reads the word back as a `Nat`.  A notification keeps its pending badge as
  the scalar fields `hasPendingBadge` and `pendingWord`, read through
  `Notification.pendingBadge : Option Badge`.
- **Access rights**: `AccessRightSet.mk` constructor is `private` (AJ2-A/M-10);
  external construction via `ofNat` (masked to 5-bit), `ofList`, `singleton`,
  `empty`, or `mk_checked` (proof-carrying). Proven valid (`ofList_valid`, T2-A/H-1).
- **IPC messages**: `IpcMessage.registers` uses `Array RegValue` (typed values).
- **CPtr resolution**: `resolveSlot` masks input to 64 bits before guard extraction.
- **CNode guard bounds**: `CNode.guardBounded` predicate (`guardValue < 2^guardWidth`)
  integrated into `CNode.wellFormed`. `resolveSlot_guardMismatch_of_not_guardBounded`
  proves resolution always fails for out-of-bounds guards (T2-J/L-NEW-4).
- **CDT access control**: `CapDerivationTree` constructor is `private`; external
  code starts from `CapDerivationTree.empty` and changes the tree only through its
  operations (T2-B/C/H-2; the index maps and their witness went with ZA5.3 part 4).
- **Frozen TLB**: `FrozenSystemState.tlb` field preserves TLB state across freeze;
  `freeze_preserves_tlb` correctness theorem (T2-D/E/F/M-NEW-1).
- **storeObject preservation**: Bundled `storeObject_preserves_allTablesInvExtK`
  theorem composing 16+ component proofs (T2-G/M-NEW-2). Uses `invExtK` kernel-level
  invariant bundle (V3-B) — eliminates separate `hSize`/`hCapGe4` threading.

### 8.3 Memory Alignment Model Gap

The abstract model uses `Memory := PAddr → UInt8` (byte-addressable). Real ARM64
hardware requires word-aligned access for register-width loads/stores:

- **Alignment predicates**: `alignedRead`/`alignedWrite` in `Machine.lean` document
  the word-alignment requirement.
- **Alignment faults**: Not modeled — the abstract `Memory` function accepts any
  address. Hardware binding (WS-T) must enforce alignment via the platform contract.
- This is a documented model gap, not a soundness issue: proofs about memory
  semantics hold for the abstract model; hardware binding adds the alignment
  constraint as an additional platform-level precondition.

### 8.4 Carve Alignment

The carve (`untypedRetypeObject`) places every carve on its own boundary by rounding the
free index up to it, as seL4's `decodeUntypedInvocation` does with
`alignUp(freeRef, objectSize)`; a misaligned free index is skipped over, never
refused (`v0.36.125`).

- **`requiresPageAlignment`** -- the kinds carved on a 4 KiB page: VSpace
  roots, frames and page tables.
- **`requiresSizeAlignment`** -- the kernel kinds and a child untyped, carved
  on a multiple of their own allocation size (a child untyped of `2^b` bytes on
  a multiple of `2^b`, as seL4's `alignUp(freeRef, 2^b)`; `b ≥ 12`, so it is on
  a page, `untypedNextChild_of_retype_ok`).
- **`allocationBasePageAligned`** / **`carveBaseAligned`** -- whether a base is
  on the carve's boundary (`base % 4096 = 0`, or `base % size = 0`).
- **`alignedCarveIndex`** -- the free index rounded up to the boundary
  (`alignUpNat (regionBase + freeIndex) (carveAlignment ty size) - regionBase`);
  the capacity check is made at it and the free index advances past it.
- **Theorems**: `carveBaseAligned_alignedCarveIndex` (the rounded index is on
  the boundary), `le_alignedCarveIndex` (it never moves backwards),
  `untypedStage_ok_aligned`, `untypedStage_ok_pageAligned` and
  `untypedStage_ok_sizeAligned` (every carve that succeeds is on its
  boundary).
- **Error code 37 is retired**: the `allocationMisaligned` variant the carve
  returned before is deleted, and its discriminant is reserved
  (`retiredDiscriminants`, §6.5.1).
- **Error code 35 is retired** (v0.37.21): `invalidCapPtr` refused a
  capability-pointer register past `2^64`; a register is a 64-bit word, so
  `decodeCapPtr` reads the word as the address and refuses nothing. The variant
  is deleted and its discriminant reserved beside 37.

Witnesses: `tests/NegativeStateSuite.lean` S5-G (a misaligned VSpace-root base
is rounded to the next page) and H16-NEG-06 (a TCB, an endpoint, a frame and a
second TCB each land on their own boundary, and a `2^14`-byte child untyped
after an endpoint lands on a multiple of `2^14`). See
`SeLe4n/Kernel/Lifecycle/Operations/ScrubAndUntyped.lean`.

### 8.5 IPC Timeout Semantics
seLe4n implements budget-driven timeout for IPC blocking operations (Z6),
extending seL4 MCS timeout semantics. When a thread's SchedContext budget
expires while blocked on send/receive/call/reply, the thread is unblocked
with the explicit `timedOut := true` TCB field set and re-enqueued in the
RunQueue.

- **`timeoutThread`** (`Timeout.lean`): Removes thread from endpoint queue
  via `endpointQueueRemove`, resets IPC state to `.ready`, sets
  `timedOut := true`, re-enqueues via `ensureRunnable`.
- **`timeoutBlockedThreads`** (`Core.lean`): Reads the exhausted
  SchedContext's one bound thread (`sc.boundThread`, a word field, as seL4's
  `sc->scTcb`) and applies the timeout step (`timeoutBlockedThreadStep`,
  which calls `timeoutThread`) to it.
- **`timeoutAwareReceive`** (`Timeout.lean`): Wrapper that detects prior
  timeout via `tcb.timedOut` field; clears the flag on detection. Returns
  `.error .endpointQueueEmpty` if `pendingMessage = none` (AH2-G, v0.27.3),
  surfacing protocol violations instead of silently returning empty messages.
- **`blockedThreadTimeoutConsistent`** invariant: Threads with
  `timeoutBudget = some scId` must reference a valid SchedContext and be
  in a blocking IPC state.

**AG8-A migration note** (v0.26.9): Prior to AG8-A, timeout was signaled via
a sentinel value `0xFFFFFFFF` in GPR x0 combined with an `ipcState = .ready`
dual-condition check. This was fragile and could collide with legitimate IPC
data. AG8-A replaced the sentinel with an explicit `timedOut : Bool` TCB field,
eliminating the collision risk entirely.

The timeout lookup is triggered in `timerTickBudget` on budget exhaustion,
reading the context's bound thread directly.  The per-context thread index
(`scThreadIndex`) that duplicated it is retired at `v0.36.98` (WS-ZA ZA5.2).

### 8.5.1 IPC Buffer Alignment
The IPC buffer has specific alignment requirements bridging the Lean model to
ARM64 hardware:

- **Lean model**: IPC buffer alignment is enforced at 1024 bytes, the
  buffer's size (`ipcBufferAlignment = 1024`, defined in `Prelude.lean` and
  consumed by `Architecture/IpcBufferValidation.lean`), as seL4's 64-bit
  `seL4_IPCBufferSizeBits = 10` requires.
- **Setting the buffer** (WS-SX SX6.6, seL4 MCS `decodeSetIPCBuffer`):
  `setIPCBufferOp` takes the buffer's frame capability as the message's extra
  capability 0 and resolves it as a slot through the caller's CSpace (no extra
  capability is `truncatedMessage`; a failed lookup is `failedLookup`).  For a
  nonzero address it derives the capability (`revocationRequired` for an
  untyped with children) and runs seL4's `checkValidIPCBuffer`: a capability
  that is not a frame, or a device frame, is `illegalState` (seL4's
  `IllegalOperation`), and an address not aligned to 1024 bytes is
  `alignmentError`.  The thread's buffer slot (slot 2, seL4's `tcbBuffer`) is
  then deleted and the derived capability inserted with a copy edge from its
  source (`threadSlotSet`, the slot write `copyThreadSpaces` makes), and the
  thread's `ipcBuffer` is written.  A zero address empties the slot.  The
  thread need not be suspended, and no VSpace is walked: every buffer read
  goes through the slot's frame capability (`IpcBufferRead.lookupIPCBuffer`),
  so the buffer is the frame the slot names wherever it is mapped.
- **Rust ABI**: The `IpcBuffer` structure (`sele4n-abi/src/ipc_buffer.rs`) is
  1024 bytes, `#[repr(C)]`, with 8-byte natural alignment.
  `sele4n_sys::tcb::tcb_set_ipc_buffer` writes the frame capability into
  `caps_or_badges[0]` and counts it in the message info; the address is
  decoded as given, and the kernel checks its alignment after the capability.
- **Page safety**: The `ipcBuffer_within_page` theorem proves that a
  1024-byte-aligned buffer of 1024 bytes never crosses a 4 KiB page (the last
  aligned offset is 3072, and 3072 + 1024 = 4096), so the buffer lies in one
  frame, as seL4 requires.  Before `v0.37.4` the alignment was 512 bytes,
  which admitted a buffer 512 bytes short of a page's end.

### 8.6 Memory Zeroing on Creation (`v0.36.125`)
Every object is made by the untyped carve (`.untypedRetype`, syscall 36,
`untypedRetypeObject` over a `CarveRequest`); WS-ZA ZA5.4 part 14 retired the
in-place retype (`.lifecycleRetype`, syscall 8, whose number stays reserved —
`SyscallId.retiredNumbers`), together with its abstract-extent scrub
(`scrubObjectMemory`, `scrubExtent`).  Memory returns to its untyped through
the retype's reset (a carve through a capability with no derivation child
starts at free index 0, once every carved object has left the store by its
final delete), and is zeroed when it is carved again:

- **`carveZeroFrame`** (`ScrubAndUntyped.lean`): a RAM frame, page table or
  VSpace root is zeroed at the page the allocator hands out — the untyped's own
  region base plus the invoked capability's free index — before any capability
  to it exists, and the zeroing write is cleaned to the Point of Unification
  (`KernelCodeWriteSite.carveScrub`).  A device frame is not written.
- **`zeroMemoryRange`** (`Machine.lean`): Primitive that zeroes a contiguous
  range of physical memory addresses.  Its compiled form
  (`zeroMemoryRangeImpl`, equal by `zeroMemoryRange_eq_impl`) returns the
  machine state unchanged when every byte of the range already reads zero.
- **`objectIdInAddressSpace`** (`ScrubAndUntyped.lean`): the carve's untyped stage
  refuses a child identifier whose extent at the largest kind (a page) ends
  past `2 ^ physicalAddressWidth`, with `addressOutOfBounds`
  (`objectIdInAddressSpace_extent`).
- **`memoryZeroed`** (`Machine.lean`): Postcondition predicate asserting all
  bytes in a range are zero.

**Every kind is carved** (`v0.36.125`).  `carveRequestOf?` accepts, with seL4's
sizes: `.frame`, `.pageTable`, `.vspaceRoot`, `.tcb`, `.endpoint`,
`.notification` and `.reply` at size `0`; `.untyped` at
`[minUntypedSizeBits, maxUntypedSizeBits] = [12, 47]`; `.cnode` at a radix in
`[minCNodeRadixBits, maxCNodeRadixBits] = [1, 42]` (`2 ^ (radix + 5)` bytes,
seL4's `seL4_SlotBits`); `.schedContext` at `[minSchedContextSizeBits = 7,
47]`.  A kernel object is placed at the free index rounded up to a multiple of
its own size, as seL4's `alignUp(freeRef, objectSize)` (§8.4), and a device untyped
backs untypeds and frames only (`deviceBackable`).  The object is built by
`CarveRequest.object`: a TCB in the carving core's domain with that core as its
affinity, no roots and priority 0 (`carvedTcb`, seL4's `createObject`), an
idle endpoint or notification, a CNode of empty slots (`carvedCNode`), a free
reply, an empty unbound scheduling context; each carries the id it is stored at
(`CarveRequest.object_embeddedIdentityMatches`).  A kernel object's capability
carries every right but `.retype` (`CarveRequest.capability_eq`).  Theorems:
`untypedRetypeObject_ok_carved`, `untypedRetypeObject_ok_kernelCapability`,
`untypedRetypeObject_ok_tcb_notQueued`, `untypedRetypeObject_ok_notification`,
`untypedRetypeObject_ok_reply`, `untypedRetypeObject_ok_schedContext`,
`untypedStage_carve_preserves_untypedRegionsDisjoint`.  Witnesses:
`tests/SyscallDispatchSuite.lean` SD-061 (`sd061_every_kind_is_carved`),
`tests/ModelIntegritySuite.lean`, `tests/OperationChainSuite.lean`
(`chain29SyscallCarve`).  The QEMU exerciser scenarios for the kernel kinds
come with finalising them on final delete (a carve repeats only after its object
is finalised); the untyped-reset plan schedules them there.

**The carve keeps the capability bundle** (`v0.36.128`).  All eight conjuncts
of `capabilityInvariantBundle` hold after a carve
(`untypedRetypeObject_preserves_capabilityInvariantBundle`,
`Capability/Invariant/Preservation/Carve.lean`).  The carve's untyped stage rewrites
the untyped's record in kind, stores the object at an id that held nothing —
every carved object holds no capability and no derivation link
(`CarveRequest.object_slotCap`, `CarveRequest.object_linkAt`), so no slot,
link or tree node moves (`storeObject_absent_preserves_capabilityBundleOffLinks`)
— and advances the invoked capability's free index in its occupied slot
(`untypedStage_preserves_capabilityInvariantBundle`).  The install of the
new capability into the empty destination and its edge under the invoked slot
(`cdtAddChild src dst .retype`) are a copy's.  A carved CNode resolves its radix
bits and no more than `maxCSpaceDepth`: a CNode request carries that bound as
an erased proof field (`CarveRequest.cnode radixBits bounded`), which the
decode builds from its radix check (`maxCNodeRadixBits_le_maxCSpaceDepth`,
radix at most 42), so no request can name a deeper CNode and the theorem takes
no hypothesis.  The `.untypedRetype` arm keeps the bundle
(`untypedRetypeFromCap_preserves_capabilityInvariantBundle`).

**Every capability names a live object, and lies below a parent naming
another** (`v0.36.129`).  The bundle's tree shape (`TreeShapeOver`,
`Model/SlotTreeShape.lean`) reads the object a capability names
(`Capability.namedObject`, seL4's `sameObjectAs` by object id: an object
capability names its object, a CNode-slot capability its CNode, a reply
capability its reply, an audit capability nothing) through a presence reader.
Two conjuncts join the slot and tree facts: `live`, every capability names an
object in the store (seL4's `valid_cap`); and `below`, a child naming another
object than its occupied parent lies, with every slot naming that object,
strictly below the parent in the tree.  Every slot write keeps both — copy,
mint, mint-reply, move, mutate, insert, delete, the local revoke (whose slots
are emptied before they are spliced, so the shape is carried over their
pre-revoke reading while they stay in the tree), the IPC transfer (whose
capabilities carry their source slots' targets), the space copy and the carve
(whose new object no slot named, by `live`).  The boot establishes them: the
linked boot's children are copies of their parents, so `below` holds, and the
checked boot refuses a configured capability naming an object it does not
install — a configured object or the boot VSpace root — as the tenth
`wellFormed` conjunct (`bootCapabilitiesNameInstalledObjects`, diagnostic
`bootCapabilityDanglingBootError`), so `live` holds
(`bootFromPlatformCheckedWithIdleThreadsFor_ok_capabilitiesLive`).

**Every capability names an object of its kind** (`v0.37.13`).  `live` gives
every `.object` capability an installed target: `capabilityInvariantBundle_objectCapsBacked`
(`SeLe4n/Kernel/Capability/Invariant/Defs.lean`) states `objectCapsBacked` (a
capability `cap` held in any slot with `cap.target = .object x` has
`st.objects[x]? ≠ none`) and derives it from the tree shape, with no further
conjunct; `capabilityInvariantBundle.namedObjectPresent` is the general form
over every target `Capability.namedObject` reads.  The bundle's sixth conjunct,
`capTargetKindBacked`, says the target of a kind-typed capability is of that
kind: a `.replyCap` names a Reply and a `.cnodeSlot` names a CNode.  It
generalises the reply-only `replyCapPointsToValidReply`, which is now its
derived reply half (`capTargetKindBacked.reply`).  Every slot write, the IPC
transfer (whose capability's target is read from its source slot, so the
transfer needs no backing premise), the space copy, the carve, the delete and
the revocation keep it; the boot establishes it through the eleventh
`wellFormed` conjunct, `bootCapabilitiesNameObjectsOfTheirKind` (diagnostic
`bootCapabilityKindBootError`), which reads each configured target's kind off
the configured store, and `bootDerivationTreeSound` carries it to the bundle.
A capability carries no kind tag, so an `.object` capability keeping its
target's kind across a step is a two-state property; it is an obligation of the
dispatch-wide capability-bundle row of `docs/REGISTERED_DEBT.md` §C.

**The untyped chains and descendants** (`v0.36.130`).  The tree shape also
reads the store's untyped records (`SystemState.getUntyped?`) and holds seL4's
`untyped_mdb` and `untyped_inc` facts:

- **(a)** the slots naming one untyped form one contiguous vertical first-child
  chain: any two lie on one descent (`chainLinear`), and a slot with one below
  it has its first child on that descent (`chainFirst`);
- **(b)** an untyped capability that is not full has no strict descendant naming
  its untyped (`notFullLeaf`);
- every capability naming memory carved from an untyped lies strictly below
  every capability to that untyped (`carvedBelow`), "carved from" being the
  transitive closure of the untyped's child list (`CarvedFrom`);
- every child an untyped records is in the store (`childLive`), and an object is
  recorded by at most one untyped (`childUnique`).

A write that keeps every object's kind keeps its untyped record
(`kindPreservingWrite`'s `post.untyped? = pre.untyped?`), and
`capabilityInvariantBundle_of_frame` takes the untyped-record frame.  A copy,
mint or IPC transfer of an untyped capability is read in a middle state where
(b) is not owed at the source (`capabilityBundleOffSource`,
`SystemState.CapTreeShapeOff`): the source may be copied only while it has no
child, as seL4's `ensureNoChildren`, and setting it full
(`untypedSourceSetFull_preserves_capabilityInvariantBundle`) restores the
bundle.  A free-index write takes the premise that the slot has no strict
descendant naming its untyped (`setCapFreeIndex_preserves_capabilityInvariantBundle`).
The carve keeps every fact: its authority was not full, so nothing below it
names the untyped (`untypedStage_authority_leaf`); the new capability's
object is recorded by the authority's untyped alone and lies below every
capability to an untyped it is carved from (`untypedStage_fresh_child`);
and a carved untyped records no child (`CarveRequest.object_untyped_children`).
A thread space copy's source names a CNode or a VSpace root, never an untyped.
The boot establishes them: the configuration names each boot untyped from one
capability at most (`untypedCapabilitiesUnique`), so from one slot
(`bootFromPlatformCheckedWithIdleThreadsFor_ok_untypedCapUnique`), and a boot
untyped is pristine (`bootFromPlatformCheckedWithIdleThreadsFor_ok_untypedsUncarved`);
the starts keep both (`startInitialThreads_untypedsSole`) and the linked tree
is acyclic, so `linkBootCapabilities_bootLinkedShape` reads all six off them.

**Finality** (`v0.36.131`, seL4's `mdb_chunked` and `isFinalCapability`).  The
tree shape holds two more facts:

- **the slots naming one object form one contiguous run of the preorder**
  (`sameObjectContiguous`, over `SlotList.Chunked`), so a second slot naming a
  capability's object exists exactly when the slot just before or just after it
  in the preorder names it;
- **a capability naming an untyped is an untyped capability** (`untypedNamed`):
  no CNode-slot or reply capability names an untyped, so an untyped's slots are
  its chain and a carve, which inserts its child right after its source, never
  splits a run.

Every slot write keeps both: an insert puts its child right after its source,
which is the end of the source's run (a copy names its source's object; a carve's
child names a fresh object, and its source is an untyped capability that is not
full, so the last of its untyped's chain), a delete removes one slot of a run, a
move renames one, and a boot root joins the end of the root chain.  The boot
establishes them: it groups its root chains by the object a capability names
(`Capability.namedObject`), not by its whole target, and its untyped check
(`untypedCapabilitiesUnique`) counts the configured capabilities naming each
boot untyped and requires the one it finds to be an untyped capability
(`bootFromPlatformCheckedWithIdleThreadsFor_ok_untypedNamed`,
`startInitialThreads_untypedNamed`).

The kernel reads finality off the slot's links (`SystemState.capIsFinal`,
`Model/CapabilityFinality.lean`): its capability is compared by object id
(`Capability.namesObjectWord`) with the capabilities in the slots its parent,
first-child, `prev` and `next` words name, word reads and comparisons only.
The specification stays "no other slot names the object"
(`SystemState.capFinalSpec`), and the two are equal under the capability bundle
(`capIsFinal_iff_capFinalSpec`, from `SystemState.capIsFinal_iff_of_shape`):
the slot after a slot is its first child, its next sibling, or a slot outside
the subtree of the parent it is the last child of, which `below` then makes name
the object; the slot before it is its parent or lies at or below its previous
sibling, which then names the object (`ForestOrder.succ_cases`,
`ForestOrder.pred_cases`, `SystemState.names_up_of_shape`).  An empty slot and
the audit-trail capability are final.  The page-table teardown of a delete or
revoke reads it before the delete (`slotPageTables`,
`cspaceDeleteTeardownAtTable`); a CNode-slot or reply capability naming a table
id counts as naming it, as seL4's `sameObjectAs` does.

**Retire on final delete** (`v0.36.132`, seL4's `cteDelete` → `finaliseCap` on
`isFinalCapability`).  A delete or revoke that destroys the **final** capability
to a frame, a page table, an address-space root or an untyped whose child list
records nothing retires that object: it leaves the child list of the untyped that
records it, then the store (`retireCarvedObject`, `CarvedObjectErase.lean`), and a
root's ASID is released with its acknowledged `.aside1` round
(`asidReleaseRound`).  Both the object and its recorder are read **before**
the slot is emptied (`slotRetireTarget`, `slotRetireRecorder`), finality by
`capIsFinal`; the recorder is found by walking the destroyed capability's
ancestors to the nearest untyped capability whose untyped records the object,
checked by membership, with a scan of the store's untypeds as the fallback
(`recorderWord`, `recorderWord_spec`).  `retireFinalObject` is the last write of
the finalising delete (`cspaceDeleteThenFinalise`), so every revoke, a run of
finalising deletes, retires too; the delete fast path admits only a delete that
retires nothing (`capabilityRetiresNothing`).  The retire does nothing when the
object table has no headroom for the erase, so it never refuses.

An untyped with a live record stays: a kernel object carved from it (a CNode, a
TCB, an endpoint) may have no capability left yet still be recorded, and the
untyped's memory must not be carved again while that object lives (the reset
refuses while the untyped's child list records an object); kernel kinds are finalised from
`v0.36.133` on (below), and the restriction is lifted once every kind is
(`docs/dev_history/planning/UNTYPED_RESET_PLAN.md` row 26).  The capability bundle is preserved
(`retireFinalObject_preserves_capabilityInvariantBundle`, through
`TreeShapeOver.retire`: no slot names the retired object, every other object
stays, and each untyped's record only shrinks), and so are the IPC, run-queue,
reschedule and teardown invariants (`retireFinalObject_preserves_ipcInvariantFull`,
`retireFinalObject_runQueueStage`, `retireFinalObject_keyFrame`,
`retireFinalObject_preserves_teardownWellFormed`), all through the retire's
touched-key frame (`finalRetireWrite.touched`).  The compiled retire erases the
object's entry, index and type rows in place (`retireCarvedObject_eq_impl`).
Since `v0.37.2` (WS-UC UC1) that includes a VSpace root: its ASID then leaves
the ASID table with its invalidation recorded (`withAsidReleased`), and its
`.aside1` round is written over an ASID-round spare
(`SystemState.shootdownAsidDescriptorSpare` and `shootdownAsidOpsSpare`, seeded
at boot; `tlbShootdownBroadcastAsid_eq`, `asidReleaseRound_eq_impl`), as a page
round is written over the page spare.  Before, the root ran the specification's
body over one shared state, so each table it erased was copied whole: 1810
heap cells per root deleted.  The allocation exerciser now reads 0 for the
root's delete and for a child untyped's.

**Quiescent passive kinds and the space-slot replace** (`v0.36.133`).  The
retire also takes an endpoint, a notification, a reply or a CNode whose final
capability is destroyed, when seL4's `finaliseCap` would have nothing to cancel
and nothing names the object outside a slot (`passiveObjectRetirable`): the
object is quiescent (`passiveObjectQuiescent`: an endpoint's two queues empty, a
notification with no waiter and no bound thread, a reply with no caller, no live
stash and no stack link, a CNode whose every slot is empty), and no service
registration, service-graph entry or interrupt handler names it.  Quiescence is
read off the object's own links alone (`v0.36.141`): under the reachable
invariants no object names a quiescent passive object by id
(`passiveObjectQuiescent.namedByNone` — a thread blocked on it, bound to it or
linked to it as its reply or stash, another reply's stack link either way, a
scheduling context's reply-stack head), each reference answered on the object's
own side by the reciprocity part 27 proved.  A reply is retired only while no
receiver has it stashed: its record names its last stasher (`stasherCode`,
seL4's `replyTCB`), and the retire re-checks that thread
(`SystemState.replyStashedAt`), one field and one thread.  It
leaves the store first (`retirePassiveObject`), then its recorder's child list,
through the same `retireRecordedObject` as a carved object.  **A kernel object
that is not quiescent, or is named outside a slot, still outlives its last
capability** (an endpoint's service registration excepted since `v0.36.155`:
the final delete drops it first, `releaseFinalRegistration`), as every kernel object did before `v0.36.133`, and stays recorded
by its untyped: an endpoint or notification with waiters or a bound thread
until `v0.36.134` (row 23 of `docs/dev_history/planning/UNTYPED_RESET_PLAN.md`, below), a TCB or scheduling context
until row 24, a busy reply or a scheduling context with a reply stack until
row 25, and a CNode holding capabilities until row 26 (the zombie loop).  The
service-registry, service-graph and interrupt-handler checks walk their tables
once per final delete of a passive kind (`docs/REGISTERED_DEBT.md`, plan row
30).

The space-slot replace of `copyThreadSpaces` (seL4's `invokeTCB_ThreadControl`,
which runs `cteDelete` on the TCB's CTable and VTable slots) retires what each
slot's old capability took with it: each slot is set by `threadSlotSet`, the
copy then `retireFinalObject`, its target and recorder read before the copy.
The retire runs after the copy because the copy names its source's object, not
the retired one, and the retire writes no slot and no thread.  The capability
bundle, the IPC invariant, the run-queue stage and the reschedule key frame are
preserved by each set (`threadSlotSet_preserves_capabilityInvariantBundle`,
`threadSlotSet_preserves_ipcInvariantFull`, `threadSlotSet_runQueueStage`,
`threadSlotSet_keyFrame`), and the space change is invisible to an observer
the thread, the objects its CSpace and VSpace slots name, and the untypeds recording
them are hidden from (`copyThreadSpaces_preserves_projection`, through
`retireFinalObject_preserves_projection`).  The arm now takes the executing
core, for the retire of a root and its acknowledged ASID round, and is a
cross-core inventory entry that writes no core
(`copyThreadSpaces_crossCoreNonInterference`, through
`copyThreadSpaces_confinedToCores`), delegation-backed by
`syscallDelegates_tcbSetSpace`.

The retire keeps the reachable IPC state (`retireFinalObject_preserves_ipcReachable`):
it keeps every thread and scheduling context, and erases no notification a
blocked thread names and no reply a donation chain reads, so no priority boost
or reply link survives a retired object.  A delete whose capability names no
page table and records no page retires without building the slot's address or
the teardown lists (`cspaceDeleteTeardownAt_of_nothing`), so each passive
kind's delete allocates nothing (`endpoint-delete`, `notification-delete`,
`reply-delete`, `cnode-delete` read 0; their carves read the object's own
cells, 11, 11, 12 and 29 — an endpoint's and a notification's 9 until
`v0.36.134`, when the carve began rebuilding the shared constant each is built
from, below).

**Endpoint and notification finalisation** (`v0.36.134`).  Before the retire,
the finalising delete runs seL4's `finaliseCap` on an endpoint or a
notification whose final capability it destroyed (`finaliseFinalObject`,
`SeLe4n/Kernel/IPC/Operations/CancelAll.lean`): an endpoint's waiters are all
cancelled (`cancelAllIpc`, seL4's `cancelAllIPC`), and a notification is
unbound from its bound thread and then its waiters are cancelled
(`unbindMaybeNotification`, `cancelAllSignals`).  `retireFinalisedObject` —
the finalisation, then `retireFinalObject` — is the last write of the
finalising delete and of the compiled teardowns, so every revoke finalises
through its deletes.  Nothing is finalised for an object a service
registration or an interrupt handler still names, since seL4 would hold a
capability there and the slot's would not be final.

Each walk takes its queue's head, one waiter at a time, through the links
held in the threads themselves, and builds nothing: an endpoint's head is
popped in place as a rendezvous pops it (`storePopHead`, equal to the
specification's `endpointQueuePopHead` by `popHead_inPlace`), a
notification's head leaves its queue as a cancelled thread leaves it
(`cancelIpcBlocking`'s notification arm), and the unbind rewrites both sides
where they stand (`storeUnbindNotification`).  Every check precedes the step's
writes: the waiter is active and runs on no core (`cancelledWaiterWakeable`);
at an endpoint it holds no timeout budget and every write of the pop stays in
its slot (`endpointWaiterCancellable`); at a notification it is no reserved
thread, is blocked on that notification and is linked into no endpoint queue
(`notificationWaiterCancellable`).  A refused step ends the walk, and the
object, then not quiescent, is kept by the retire; the walk's fuel is the
object table's size.  A cancelled waiter becomes `.ready` with no pending
message or stashed reply, set to restart (`ThreadState.Restart`, its saved PC
moved to its restart PC, `TCB.restartPc`), and is woken on its own core
(`determineTargetCore`, `enqueueRunnableOnCore`), so it reissues its system
call, as seL4's `cancelAllIPC` restarts it (`restart_thread_if_no_fault`).

The finalisation keeps the IPC bundle, given that a lent context heads its
lender's reply stack (`finaliseFinalObject_preserves_ipcInvariantFull`,
each step by `storeEndpointWaiterCancelled_preserves_ipcInvariantFull`,
`notificationWaiterCancel_preserves_ipcInvariantFull` and
`storeUnbindNotification_preserves_ipcInvariantFull`), the reachable IPC state
— `notificationWaiterConsistent`, the reply-waiter links and the donation
chain included (`finaliseFinalObject_preserves_ipcReachable`, over the step
invariant `finaliseStepInvariant`) — run-queue coupling
(`finaliseFinalObject_runQueueEntryStage`, since `v0.36.135`), reschedule coverage
(`finaliseFinalObject_stepCovers`), and teardown well-formedness and the
capability bundle through its write frame (`finaliseFinalObject_frame`: it
writes threads, endpoints, notifications and, since `v0.36.135`, scheduling
contexts only, each keeping its kind and slots).  It is invisible to an observer the object, each thread waiting on it
and its bound thread are hidden from (`finaliseFinalObject_preserves_projection`).
Because a cancelled waiter is woken on its own core, `.cspaceDelete` and
`.cspaceRevoke` write remote cores: both are cross-core remote writers (the
delete writing no core when its capability names nothing) and declare a
scheduler footprint of every core's run lock, and since `v0.36.135` every
core's replenish lock (`schedLockSet_capabilityDestroyOnCore`), proven to cover their writes
(`schedLockSet_cspaceDeleteSlotFinalising_coversWrites`,
`schedLockSet_cspaceRevokeCdtFinalising_coversWrites`).  Both core sets
over-approximate the cancelled waiters' home cores, and an endpoint that a
reply-blocked caller still names is kept (`docs/REGISTERED_DEBT.md`).  The
busy-endpoint, waiting-notification and bound-notification deletes
allocate nothing (`busy-endpoint-delete`, `busy-notification-delete`,
`bound-notification-delete` read 0): an endpoint's step writes each cell in its
slot, and a notification's is compiled as its in-place writes
(`storeNotificationBlockedCancelled`, equal to the specification's
`cancelIpcBlocking` step by `cancelIpcBlocking_notification_inPlace`,
substituted by `cancelNotificationQueue_eq_impl`).  So does the receive, wait
or bind that made each object busy (`receive-on-carved`, `wait-on-carved`,
`bind-carved-notification` read 0): a carved endpoint or notification is built
from constant fields, which the compiler holds as one shared static value, so
the carve now gives it its own cells (`CarveRequest.object_eq_impl`, through
`KernelObject.unshareFresh`), and each carve reads 11.

**Thread and scheduling-context finalisation** (`v0.36.135`).  On the final
capability to a thread, `finaliseFinalObject` runs `finaliseThread`, seL4's
`finaliseCap`: the thread is unbound from its notification
(`unbindNotification`), suspended (`suspend` → `cancelIPC`: a thread waiting
on a notification leaves its queue wherever it waits there, as
`cancelIpcBlocking` makes it leave, written in place
(`storeNotificationBlockedCancelled`, `cancelIpcBlocking_notification_inPlace`);
a thread blocked receiving, sending or calling on an endpoint is removed from
wherever it waits in that endpoint's queue (`blockedCancelIPC`,
`storeEndpointBlockedCancelled`: the removal `storeQueueRemove`, equal to the
specification's `endpointQueueRemoveDual` by `queueRemove_inPlace`) and ended
`.ready` with no message or stash; neither is woken, since it is being
destroyed; then the thread is taken off whichever core holds it —
the run queue it waits on, or the current slot of the core running it — and
marked `.Inactive`, `finaliseThreadSuspend`; every dequeue clears the removed
thread's own run links with its core code, `TCB.detachRun`, so a thread
suspended earlier off a shared queue is quiescent too), released by every core
(`Arch_prepareThreadDelete`'s `fpuThreadDelete`: no core's FP/SIMD owner and no
core's resident names it, `finaliseThreadReleaseCores`), and unbound from the
scheduling context it owns (`unbindFromSC`, the reservation arm
`cancelDonationArmOnCore`), then the destroy cleanup `lifecyclePreRetypeCleanup`
runs on it.  seL4's `finaliseCap` runs the context unbind before the suspend;
here it runs after, because its guard asks that no core holds the thread, and
the whole finalisation is one kernel step, so the order is not observable.  A
running thread is finalised like any other, the executing thread deleting its
own last capability included, as seL4 suspends it and reschedules: the
deschedule empties the core's current slot and raises its reschedule flag, so
the executing core chooses a successor before the syscall returns
(`scheduleLocalSuccessorFrom`) and a remote core takes the reschedule
interrupt the flag raises (`dispatchVacatedCore`); a core with nothing to run
resumes its idle loop.  A thread that makes a syscall holds its CSpace root
in a space slot, so until part 26 finalises the space slots a self-delete is
still refused by the space-slot clause below; the finalise itself takes a
current thread, the executing core's or another's, as it takes any other.  A
destroyed caller's return frame is written nowhere
(`stageCallerReturnFor_destroyed`): it has no TCB and is current on no core.
A remote core is stalled synchronously, as seL4's `remoteTCBStall` stalls it:
after its commit and its `.reschedule` SGIs, the syscall entry checks every
other core against the committed state's current slots
(`Concurrency.stallChangedCores`, `stallChangedCores_eq`), and a core whose
current thread the commit took away is made to leave it before the syscall
returns.  The HAL (`remote_stall.rs`, `ffi_stall_if_changed`) asks that core to
reschedule before its next return to EL0 and, if it is at EL0 now, pokes it
and waits, bounded, until its exception entry has cleared its user flag; every
handler clears that flag first, before anything that can block, and `trap.S`
passes every return through an exit gate that refuses a return to EL0 while a
request stands (a build-time scanner holds every `restore_context` to it).  The
request and the user flag are a store-buffering pair, so either the initiator
waits or the gate refuses.  A target spinning on the kernel-entry lock is not
at user and is not waited on, so two cores taking each other's threads cannot
deadlock.  So a deleted or suspended thread executes no user instruction once
its delete or suspend has returned; the retire, for its part, admits a thread
only once no core's current slot names it (`threadRetirable_currentNowhere`).
The QEMU exercisers drive the protocol between the boot core and each
secondary (`remote-stall`).  On the final capability to a scheduling context,
`finaliseSchedContext` unbinds its thread (`schedContext_unbindAllTCBs`, the
same reservation arm), then runs the cleanup.  The whole admission is read on
the pre-state before any write (`threadFinaliseAdmitted`,
`schedContextFinaliseAdmitted`) and each step re-reads its guard.  A thread
blocked on a reply or holding a reply link, a receive stash or a reply-waiter
link (each names a reply object, the busy reply's removal, part 25), a donated
binding and occupied space slots (part 26) are refused; the timeout-budget
check refuses no reachable thread (`timeoutBudget_isNone_of_ipcReachable`), and
a message delivered to the thread and not yet read is dropped by the suspend's
mark (`finalisedSuspendMark`), as the suspend syscall's `clearPendingState`
drops it.  A scheduling context's refusals are narrowed by part 25 below.  A
refused object is not finalised and the retire keeps it
(`docs/REGISTERED_DEBT.md`).  A finalised thread has no cleanup step: the
retire reads what the finalisation left off the thread's own links
(`threadRetirable`: quiescent and held by no core), and under
the reachable invariants and the scheduling-context binding pair no object names
such a thread (`threadRetirable.namedByNone` — a queue, run-queue or
reply-waiter neighbour, a queue end, a notification binding, a reply caller, a
donation owner or a bound context; since `v0.36.141`).  A finalised
scheduling context is retired on its own links (`schedContextRetirable`, since
`v0.36.142`): bound to no thread, lent from none and heading no reply stack, the
links seL4's `finaliseCap` clears a context through (`scTCB`, `scReply`), with no
walk of the object table or the replenishment queues.  What makes those links
the whole truth is carried along the whole delete chain
(`schedContextLinkInvariant`: no thread holds a timeout budget, the binding pair,
and every queued context bound and queued on its holder's home core), kept by
every finalise step, the slot delete, the page teardown, a thread slot's set and
the retire, and carried by the finalising delete (`finalisingDeleteBundle`) and
the capability dispatch's pack (`schedContextLinks`); the reachable state
(`ipcReachable`) rides the same chain with it (`reachableDeleteBundle`, kept by
the slot delete and teardown, the finalising delete, the revocation and zombie
loops and the set-space copy); on such a state no object
names an admitted context (`schedContextRetirable.tcbNamesNone`,
`schedContextRetirable.namedByNone`) and no core queues it
(`schedContextRetirable.replenishQueuedNowhere`).  On a finalised
scheduling context the cleanup is proven to be the identity
(`finaliseSchedContextCleanup_eq`), so its compiled form is dropped
(`@[csimp]`).  The finalisation keeps the IPC,
reachable-state, reply-waiter, donation, run-queue (`RunQueueEntryStage`) and
reschedule bundles over the new steps, and it is invisible to an observer the
thread or context and every object it touches are hidden from
(`finaliseThread_hidden`, `finaliseSchedContext_hidden`).  Because the
reservation unbind purges the context's replenishment on its home core,
`schedLockSet_capabilityDestroyOnCore` names every core's replenish lock as well
(`schedLockSet_capabilityDestroyOnCore_coversWrites`).  The deletes allocate
nothing (`inactive-tcb-delete`, `bound-tcb-delete`,
`bound-sched-context-delete`, `unbound-tcb-delete`, `suspended-tcb-delete`,
`queued-tcb-delete` read 0; the suspended one was taken off a run queue it
shared before its delete, and its id is carved again): every step writes
the objects' cells in place, the per-core held tests compile to structural
recursions, and the scheduling-context unbind compiles to
`cancelBoundDonationPerform`, which reads the thread's old key before its first
write.  A thread's carve reads 14 and a scheduling context's 13.

**Busy reply and scheduling-context finalisation** (`v0.36.136`).  On the final
capability to a reply, `finaliseFinalObject` runs `finaliseReply`, seL4 MCS's
`finaliseCap` on a reply.  A reply a caller waits on is removed as
`reply_remove`'s non-head branch removes it: the caller's blocked call is
cancelled through `cancelIpcBlocking`'s reply arm (the reply leaves its stack,
the caller is restored with its cancellation frame, both reply links are
cleared and the caller leaves its server's reply-waiter queue, so no waiter
names a server through a destroyed reply), the priority boost the caller lent
its server is reverted (`finaliseReplyRevert`), and the caller is made
`.Inactive` through the thread finalise's suspend, not woken.  A core's FP/SIMD
or resident hold on the caller stays, as seL4 keeps a lazily saved context
across `setThreadState Inactive`.  A reply a blocked receiver has stashed is
unlinked from it, seL4's `reply_unlink` (`finaliseReplyUnstash`): the stasher,
read off the reply's own record (`Reply.stasherCode`, seL4 MCS's `replyTCB`)
and checked again, has its stash cleared in its slot and keeps waiting.  Every
stash writes that record (`recordReplyStasher`) and every reader re-checks the
thread it names (`SystemState.replyStashedAt`), so the receive's admission and
the retype's stash check read one field too; `pendingReceiveReplyWellFormed`'s
record clause makes the answer the table scan's
(`replyStashedAt_eq_replyIsStashed`).  `replyCallerFinalisable` reads the
whole admission on the pre-state: the reply heads no context's reply stack, and
its caller is no reserved or idle thread, is on no run queue, is blocked on
this reply, is linked into no endpoint queue and has no timeout budget.  A reply
heading a context's reply stack is popped first, as `reply_remove`'s head branch
does it (`reply_pop`): the context goes back to the caller with its
replenishments on the caller's core, the thread it is taken from leaves its core,
and the reply is unheaded (`finaliseReplyCancel`, `cancelIpcBlockingReclaimed`).
Since `v0.36.199` the returned context is settled on the caller as
`schedContext_resume` settles it (`settleReturnedContext`): its refill is
checked and it is postponed onto the release queue when not yet due.
Whether the pop commits is decided on the pre-state, before any write
(`replyHeadPopCommits`, which reads the donated return's own check
`donatedReturnCommits`); it refuses a caller that holds a binding of its own,
which no reachable state gives, since a lender holds none (`donationOwnerValid`).
The projection keeps the descheduled holder hidden from the donation's own flow
fact (`donationOwnerFlowsToHolder`, a premise `finaliseReply_hidden` now
carries).  For a reply heading no stack, that the caller lends to no one is not
read: a lent context heads its lender's own
reply stack (`lentContextHeadsLenderFrame`), the caller's top reply is this
one, and this reply heads no stack (`replyCaller_lendsNone`).  The delete
carries that fact as a pre-state premise of the dispatch
(`capabilityDispatchQuiescence.lentContextsHeadedByLender`), and every step of
the delete and revoke loop keeps it (`finaliseLoanBundle`,
`cspaceDeleteSlotFinalising_preserves_finaliseLoanBundle`), so the admission
walks no table.  A scheduling context's finalise now runs, in `finaliseCap`'s order,
`finaliseSchedContextDeschedule` (a ready holder leaves its run queue or the
core running it, seL4's `schedContext_unbindTCB` → `tcbSchedDequeue`; the core
reschedules), the unbind (`schedContext_unbindAllTCBs`, a context held as its
own or on loan), and `schedContextUnbindReply` (`schedContext_unbindReply`, `SchedContext/ReplyLink.lean`, shared with SchedContext_Unbind since `v0.37.36`:
the stack head's upward link and the context's head are cleared, the frames
below keep their callers).  The old head is then a *contextless stack top*: no
`next`, while the frame below still links up to it.  Its later removal cuts it
from that frame, as `reply_remove`'s `if (prev_ptr) prev->replyNext = 0` does
(`severReplyFrameBelowStores`, the fourth arm of `spliceReplyFrameOut`, mirrored
on the frozen surface and in the in-place splice, whose cut and frame-above
splice write each link in its slot: `severReplyFrameBelowStoresInPlace`,
`spliceReplyFrameStoresInPlace`), so the removed reply is named
by no other object and is retired, and the frame below becomes the new top.  The
footprints declare the frame below on that arm too (`replyFrameBelow?` is the
frame's `prev` unless it heads a stack).  A context records no donor beyond its
holder's binding, so a thread's delete writes no context on a lender's behalf and
the admission scans no other object for one.  The yield link is kept at both ends, seL4-MCS's
`tcbYieldTo` and `scYieldFrom` (`TCB.yieldToCode`, `SchedContext.yieldFromCode`,
code 0 for none, `n+1` for object `n`), and the two always name each other
(`SystemState.yieldLinksAgree`, the proof-layer bundle's 21st conjunct, carried
by every kernel entry's stage, every frame and the boot).  A context's finalise
completes the yield it records (`completeYieldFrom`, seL4's
`if (sc->scYieldFrom) schedContext_completeYieldTo(sc->scYieldFrom)`): the
yielder is handed the context's consumed time (`setConsumed`, the consumed word
into its first message register with a one-register message info) and both ends
are cleared.  seL4 writes the consumed time to `ksCurThread`, which on a final
delete is the deleter, clobbering the deleter's own reply; seLe4n writes it to
the yielder, a deliberate correction.  A thread's suspend, live and frozen,
ends by cancelling its own yield (`cancelYieldTo`, seL4's
`schedContext_cancelYieldTo`), and its final delete does the same inside its
suspend step; the final delete's context unbind then completes the yield
recorded by the context the thread held on entry (`completeHeldYield`,
seL4-MCS's `unbindFromSC`: `unbindTCB`, then `schedContext_completeYieldTo`).
The TCB's pre-retype cleanup takes the same two steps at the same two
positions, and a retyped thread or context carries no link (`retypeTargetDetached.tcbYieldUnlinked`,
`schedContextRecordReleased`).  Where they differ, the finalise follows seL4
rather than the live unbind syscall: that syscall leaves its thread queued at
its legacy priority, the finalise dequeues it.  A caller blocked on its reply
is blocked on the reply object, so an endpoint only a reply-blocked caller
names is no longer kept by the retire's names-by-id check.  A thread's own
final delete now handles its replies too, as seL4-MCS's `finaliseCap` does.  A
thread blocked on a reply is admitted when the reply cancel admits it
(`replyCallerCancelAdmitted`), and its cancel is seL4's `reply_remove_tcb`
(`finaliseReplyCallerCancel`, since `v0.36.203`): its frame is cut off the stack
(`cutCancelledCallerHead`, the cut the suspend makes), a head frame letting go
of its context, which stays with the thread that holds it, and nothing is
handed back (`finaliseCutReplyCaller`).  A thread's own context, bound or on
loan, is unbound and goes back to no one (`schedContext_unbindTCB`).  Every
caller waiting on the thread is left blocked on its reply with no server
recorded (`finaliseThreadOrphanWaiters`, a walk bounded by the thread's own
`replyWaitersCount` that refuses no waiter, `orphanReplyWaiters_endsAll`),
because seL4 records no server for a caller: the reply still names it, and any
holder of the reply capability may answer it.  The reply legs answer such a
caller as `doReplyTransfer` does, the reply leg and then the pop at the answered
frame, with no chain walk; the model keeps its `some expected` replier check
where a server is recorded, a confused-deputy hardening that seL4 does not have.
A context that heads a stack no thread holds is popped as `reply_pop` pops it
(`popUnheldReplyHead`): to the answered caller, settled on its home core, when
the caller holds no context, and otherwise only the head comes off the context,
which is bound to no one (`severUnheldSchedContext`).  Where the answered
reply object heads a context no thread holds, both spines write in place: the
reply (`performReplyUnheldDelivered`, `replyTransferChecked_unheld_inPlace`)
and the reply-receive, which then blocks the replier on its endpoint
(`performReplyRecvArmDelivered`, `replyRecvOnCore_arm_delivered`, the
receive's checks read on the pre-state and carried across the reply leg and the
pop by `popUnheldSettled_receiveGuard`), so `orphan-root-answers-server` and
`orphan-reply-recv` read 0.  A reply to a caller recording no server whose
reply object is linked to nothing (the state a donated unbind leaves once the
server is finalised) writes in place on every shape: the plain reply
(`performReplyUnlinkedDelivered`), a faulted caller's answer
(`performFaultReplyUnlinkedAnswer`, `performFaultReplyUnlinkedAnswerLong`), a
long message and a capability transfer (`performReplyUnlinkedCapsDelivered`,
`performReplyUnlinkedCapsDeliveredLong`), each proven the specification's
through one derivation of the dispatch (`replyDispatch_unlinked_inPlace`), so
`donated-unbind-root-replies`, `unlinked-long-root-replies`,
`unlinked-reply-installs-cap`, `unlinked-cap-fault-delivered` and
`unlinked-fault-root-replies` read 0, as does the long fault reply
(`unlinked-fault-root-replies-long`).  The reply-receive on such a reply object
writes in place on the same shapes, the receive leg blocking the replier
(`performReplyRecvArmDelivered`, `performReplyRecvArmFaultAnswer`,
`performReplyRecvArmCapsDelivered` and their long forms), each proven the
specification's through one composite
(`replyRecvAnsweringOnCore_unlinked_inPlace`, the receive's checks carried
across the reply leg by `storeReplyLeg_receiveGuard`), so `unlinked-reply-recv`,
`unlinked-reply-recv-installs-cap`, `unlinked-long-reply-recv`,
`unlinked-long-reply-recv-installs-cap`, `unlinked-fault-root-reply-recv` and
`unlinked-fault-root-reply-recv-long` read 0.  Since WS-SX SX25 (`v0.37.54`,
D48) the blocking reply-receive is one composed path over every reply arm: the
arm is read once on the pre-state (`replyRecvBlockArmCode`: no pop, donated,
held, unheld, unlinked), each answer and length has one arm-generic performer
(`performReplyRecvArm{Delivered,CapsDelivered,FaultAnswer}` and their long
forms), and one equality joins them to the specification
(`replyRecvAnsweringOnCore_arm_inPlace`, casing over each arm's leg equality),
the receive's checks carried across each arm's leg and pop by one guard family
(`ReplyRecvLegGuards.lean`).  The held arm (the answered caller holding a
context of its own, the replier keeping the loaned one) blocks in place on
every shape: its guard admits a replier the pop leaves `.bound`, which owns the
context or pops the stack's last frame (`replyIsStackBottom`), so
`held-reply-recv`, `held-reply-recv-long`, `held-reply-recv-installs-cap`,
`held-long-reply-recv-installs-cap`, `held-fault-root-reply-recv` and
`held-fault-root-reply-recv-long` read 0.  When the receive leg instead meets a
sender already queued, the reply-receive takes it in place over the same arms
through one composed take (WS-SX SX26, `ReplyRecvTakeComposed.lean`): the arm is
read once on the pre-state (`replyRecvTakeArmCode`), the take's checks are
carried across each arm's leg and pop (`storeReplyRendezvous_takeGuard`,
`storeReplyLeg_takeGuard`, `popUnheldSettled_takeGuard`, the donated and held
pops' carries) and the context return, and one equality joins the take to the
specification for every answer and length (`replyRecvAnsweringOnCore_arm_take`,
`performReplyRecvArm{Take,TakeCaps,FaultTake}Delivered` and their long forms).
The unheld and unlinked takes read 0 at one and 120 words, inert and installing
(`orphan-reply-recv-takes`, `orphan-long-reply-recv-takes`,
`unlinked-reply-recv-takes`, `unlinked-long-reply-recv-takes` and their
installing forms), the held arm's four takes read 0 (`held-take-reply-recv`,
`held-take-reply-recv-long`, `held-take-reply-recv-installs-cap`,
`held-take-long-reply-recv-installs-cap`), and the fault answer's take reads 0
on the rendezvous arm at 120 words and on the held and unlinked arms at one and
120 words.  When the receive leg meets a caller queued by a capability-free
`Call`, the reply-receive takes it in place over the same arms through one
composed Call take (WS-SX SX27, `ReplyRecvCallTakeComposed.lean`), as
seL4-MCS's `receiveIPC` does with `reply_push (canDonate)`: the arm is read
once on the pre-state (`replyRecvCallTakeArmCode`, reading each arm's leg
guard and its Call-take guard `ReplyRecvArm.callGuard`), the caller's context
is lent to a server holding none (`callLend`; on the held arm, whose server
keeps its own context, the take lends nothing), and one equality joins the
Call take to the specification for every answer and length
(`replyRecvAnsweringOnCore_arm_callTake`,
`performReplyRecvArmCall{Take,TakeCaps,FaultTake}Delivered` and their long
forms).  With it every one of the 90 reply-receive shapes (five reply arms,
three receive legs, three answers, two lengths) is in place.  The rendezvous
and unlinked arms' Call takes read 0 at 120 words, granting a capability and
both (the `queued-caller-*` scenarios answer a partner whose `Call` lent
nothing, so their reply leg runs the rendezvous arm; `queued-caller-long-reply-recv`, `queued-caller-reply-recv-installs-cap`,
`queued-caller-long-reply-recv-installs-cap`,
`unlinked-long-reply-recv-takes-call`,
`unlinked-reply-recv-takes-call-installs-cap`,
`unlinked-long-reply-recv-takes-call-installs-cap`).  A server bound to its own
scheduling context and to no notification takes the queued `Call` in place on
the rendezvous, unheld and unlinked arms lending nothing, as seL4-MCS's
`reply_push` lends only to a server holding none (WS-SX SX28: the own-context
guard `ReplyRecvArm.CallAdmitsOwn`, codes 6 to 8 of `replyRecvCallTakeArmCode`,
under the same equality); the donated arm never meets one, its pop unbinding
the server's lent context (`ReplyRecvArm.donated_serverBound_head`), and a
server bound to a notification as well stays on the specification's path.
`own-context-reply-recv-takes-call` reads 0.  Each leg of the reply-receive
path checks on its entry state before it writes, and then writes without
refusing (WS-SX SX29): the reply (`endpointReplyOnCoreChecked`), the splice
(`cutReplyFrameOutOrSelfChecked`), the pop (`replyRecvPopDonationChecked`),
the receive's three steps (`cleanupPreReceiveDonationMigratedChecked`,
`applyReceiveRendezvousHandoffChecked`,
`endpointReceiveDualWithCapsOnCoreChecked`) and the receive body
(`endpointReceiveDualOnCoreChecked`, taking a plain sender, a call sender and
a blocking receiver in place, and running the specification where its check
fails), each under an unconditional `@[csimp]` equality to its specification.
The answer's commutation toolkit is SX30, its rest and the answer-first
equality SX31, and the caller's answer in the reply step SX32; the refusals in seL4's order, a
refused reply's receive still running and a refused receive keeping the reply,
are SX33.  Since `v0.37.65` (SX36, D63) a refused receive capability keeps
the reply too: the receive capability is resolved on the state the reply
left, as seL4's `handleRecv` resolves it, and a bad one answers the caller
before its fault.  SchedContext_Bind binds a context heading a reply stack, as seL4's
`decodeSchedContext_Bind` does, under the static form of decision D25 (D27):
the checked dispatch admits it only where the context's label flows to the
bound thread (`schedContextBindLabelGate`, refusing `flowDenied` before the
bind reads or writes anything else), so with every lender on the stack flowing
to the context's label (`contextLendersLabelsEqual`) every lender flows to the thread
the reply later takes the context back from.  Since `v0.37.36` the bind also
binds a thread whose reply frame is on a live stack (a lender), as seL4 does:
reply_pop takes seL4's held arm where its recipient already holds a context
(`keepDonatedSchedContext`, in place as `keepDonatedSchedContextInPlace` at
every pop site: the head popped, the context kept by its holder, a `.bound`
holder kept bound), and `donationOwnerValid`'s owner clause reads "not
donated" where it read `.unbound`, so a bound lender is an admissible owner.
A reply deleted later is `reply_remove`: at a head that pop, on either arm,
elsewhere the sever of the stack.  A context whose holder is blocked sending or calling is finalised
seL4's way: the holder is unbound and keeps waiting, its IPC unended, as
`schedContext_unbindTCB` leaves it — `v0.36.136` retired `passiveServerIdle`,
the IPC conjunct that forbade an unbound sender or caller, rather than restating
it, since seL4 states no such invariant.  The IPC bundle, the reachable
state (reply waiters, PIP, donation chain), the run-queue entry stage,
reschedule coverage, the reply-stack write census
(`schedContextUnbindReply_preserves_donationChainWellFormed`) and the
projection (`finaliseReply_hidden`, `finaliseSchedContextDeschedule_hidden`)
are kept over the new steps (`finaliseReply_closed`,
`finaliseSchedContextDeschedule_closed`).  Neither delete allocates: the busy
reply's finalise is compiled in place (`finaliseReply_eq_impl`, an `@[csimp]`
form that reads the caller's codes before any write and stores the splice, the
consumed reply and the caller's cleared link in their slots), so
`busy-reply-delete` and `stashed-reply-delete` read 0.  The thread deletes the
image runs keep their pins.  Since `v0.36.203` a third and a fourth thread let
the root task issue the deletes that stop the threads they are about: a head
reply's (`head-reply-delete`), a server's with a caller waiting
(`waited-server-delete`) and a holder's under a two-frame stack
(`orphan-holder-delete`), each reading 0, and the suite witnesses them too.

**The zombie loop and the thread's space-slot deletes** (`v0.36.139`).  A final
delete of a capability whose object still holds capabilities empties that
object first, as seL4's `finaliseSlot` loop does.  Since `v0.37.116` (WS-SX
SX53.3 part 2) the delete, every revoke child and set-space's delete of an old
root run as one tail-recursive loop, `deleteLoopK` (`Capability/FrameFinalise.lean`),
whose exits (finished, stopped at a preemption point, stuck) are continuations;
the delete syscall (`cspaceDeleteSlotZombie`) and the revoke
(`cspaceRevokePerformAt`) are the loop at fixed exits (`deleteLoop`,
`deleteLoopK_eq`).  A delete that finalises and retires nothing keeps the
in-place fast path.  Otherwise the loop runs passes, each starting again from
the slot (`zombieSlotClass`): a pass finalises a thread it stands on that is
not yet finalised (`finaliseFinalObject`, seL4's `finaliseCap`), deletes the
object's next slot through the finalising delete when that slot is a leaf and
looks at the object again, and goes down when the slot's capability names an
object that still holds capabilities.  A pass ends when the object it stands on
holds none, or with a thread the finalisation refuses deleted from the slot it
stands on.  The way down is bounded by one more than the store holds
(`zombieDepth`), and the bound never binds on a state the capability bundle
holds in (`deleteLoopK_depth_never_binds`): a pass goes down only through a
final capability, so the slot naming each object it reaches is the one it came
through and it visits no object twice (`zombiePath_fresh`).  The slot keeps its
capability while the passes run, as seL4's Zombie does, and nothing is carried
from one pass to the next, so the preemption point sits between units; the slot
is deleted last.  **The bound:** a unit is one write step (a revoke child's
plain delete, a leaf's delete, a finalisation or a slot's final delete); the
loop counts them from 0 at each call and stops, its writes committed, after 100
units or when the next unit could overrun the per-syscall ledger
(`deletePreemptAfter`), unless that unit reached the goal (a revoke's source
has no child, a delete's slot is empty), as seL4 checks for preemption only
while work remains (`deletePreemptionExit`); the arm answers the internal code
`preempted`, the seam answers `.restarts`, and the thread re-issues the
syscall.  The loop's exits push a code onto the state's report word and the arm
pops it (`deleteExitReported`, `deleteRunOfReport`, joined to the loop at fixed
exits by `@[csimp]`), so no exit builds a result on the heap.  No fuel bounds the
loop: every move runs a unit or goes to a lower phase.  **Progress:** every
unit only empties slots (`deleteLoop_slotsShrink`, each step a
`FinalisingDeleteChain`, which gains a `finalise` step), and a run that spends
a unit lowers the pair of occupied capability slots and unfinalised threads
(`deleteMeasureLt`, well-founded; `deleteLoopK_progress`,
`Capability/Invariant/Preservation/DeleteProgress.lean`), so a preempted run is
below its start (`zombieDeleteRunR_preempted_lower`,
`cspaceRevokeRunR_preempted_lower`) and restarts end.  On every state the
capability bundle holds in the loop never takes its stuck exit
(`deleteLoopK_legal`), so the delete always deletes the slot and the revoke
always ends with the source childless (`cspaceRevokeCdtFinalising_ok_childless`).  **The order:** a CNode
carries occupancy links (`SlotOccupancy`: `CNode.occ`, `occHead`, `occ_agree`),
so the next slot is read off the head rather than scanned for, and the loop
deletes a CNode's slots most recently filled first.  seL4 goes from the
highest slot index down.  Adam decided for list order on the ZA5.4 thread
(card, 2026-10-25); the choice lives in one function, `zombieNextSlot`.  A
thread's slots go CSpace root first, then VSpace root.  `threadFinaliseAdmitted`
no longer asks that the space slots are empty: the thread is finalised and the
loop then deletes them, so the executing thread's delete of its own last
capability runs end to end.  The quiescence test splits accordingly
(`threadQuiescent` is `threadLinksQuiescent` and both space slots empty), and a
CNode's quiescence reads its occupancy head.  The capability bundle, the IPC bundle, the
run-queue entry stage, reschedule coverage, slot confinement, the sched-lock
write cover and cross-core non-interference are proven for the zombie delete
(`cspaceDeleteSlotZombie_preserves_capabilityInvariantBundle`,
`cspaceDeleteSlotZombie_preserves_ipcInvariantFull`,
`cspaceDeleteSlotZombie_runQueueEntryStage`, `cspaceDeleteSlotZombie_stepCovers`,
`cspaceDeleteSlotZombie_confinedToCores`,
`schedLockSet_cspaceDeleteSlotZombie_coversWrites`,
`cspaceDeleteSlotZombie_crossCoreNonInterference`).  The retire also forgets
the freed id's declassification provenance: since `v0.36.162` the provenance is
the object's own taint words, which the passive erase takes out
(`retireFinalObject_taint_cleared`), so an object carved at the id later
inherits no stale tag.  Since `v0.36.149` the reset removes no
id, so the retire is the only path that frees one.  **Set-space** deletes each old root
through the same loop (`copyThreadSpacesZombie`), so a thread's last
capability to its old CSpace root CNode empties and retires it; set-space is a
remote writer, in the capability-destroy footprint group.  **An untyped with
children** is retired by seL4's derivation splice (`retireUnrecord`): each
child untyped the retired one records names the recorder as its parent
(`reparentChildren`), and the recorder records the retired untyped's children
in place of its record, each offset rebased onto that record's
(`childListAdopt`); with no recorder the children are recorded by none.
`TreeShapeOver.retire` is stated over the splice, and the projection theorem
asks that the children are hidden too.  **The finalisations' end states:** a
thread's finalisation leaves it stored under its own id, quiescent but for its
space slots and held by no core (`finaliseThread_quiesces`, given
`runCodeBounded` and `currentDequeuedUnique`), and a scheduling context's
releases its record (`finaliseSchedContext_releases`), each stated on the
states where its steps run.  The thread retire reads no masked run-queue
neighbour code (the dequeue still clears them, `TCB.detachRun`).  **The
reciprocity the own-link reads need** (`v0.36.140`, plan row 27): a thread's
bound notification and the notification's bound thread name each other
(`notificationBindingReciprocal`), a thread with an endpoint-queue successor is
blocked on an endpoint (`endpointQueueLinksOnlyBlocked`), and every reply
frame's upward link is answered (`donationChainWellFormed.nextLinkReciprocal`),
each preserved by every transition and established at boot.  **The own-link
reads** (`v0.36.141`, plan row 28): the passive kinds and the thread are
retired on their own fields, as described above.  **The scheduling
context's own-link read** (`v0.36.142`, plan row 29): a context is retired on
its own links, the scheduling links that answer every other reference to it
carried along the delete chain, as described above.  **The table back-references** (`v0.36.143`, plan row 30): the three
tables that name objects by id outside every slot are answered by the objects
they name — an endpoint records that a service is registered on it
(`Endpoint.serviceRegistered`, written by `registerService`, cleared by
`revokeService`; a flag since `v0.36.157`, the registration's id being the
endpoint's), a notification
records the interrupt handler that names it (`Notification.irqBound`, set by the
boot), and the service graph holds no entry — stated as one invariant
(`SystemState.tableReferencesRecorded`; the graph and its emptiness clause are
gone since `v0.36.145`, plan row 32, and the registry table since `v0.36.159`,
WS-ZA ZA5.9, so the invariant states the interrupt table's references and the
registry's hold by construction) and refused at boot when a configuration
would come up violating it (`bootSafeEndpointCheck`,
`irqHandlersAndNotificationsReciprocal`; the interrupt half went with the table at
`v0.36.195`, WS-ZA ZA6.32, whose interrupt nodes are capability slots the
retire reads like any other).  **The table back-references read**
(`v0.36.144`, plan row 31): the boot establishes the invariant
(`bootFromPlatformChecked_ok_tableReferencesRecorded`, carried in the boot
shapes) and every syscall and kernel entry keeps it — the run-queue link stage
carries it (`RunQueueLinkStage.tables`, so `RunQueueEntryStage.tableReferencesRecorded`
holds at every entry) — and the delete chain carries it in
`reachableDeleteBundle`.  The retire reads the object's own back-links
(`SystemState.tableBackLinksClear`, inside `passiveObjectRetirable`) in place of
the registry, interrupt-handler and service-graph walks, which are deleted; a
thread's retire asks no table.  The service lookup reads the code its endpoint
records (`lookupServiceByRecordedRegistration`, O(1)), equal to the specification
fold `lookupServiceByCap` (over the object store since ZA5.9) wherever the object
store is well formed
(`lookupServiceByRecordedRegistration_eq_lookupServiceByCap`); the frozen lookup mirrors
it, and the service syscalls' lock footprints name the endpoint (written by
the register and the revoke, read by the query).  The pre-retype cleanup has no
endpoint arm: the registry sweep it ran (`cleanupEndpointServiceRegistrations`)
could find no registration on an endpoint whose back-links are clear, and is
deleted.  **The service graph removed** (`v0.36.145`, plan row 32): the
kernel's service dependency graph (`SystemState.services`), which no kernel
entry wrote, is deleted with its operations, its acyclicity and policy proofs,
the two `crossSubsystemInvariant` conjuncts over it, its frozen copy and its
information-flow projections; the registry stays.  **The finalise's admission
carried** (`v0.36.147`, plan row 34): on a state carrying the finalisation's
invariant that `threadFinaliseAdmitted` admits, what each later step's guard
reads holds on the state that step runs on (`finaliseThread_admissionCarried`):
the cancel's admission after the notification unbind (`finaliseThreadCancel_carries`),
and the context unbind's binding clause after the release (the cancel's cut
and the orphaning walk keep each binding where it is, and the suspend and the
release write none).  So no step's guard refuses after an earlier step has
written — checks before writes — and `finaliseThread_quiesces` reads the
admission on the pre-state alone.  A step that runs first, on the state the
admission reads, reads no guard of its own: the notification unbind (the
admission reads `notificationUnbindAdmitted`) and the context deschedule, which
reads only whether the holder is ready.  The other steps keep their guards,
which the reply finalisation's steps share or on which a compiled `@[csimp]`
form rests, and none refuses on an admitted state.  **The loop always
finishes** (since `v0.37.116` with no fuel): on every state the capability
bundle holds in the loop never takes its stuck exit (`deleteLoopK_legal`), as
described above, so the revocation's completeness theorems state the source
childless with no kept-child case.  Exerciser (`v0.37.116`): a revoke and a
zombie delete of 220 units (`preempted-revoke`, `preempted-cnode-delete`) each
stop twice at a preemption point, hand the caller back the registers it trapped
with and its program counter on the `SVC`, and finish on their third call, and
every call reads 0 heap cells.
Exerciser: `populated-cnode-delete`, `space-cnode-cap-delete`,
`spaced-tcb-delete`, `tcb-set-space` and `set-carved-tcb-space` read 0 heap
cells: a thread's space-slot delete keeps the slot's cell as its spare record
(`TCB.spaceSpare`), and a space set writes over it.  A thread's carve reads 24,
making its space slots' cells as seL4 makes a TCB's CTEs at the retype.  A
CNode's carve reads 30, its occupancy link array being one cell of its own.  The compiled slot writers
(`insertCellWith`, `removeImpl`) read the slot's occupancy, and the head,
before they write, through out-of-line reads (`occupiedAt`, `fillOccOf`,
`emptyHeadOf`), so the slot array and the CNode are still written in place.

### 8.6.1 Carve Refusal Order (`v0.36.125`)

`untypedRetypeObject` resolves the untyped capability and asks
`lifecycleRetypeAuthority` — the capability names the untyped and carries
`.retype` — **before** it reads the child id, the destination or the untyped's
contents, so an admissible request through a capability without `.retype` is
`.illegalAuthority` whatever the object, the child id and the destination are
(`untypedRetypeObject_unauthorized`).  Since `v0.37.97` the caller names no
child id at all (§8.6.2); the single carve's id is the window's draw.  Witness:
`tests/SyscallDispatchSuite.lean` SD-062
(`sd062_carve_checks_authority_before_child`, on both dispatchers).  The
in-place retype's `v0.36.123` refusal order, and its CSpaceAddr family that
still read the target first, are retired with it.  Since `v0.37.102` no carve
refuses on its child id (§8.6.2), so a `.retype` holder learns nothing of
whether an id is occupied.

### 8.6.2 The Retype Window (`v0.37.32`)

seL4's `Untyped_Retype` creates `num_objects` objects of one kind in one call,
up to the build-time option `CONFIG_RETYPE_FAN_OUT_LIMIT` (WS-SX SX6.3, D9).
The model configures it at 26 and derives it from the lock ceiling: the carve
takes six base locks and one write lock per child (`carvedChildLocks`), so
`retypeFanOutLimit := maxLockSetSize - retypeBaseLocks` (32 − 6), and the two
cannot drift.  Object `i` of a window goes to the destination slot
`offset + i` (`retypeChildSlot`, `Lifecycle/Operations/RetypeWindow.lean`).

**The window's ids are the kernel's (`v0.37.97`, WS-SX SX53.1, D82/D87).**  As
seL4's `seL4_Untyped_Retype`, the call reads six words and names no object
id.  Each label owns a fixed range of object ids, configured by the platform
binding (`PlatformBinding.objIdRanges`, `PlatformConfig.objIdRanges`), and the
state keeps each range's free ids as a stack in a fixed-size array
(`SystemState.idPools`, `ObjIdPool`, `Model/ObjIdPool.lean`).  The last boot
stage builds the pools once every boot object is stored (`bootIdPools`,
`linkBootCapabilities`).  Object `i` of a window takes entry `i` below the top
of the pool whose range holds the untyped's own id (`windowObjId`), read from
the state the carves start from; the window's result pops those ids in place
(`untypedRetypeWindowResult`, `drawObjIds`), so a draw allocates nothing.  A
range with fewer free ids than the window is `objectStoreCapacityExceeded`,
checked after the type and size checks and before the ids' address check.  A
delete that retires an object pushes its id back onto the pool whose range
holds it (`returnObjId`), in constant time: each pool keeps a byte per id of
its range (`ObjIdPool.member`), so a push skips an id outside the range or
already free.

The boot checks the ranges and the untypeds they label, as two `wellFormed`
conjuncts with their own diagnostics.  `objIdRangesPlaced` (the seventeenth)
holds the ranges pairwise disjoint, inside the object table with the idle
threads and the interrupt nodes, clear of the sentinel, the idle threads', the
interrupt nodes' and the boot VSpace root's ids, and, where ranges are
configured, holding every boot object's id.  `bootUntypedsLabelled` (the
eighteenth) holds the labels' memory partitions
(`PlatformBinding.memoryPartitionsFor`, `PlatformConfig.memoryPartitions`)
disjoint, and every boot untyped's id in a range and its region inside that
range's label's memory (`untypedLabelled`), so a retype from it draws that
label's ids and carves that label's memory.  QEMU, RPi5 and both exercisers
split each board's untyped memory between the two domains
(`confinedMemoryPartitions`: the first extension's untyped part halved at a
2 MiB boundary, `lowerLabelPartOf` / `upperLabelPartOf`) and give the root task
an untyped in each: the boot domain's at its usual ids, the untrusted domain's
at the upper range's base + 3.  RPi5 decides both conjuncts structurally at
every admissible first-gigabyte top (`rpi5BoundPlatformConfigAt_untypedsLabelled`).
**The pools are sound, and the window trusts them (`v0.37.98`, SX53.1 part
2).**  The store's bookkeeping (`SystemState.bookkeepingAgrees`) carries two
more facts: every free id of every pool is held by no object
(`SystemState.idPoolsFresh`), and the pools' ranges are pairwise disjoint,
clear of the sentinel and of every interrupt node's id (`idPoolsPlaced`).  The
boot establishes both from `objIdRangesPlaced`, which also bounds each range's
end by the physical address space over the largest object
(`2 ^ physicalAddressWidth / maxObjectAllocSize`); a window keeps them through
its draw (the carves store only the drawn ids, which the draw pops), and a
delete through its return.  Each deployment's labeling is constant on each of
its ranges (`PlatformBinding.labelingConstant`, `labelingConstantOnRanges`,
proved for QEMU, RPi5 and both exercisers by
`confinedObjIdRanges_labelingConstant`), so an id drawn from a range carries
that range's label.  The window no longer checks its ids for the untyped's own
id, an occupied id, an interrupt node's, an idle thread's or the sentinel: its
admission (`untypedRetypeWindowRefusal_none_frame`,
`untypedRetypeWindow_admitsEveryCarve`) takes the bookkeeping and the
derivation tree's shape (`CapTreeShape`: every child an untyped records is in
the store) in their place (`windowObjId_admissible`).  It keeps its
address-space check (`retypeWindowAddressRefusal`); each carve's own collision
checks went at part 6 (`v0.37.102`, below).

Since `v0.37.99` (SX53.1 part 3) no global count refuses a carve: a range
short of the window's ids is the store's one capacity refusal
(`objectStoreCapacityExceeded`).  The bookkeeping carries the pools' count
(`SystemState.idPoolsCounted`: the objects and the free ids together fit
`maxObjects`), from which the object count bound is derived
(`SystemState.bookkeepingAgrees.countBounded`).  A window keeps it, its
refusal having asked the range for its ids
(`untypedRetypeWindowRefusal_none_drawable`) and every object it adds being at
one of them (`untypedRetypeWindowResult_preserves_bookkeepingAgrees`); an
erase returns an id for the object it removes.  The boot proves it from the
placed ranges (`bootFromPlatformCheckedStartedFor_idPoolsCounted`): each
range's free ids and the objects inside it fit the range, and every object
outside every range is an idle thread, an interrupt node or the boot VSpace
root, for which the placement check's sum leaves room.

Since `v0.37.100` (SX53.1 part 4) no transition takes a caller's object id.
`retypeFromUntyped` is retired; its checks and its three writes are the
carve's untyped stage (`untypedStageAdmitted`, `untypedStageWrites`), and
`untypedRetypeObject` is one admission check (`untypedRetypeAdmittedAt`)
followed by the writes (`untypedRetypePerformAt`) or the refusal
(`untypedRetypeRefusalWith`).  The stage's theorems are stated over the
`UntypedStage` relation, its admission and writes over one step.  The
non-interference composition has no step of its own for the stage: the
carve's projection is the window's (`untypedRetypeWindow_preserves_projection`).

Since `v0.37.101` (SX53.1 part 5) a carve's proofs read its id's freshness as
a premise, not off the carve's own checks (which part 6 removes):
`carveIdFresh` (the id holds no object, is no interrupt node's, and no untyped
the source capability names records it as a child) is a conjunct of
`UntypedStage`, and the window's chain (`RetypeCarveChain`) carries it for each
carve.  An admitted window proves it of every carve from its refusal and the
store's retype readiness, `SystemState.retypeReady`: the object and ASID tables
well formed, the bookkeeping agreeing with the store, and the derivation tree's
shape (`untypedRetypeWindowResult_steps`).  The syscall entry's theorems read
the readiness off the arms' premise bundles (`MappingArmPremises`, whose
`of_kernelRecordsSound` derives it from `proofLayerInvariantBundle` and
`kernelRecordsSound`; `RecordsArmPremises`; `SyscallArmPremises`) or take it as
a hypothesis on the state they start from, carried across the trap-frame save,
the IPC-buffer words and the argument spill
(`retypeReady_syscallEntrySynced`, `retypeReady_writeFfiRegistersToTcb`).

Since `v0.37.102` (SX53.1 part 6) a carve makes no check on its child id.  The
untyped stage's admission (`untypedStageAdmitted`) is the device, address,
size, authority, reset and capacity checks; the id's freshness is the stage's
`carveIdFresh` conjunct, which the window proves of every carve it makes.  The
refusals `childIdSelfOverwrite` and `childIdCollision` are removed, and their
words 24 and 25 are retired holes (`retiredDiscriminants`,
`ofDiscriminant?_retired_childIdSelfOverwrite`,
`ofDiscriminant?_retired_childIdCollision`; Rust's `KernelError::RETIRED`); no
other word moves.

Since `v0.37.103` (SX53.1 part 7) the projection shows the free ids
(`ObservableState.freeIds`, `projectFreeIds`): each id range's extent and free
list where the range's first id is observable, nothing where it is not.  The
retype's projection theorem (`untypedRetypeWindow_preserves_projection`,
`untypedRetypeFromCap_preserves_projection`) takes no child-id premise:
`untypedRetypeWindowHidden` is the source and destination CNodes and the
untyped with its region, and the theorems take `idPoolsLabelled` (every id a
range holds carries the label of the range's first id, the state form of a
binding's `labelingConstantOnRanges`).  The drawn ids are then hidden with the
untyped (`windowObjId_hidden`), and the draw pops a hidden range
(`projectFreeIds_drawObjIds`).  A delete's return of its object's id pushes onto
the hidden range that holds it (`projectFreeIds_returnObjId`), so the
final-delete retire's theorems take `idPoolsLabelled` too
(`retireFinalObject_preserves_projection`, `threadSlotSet_preserves_projection`,
`setIPCBufferOp_preserves_projection`, `copyThreadSpaces_preserves_projection`,
`retireFinalisedObject_preserves_projection`,
`cspaceDeleteSlotFinalising_preserves_projection`,
`cspaceDeleteSlotZombie_leaf_preserves_projection`).  The free ids are a shared
component of the per-core view (`SharedObservableFragment.freeIds`), and
`sharedViewUnchanged` carries their clause.

Every word the retype reads is read as a word (`windowWordOf`, a `wordLtNat`
test before any `Nat`): the offset and the count, so a word at or above `2^63`
builds no heap number.  IRQControl_Get's line and PageTable_Map's
address are read the same way, and SetIPCBuffer's address through
`ipcBufferAddrOfWord`, which keeps the word's zero-ness and page offset, the
only parts the kernel reads.  A line past the board's last is seL4's
`Arch_checkIRQ` `RangeError(0, maxIRQ)` (`irqControlLineRefusal`), and a table
address past the user top seL4's `InvalidArgument 0` (`pageTableMap`)
(`irq-control-get-wide-line`, `page-table-map-wide-vaddr`,
`tcb-set-ipc-buffer-wide-unaligned`).

`untypedRetypeWindowRefusal` reads every refusal from the state the call is
handed, in `decodeUntypedInvocation`'s order: the window's range (an offset
past the CNode is `RangeError(0, slots − 1)`, a count of 0 or past the limit
`RangeError(1, 26)`, a window past the CNode's end `RangeError(1, slots −
offset)`), every slot empty (`DeleteFirst`), the reset, the region for all
`n` objects and the device rule; then the model's checks of all `n` ids, the
store's capacity for `n` more objects and the kernel heap for `n` objects with the tables'
growth (`windowHeapBytes`).  The heap's refusal, like the region's, carries the
untyped's own bytes left (`untypedMemoryLeft`, seL4's `memoryLeft`), and so
does a single carve's, which also asks the heap after every other check
(`untypedRetypeRefusalWith`); no refusal carries the heap's free bytes, which
every security label shares and the projection omits.  Every refusal reads the
heap only through its admission bit (`untypedRetypeRefusalWith_heapFree`,
`untypedRetypeWindowRefusalWith_heapFree`); that one bit is the accepted covert
channel CC-9 (`acceptedCovertChannel_heapAdmission`) and registered debt until
WS-UC UC9 retires the heap check (`v0.37.115`).  Only then do the carves run
(`untypedRetypeWindowWrites`).  On tables that hold `invExt`, an admitted
window runs every carve (`untypedRetypeWindow_admitsEveryCarve`,
`Lifecycle/Operations/RetypeWindowAdmission.lean`): no refusal follows a
write.  The compiled loop (`untypedRetypeWindowCode`, `_eq`) allocates
nothing of its own, so a window of `n` objects builds `n` times one object's
cells (the QEMU heap gate's `untyped-retype-window-three` and
`untyped-retype-window-full`, and `untyped-retype-window-over-limit` refused
at 27).

### 8.7 TLB Flush Requirements for Production Paths
All production VSpace operations must use TLB-flushing variants to ensure
hardware TLB consistency:

- **`vspaceMapPageCheckedWithFlush`**: Production path for mapping pages.
  Performs W^X checks, bounds validation, and targeted per-(ASID,VAddr) TLB
  flush after insertion (AJ4-B). Only the modified TLB entry is invalidated;
  other cached translations are preserved for performance.
- **`vspaceUnmapPageWithFlush`**: Production path for unmapping pages.
  Targeted per-(ASID,VAddr) TLB flush after removal (AJ4-B).
- **Internal helpers**: The unflushed `vspaceMapPage`/`vspaceUnmapPage` are
  internal proof decomposition helpers only. They carry explicit warnings
  against direct use in production paths.
- **API dispatch**: `dispatchWithCapChecked` routes VSpace syscalls through the
  `WithFlush` variants exclusively.

### 8.8 Frozen IPC Queue Semantics
Frozen kernel operations now support blocking IPC paths with proper queue
management:

- **`frozenQueuePushTail`**: Appends a thread to a frozen endpoint queue with
  dual-queue invariant precondition checks (head/tail link integrity).
  Integrated into `frozenEndpointSend`, `frozenEndpointReceive`, and
  `frozenEndpointCall`.
- **7 preservation theorems** prove that enqueue operations maintain all frozen
  state invariants via `frozenQueuePushTail_only_modifies_objects`.
- **Neighbour resolution mirrors the live primitives** (PR #897 review,
  `v0.35.146`).  Each of these primitives resolves the thread it is *about*
  through `frozenLookupTcb` — which refuses a reserved id exactly as the live
  `lookupTcb` does — and read the queue's **tail** (`frozenQueuePushTailObjects`)
  and its **predecessor** and **successor** (`frozenQueueRemove`) with the bare
  store read, so a queue whose neighbour sits at `ThreadId.sentinel` was
  accepted here and refused `.objectNotFound` by `endpointQueueEnqueue` /
  `endpointQueueRemoveDual`.  All three now read through `frozenLookupTcb`.
- **`frozenQueuePopHead` promotes its successor.**  The live
  `endpointQueuePopHead` writes the new head's `queuePrev := none` and
  `queuePPrev := some .endpointHead`; this mirror wrote nothing, so the thread
  the pop *made* the head went on naming the popped one — failing
  `intrusiveQueueWellFormed`'s P2 and, through `dualQueueRemovalEnabled`'s
  `queuePPrevHeadPositionAgrees` factor, making every later
  `frozenQueueRemove` of it `.illegalState`.  One ordinary
  `frozenEndpointSend` rendezvous into a two-deep receive queue produced it.
  The promotion reads through `frozenLookupTcb` and runs in the live order
  (endpoint, successor, then the head's own clear).  `FO-049` is the four-half
  witness, each half mutation-verified against the fix it is about.
- **Commutativity**: `FrozenMap` set/get? roundtrip proofs ensure lookup
  consistency after frozen state mutations.
- **Verified CNode radix tree**: the frozen phase consumes the
  `SeLe4n/Kernel/RadixTree/` subsystem (flat-array radix tree with its own
  invariant suite, production-imported via `Model/FrozenState.lean`) for
  O(1) frozen CNode slot addressing, alongside the Robin Hood tables that
  back the live stores.

### 8.9 Object Well-Formedness Validation
Every kernel object has a decidable well-formedness predicate:

- **`KernelObject.wellFormed`**: Validates structural constraints (CNode guard
  bounds, VSpace permission compliance, TCB register consistency, endpoint queue
  integrity).
- **The carve** builds each object from its request (`CarveRequest.object`),
  so no caller-supplied object is installed and nothing is validated after the
  fact.
- **Intrusive queue cleanup**: `spliceOutMidQueueNode` patches predecessor and
  successor links when removing mid-queue nodes, maintaining doubly-linked list
  integrity.

### 8.10 Checked Dispatch and MMIO Adapter
- **Checked dispatch**: `dispatchWithCapChecked`, `dispatchSyscallChecked`, and
  `syscallEntryChecked` gate all 11 policy-relevant operations through
  `securityFlowsTo` wrappers at runtime (endpointSend/Receive/Call/Reply/ReplyRecv,
  cspaceMint/Copy/Move, notificationSignal/Wait, registerService).
  `checkedDispatch_flowDenied_preserves_state` proves state preservation on flow
  denial. AH1: Checked `.send` now delegates to `endpointSendDualWithCaps`
  (capability transfer) matching the unchecked path.
- **The executing core is a parameter, not a derivation** (v0.36.46).
  `syscallEntryChecked` receives the core the syscall trapped on and threads it
  through `dispatchSyscallChecked` → `dispatchWithCapChecked` /
  `dispatchCapabilityOnly` to every arm as `executingCore`.  (The unchecked,
  boot-pinned pre-SMP entry that passed `bootCoreId` was retired at `v0.37.22`,
  owner decision 2026-11-13; the trace harness, the suites and the exception
  model run `syscallEntryChecked`.)  No arm re-derives the core by scanning
  `currentOnCore`, and there is no boot-core fallback: the state-scanning
  resolver that had one was deleted.
- **The caller and the executing core are one fact.**
  `dispatchSyscallChecked` refuses with `.illegalState`, before any lookup, a
  caller `tid` that is not `currentOnCore executingCore`, so capability
  resolution, the flow checks and the declassification/audit arms (which read
  their subject off the core) always act for the same thread
  (`dispatchSyscallChecked_ok_caller_current`).
- **IPC arms on the register file, written in place** (`v0.36.85`, WS-ZA ZA4.7).
  Send, receive, call and reply whose arguments sit in registers are routed on
  the caller's register file (`RegisterRoutedSyscall`) to their checked arms in
  `SeLe4n/Kernel/RefusalCarryingEndpoint.lean`.  Each arm decides every refusal
  on the state it was handed, so a refused call reports that state, and then
  performs the rendezvous on a state nothing else holds (`storeSendRendezvous`,
  `storeCallRendezvous`, `storeReplyRendezvous`); each fast arm is proven equal
  to its specification arm (`endpointCallCheckedArmR_eq`,
  `endpointReplyCheckedArmR_eq`, through `callDispatchChecked_inPlace` and
  `replyTransferChecked_inPlace`), so every theorem about the specification
  holds of the executed arm.
- **A delivered message lives in the receiver's registers** (`v0.36.86`, WS-ZA
  ZA4.7).  As in seL4, delivery writes the return frame into the receiver's
  saved register file and clears its `pendingMessage`
  (`stageDeliveredMessage`, `writeDeliveredFrameToTcb`); no ready thread holds
  a message record.  Call, reply and a send to a waiting receiver read a message
  of at most four words straight from the sender's registers
  (`SeLe4n/Kernel/Architecture/RegisterMessage.lean`) and write it into the
  receiver's as six machine words (`performCallDelivered`,
  `performReplyDelivered`, `performSendDelivered`); each is proven equal to the
  specification's staged rendezvous (`stageWokenDelivery_performCallRendezvous`,
  `performReplyRendezvous_eq_delivered`, `sendRendezvous_eq_delivered`).
- **Endpoint queue ends are scalar codes** (`v0.36.87`, WS-ZA ZA4.7).  An
  endpoint holds its send and receive queues' heads and tails as four codes
  (`0` for none, `t + 1` for `some t`); `Endpoint.sendQ` and
  `Endpoint.receiveQ` are derived views of the old type, written through
  `withSendQ`, `withReceiveQ` and `ofQueues`.  The register fast paths take a
  message's length rather than its `MessageInfo` record
  (`regMessageBody_eq_extract`), which is built only on the general reply
  path.
- **A thread's IPC state is two scalar codes** (`v0.36.88`, WS-ZA ZA4.7).  A
  TCB holds `ipcObjectCode` and `ipcStateCode`, a bijection with
  `ThreadIpcState` (`ThreadIpcState.ofCodes`); `TCB.ipcState` is the derived
  view and every write goes through `TCB.setIpcState`.  Whether a thread is
  ready is decided on the two words (`ThreadIpcState.decEqOfCodes`), as is
  whether a syscall's caller blocked (`Architecture.tcbBlocksReturn`).
- **The reply fields are scalar codes** (`v0.36.89`, WS-ZA ZA4.7).  A TCB holds
  `replyObjectCode` and `pendingReceiveReplyCode`, and a reply object
  `callerCode` (`0` for none, `v + 1` for `v`); `TCB.replyObject`,
  `TCB.pendingReceiveReply` and `Reply.caller` are the derived views.  A
  receive resolves its reply capability in continuation form
  (`resolveRecvReplyK`, equal to `resolveRecvReplyIdR`) and carries the reply
  object as its code into the block guard and the blocking store.
- **The current thread and the boost are scalar codes** (`v0.36.90`, WS-ZA
  ZA4.7).  The scheduler holds `currentCode` and the machine `residentCode`, one
  word per core (`0` for none, `t + 1` for `t`); `currentOnCore`,
  `residentOnCore`, `current` and `resident` are the derived views.  A TCB
  holds `pipBoostCode` (`Priority.optCode`), read through `TCB.pipBoost`, and
  the waiter walk's maximum is computed as its code (`computeMaxWaiterCode`).
  The syscall entry receives the committed current thread as its code
  (`currentAsCode`) and records it on the HAL from that word.
- **Notification waits and wakes in place** (`v0.36.91`, WS-ZA ZA4.7).  A
  wait that blocks writes the thread's state and the notification's queue link
  in place (`storeWaitBlocked`, guarded by `waitBlocksInPlace`).  A signal that
  no bound thread takes and whose waiter queue's head can be woken in place
  (`signalWakesInPlace`) detaches the head, wakes it and writes its return
  frame with the badge into its saved registers
  (`performSignalWokenDelivered`), proven equal to the general signal arm
  (`signalWoken_eq_delivered`).
- **Blocked senders keep their message in their registers** (`v0.36.92`,
  WS-ZA ZA4.7).  A send or call that blocks parks no message: its words stay
  in its saved registers and IPC buffer, and its badge, grant right and fault
  flag go into its TCB (`TCB.setSendCap`).  The receive that dequeues it reads
  the message there (`blockedSenderMessage`) and resolves its extra
  capabilities in the sender's CSpace at that moment
  (`blockedSenderCapRequest`), as seL4 does, so a capability revoked while the
  sender waits is never transferred.  The send that blocks enqueues in place
  (`storeSendBlock`), and the receive that takes a capability-free message
  writes the frame's words into the receiver's registers in place
  (`performReceiveDelivered`), proven equal to the general arm
  (`endpointReceiveTakeR_eq`).  The send itself takes only what its
  capability contributes (`SendPayload`: badge and grant right, or a fault
  message) and reads its words from its own frame on both arms
  (`sendPayloadMessage`), as seL4's `sendIPC` does, so the two arrival orders
  deliver one message by construction.  It resolves its extra capabilities
  only on the arm that delivers them (`sendCapRequest`), so a send that blocks
  records no derivation edge, and the message bound is structural
  (`sendPayloadMessage_bounded`).  A receive that dequeues a sender declares a
  read lock on the sender's CSpace root, which its capability lookup reads
  (`lockSet_endpointReceiveOnCore_covers_senderCapLookup`); that raised
  `maxLockSetSize` to 28.
- **Reply-receive on the registers** (`v0.36.93`, WS-ZA ZA4.7).  The entry
  decodes a reply-receive from the register file, and one whose reply is at
  most four words and whose receive leg blocks performs the reply's in-place
  writes followed by the receive's (`replyRecvAnsweringOnCore_arm_inPlace`), proven
  equal to the specification arm (`dispatchReplyRecvCheckedR_eq`).  The
  receive leg's checks, including the scan for a stashed reply, are decided
  on the pre-state and carried across the reply leg
  (`storeReplyRendezvous_receiveGuard`).
- **Objects own their cells from the moment they enter the store**
  (`v0.36.94`, WS-ZA ZA4.11).  `KernelObject.unshare` is the identity in the
  specification and, as compiled (`KernelObject.unshare_eq_impl`), rebuilds
  the object's record, and its register file, slot array or mapping and epoch tables,
  into cells nobody else holds.  Boot (`createBootObject`) and retype
  (`objectOfKernelType`) apply it, so the first in-place write after boot
  copies nothing.
- **A CNode's slots are a fixed array** (`v0.36.102`, WS-ZA ZA5.3 part 1).
  `CNode.cells` holds `2 ^ radixWidth` entries, one per addressable slot, as
  seL4's `cte_t` array; insert and remove write the slot's entry in place.
  The slot map (`CNode.slots`) is the array's reading, a function of the
  slot (`GhostMap Slot Capability`, since `v0.37.135`): the theorems read it,
  the compiled kernel never builds it, and `CNode.slots_agree` (`rfl`) states
  that it answers every lookup as the array does, so compiled code reads the
  array (`CNode.lookup_eq_lookupCells`).  Every whole-CNode read
  walks the array (`CNode.allSlots`, `CNode.occupiedSlots`,
  `KernelObject.slotCaps`, the boot CNode check), a CNode holds at most
  `slotCount` capabilities (`CNode.slotCountBounded_holds`, counted over the
  array), and the frozen radix tree is the array itself (`freezeCNodeSlots`,
  since `v0.37.134`), so the freeze checks no keys.
- **Capability pointers are machine words** (`v0.36.95`, WS-ZA ZA4.8).
  `CPtr` holds a `UInt64`.  The entry decodes the capability register as its
  word (`decodeCapPtr_readReg`), and every CSpace resolver takes a level's
  slot index and guard from the word (`CPtr.slotBits`, `CPtr.guardBits`,
  compiled as a shift and a mask through `CPtr.slotBits_eq_impl` and
  `CPtr.guardBits_eq_impl`).  Every capability address an argument carries is
  a `CPtr` too: the reply capability of `Recv` and `ReplyRecv`
  (`RecvArgs.replyCPtr`, `ReplyRecvArgs.replyCPtr`, read by the entry as the
  register's word), the thread of `SchedContextBind` and the notification of
  `TcbBindNotification`.  The QEMU `virt` root CNode's guard has its top bit
  set (`qemuVirtRootTaskCNodeGuard`), so the root task's addresses are all
  `≥ 2^63`.
- **Capability invocations run on the register file** (`v0.36.96`, WS-ZA
  ZA5.1).  The entry routes the 27 invocations `routedInvocation` names —
  every one whose arguments fit the message registers, whose taint step is
  the identity and whose rights are checked in the classic order — as
  `RegisterRoutedSyscall.invoke`, reading each argument as the register's
  word (`msgRegOfFile`; each decoder's register-file form is equal to it,
  `decodeXArgs_eq_by`).  `dispatchInvocationCheckedR_eq` makes the routed arm
  `dispatchSyscallChecked`.  The declassifications and the audit calls are
  routed as their own arm at `v0.36.163` (below); the in-place retype is deleted; the
  scheduling-context configure is routed at `v0.36.98` and the service
  register at `v0.36.155`, both as the one-overflow-word arm below.
- **The service syscalls** (`v0.36.155`, WS-ZA ZA5.5).  The register route's
  one-overflow-word arm (`RegisterRoutedSyscall.overflowOne`, the syscalls
  `routedOverflowOne` names: the configure and the service register) reads the
  fifth argument from overflow slot 0 of the IPC buffer and dispatches by
  syscall (`dispatchOverflowOneCheckedR`, equal to `dispatchSyscallChecked` by
  `dispatchOverflowOneCheckedR_eq`).  The service register runs every check
  before its write: the flow check and `registerServiceAdmitted` (the service
  id free, the interface installed, an endpoint target, the write right, no
  registration recorded on the endpoint) read the pre-state, and
  `registerServicePerform` sets the endpoint's `serviceRegistered` flag and
  writes the registry entry (`registerServiceChecked_of_admitted`).  **A service's identity is its
  endpoint's** (since `v0.36.156`, WS-ZA ZA5.6): a registration carries no
  identity of its own, and `ServiceRegistration.sid` is derived from the
  capability it keeps, so no registration can name an identity its endpoint does
  not have, and the query answers the endpoint's id.  **The endpoint records
  only that a service is registered on it** (since `v0.36.157`, WS-ZA ZA5.7):
  `Endpoint.serviceRegistered` is a flag, and every reader names the service
  by the endpoint's id (`ServiceId.ofNat e.toNat`), so the endpoint cannot
  record an identity other than its own.  **The endpoint holds the registration's words** (since
  `v0.36.158`, WS-ZA ZA5.8): the interface and the kept capability, less its
  target, as scalar fields beside the flag (`Endpoint.service`, written by
  `Endpoint.withService`), written by the register in the endpoint's slot and
  cleared by the revoke; the lookup and the frozen lookup read the endpoint's
  record, and the query stages the endpoint's own id.  **The registry table
  retires** (since `v0.36.159`, WS-ZA ZA5.9): `SystemState` holds no service
  table, and `SystemState.serviceRegistry` is a computable reader, keeping the
  `[sid]?` notation, that reads the one object `sid` names
  (`st.objects[ObjId.ofNat sid.toNat]?`) and returns the registration its
  record holds while its flag is set (`EndpointService.registrationAt`) — one
  read at one key, never a scan, and no second copy to agree with.  The
  compiled register, query and revoke never call it: they read the endpoint's
  flag in place (`recordedRegistrationPresent`), and the register's compiled
  arm builds the endpoint's record from the decoded words without building a
  registration (`dispatchServiceRegisterByRImpl`,
  `dispatchServiceRegisterByR_eq_impl`).  `registryEndpointValid` and
  `registryEndpointUnique` hold of every state (`registryEndpointValid_holds`,
  `registryEndpointUnique_holds`); `registryInterfaceValid`, which relates the
  endpoints to the separate interface registry, stays an invariant.  The query and the revoke
  through the endpoint read its recorded registration first
  (`recordedRegistrationPresent`, with the flow check) and then write in place:
  the query stages the registration's id as the return word
  (`serviceQueryPerform`), the revoke clears the endpoint's service record
  (`revokeServiceByRecordedRegistrationPerform`, `clearServiceRecord`; `serviceQueryStaged_of_admitted`,
  `revokeServiceChecked_of_admitted`).  The writes are compiled in place, each
  by a proven equation: the query's word as the frame's six words
  (`writeReturnFrameToTcb_ofWord_eq_words`), and the endpoint's service record
  in its slot (`clearServiceRecord_eq_impl`, `registerServicePerform_eq_impl`) —
  since ZA5.9 the register's and the revoke's only write.  **The boot installs the
  configured interfaces** (`PlatformConfig.initialInterfaces`,
  `foldInterfaces`, supplied by a binding's `PlatformBinding.serviceInterfaces`):
  no syscall adds an interface, so a registration names one the configuration
  installs; `bootInterfacesWellFormed`, the twelfth `wellFormed` conjunct,
  refuses a duplicate or sentinel id, or more than `maxInterfaces` (64)
  interfaces, so a configuration that passes has every interface installed
  under its own id (`bootFromPlatform_interfaceRegistry_get?`).  The registry
  is a sorted array of at most `maxInterfaces` entries (`InterfaceRegistry`,
  since `v0.37.132`), read by binary search; the register's presence check
  (`InterfaceRegistry.contains`) builds no `Option`.  **A registered endpoint's final delete
  drops its registration** (`releaseFinalRegistration`, run by
  `retireFinalisedObject` before the finalisation, as seL4's `finaliseCap`
  tears down what an object holds): the registry entry is revoked and
  `serviceRegistered` cleared, so the endpoint is retired with its last capability
  and its untyped can be reset; before `v0.36.155` the recorded registration kept it
  out of the retirable kinds with no capability left to revoke through.
- **The declassification audit trail is a fixed ring** (`v0.36.160`, WS-ZA
  ZA5.10).  `SystemState.declassificationAudit` is an `AuditRing`: a `Vector`
  of 256 slots made at boot, the window length and the epoch (the count
  drained since boot).  The entry stamped `t` lives in slot `t % 256`
  (`AuditRing.slotOf`), so the head is the epoch's slot and is not stored.  A
  record writes the slot after the window (`AuditRing.append`) behind the
  fail-closed check (`recordDeclassificationChecked` refuses at 256, so no
  record is dropped); a drain advances the epoch and shortens the window and
  writes no slot (`AuditRing.dropFront`).  The trail and the epoch are readers
  (`SystemState.declassificationAuditLog`, the window in order;
  `SystemState.declassificationAuditEpoch`), and the ring's record and drain
  are the list trail's append and drop (`AuditRing.toList_append`,
  `AuditRing.toList_dropFront`), so every theorem over the trail keeps its
  statement.  The taint step reads the new entries off the slots
  (`recordedSince`, `@[csimp]` to `recordedSinceOfRing`).  `auditLogBounded`
  holds of every ring (`AuditRing.bounded`).  `initialiseKernelState` installs
  the ring with its own slot array (`SystemState.withFreshAuditRing`, the
  state itself), so the first record after boot writes in place.  The ring is
  outside `ObservableState`, as the list was.
- **The taint lives in the object it describes** (`v0.36.161`, WS-ZA ZA5.11).
  A thread and a notification carry their declassification taint as scalar
  fields: eight `UInt64` tag words, the count in use and a saturated bit
  (`TCB.taintWords`, `Notification.taintWords`, read as a `TaintWords` view and
  decoded by `TaintWords.decode`, which reads words naming no canonical tag
  list as `top`; `DeclassificationTaint.decode_toWords`).  They are carved as zeros, the
  empty taint, so a retyped id names no provenance; saturation is the object's
  own.  The taint step is a fold of per-key joins and clears (`joinTaintAt`,
  `clearTaintAt`) that write the table entry and the key's words together, the
  words in the key's slot (then `SystemState.writeTaintWordsAt`, an
  `RHTable.mapValueAt`); a join that moves nothing is elided first, so a step
  with nothing to join writes nothing.  A flow or an origination joins only at
  a key the committed state holds as a thread or a notification
  (`taintHolderAt`), the only kinds holding content, so a key the guard drops
  holds no tracked content (`taintHolderAt_false_no_content`,
  `liveTaintEdges_mem_or_no_content`).  The table and the words are two copies
  for this row, held equal at every id by
  `SystemState.tableReferencesRecorded.taintStored` (since ZA5.12 the reader's
  definition, `SystemState.taintStored`), which the step keeps
  (`applyTaintStep_preserves_tableReferencesRecorded`).  The step moves the
  store only in its words (`SystemState.objectsAgreeOffTaint`), the relation the
  projection (which strips the words on every kind,
  `projectKernelObject_eraseTaint`), the run-queue and mapping stages, the IPC
  bundle and the whole `proofLayerInvariantBundle` carry across
  (`Architecture.proofLayerInvariantBundle_of_objectsAgreeOffTaint`, so
  `applySyscallTaint_preserves_proofLayerInvariantBundle` holds over the word
  write); `ObservableState` is unchanged.  The table retired in ZA5.12 (below).
- **The taint table retires and the taint is read off the objects**
  (`v0.36.162`, WS-ZA ZA5.12).  The `declassificationTaint` field is gone from
  both states.  `SystemState.declassificationTaint` is a reader: one probe at
  the key, the decode of the words a thread or a notification holds there,
  empty at every other key; every reader and propagation theorem is stated
  over it, and `SystemState.taintStored` is its definition at a key, so the
  agreement ZA5.11 held is true by construction.  The frozen state reads its
  frozen store the same way (`freeze_preserves_declassificationTaint`), and the
  checked boot installs only clean words
  (`bootFromPlatformChecked_ok_declassificationTaint`).  Joins are word to
  word (`TaintWords.join`), compiled as flat scalar code proven equal to the
  list form (`@[csimp] join_eq_flat`), each slot write out of line with the
  words as scalars (`SystemState.joinTaintScalarsAt`).  **No compiled path
  calls the reader**: every fused step captures its sources' words as scalars
  before the arm (`withTaintWordsAt`), and each compiled-equals-specification
  proof discharges its source with the decode lemma (`decode_taintWordsAt`).
  The general dispatcher gives `.declassify`, `.declassifySignal` and the audit
  pair fused scalar steps (`dispatchCheckedArmThenTaintFused_eq`); every other
  call there keeps the per-edge path over the words captured at its plan's
  sources (`planSourceWords`), reached only through the decode.  A recorded
  event's actor snapshot decodes the actor's words
  (`declassificationActorTaint`); since `v0.36.163` the event holds the words
  themselves (below).  `SeLe4n.Testing.TaintReaderCompiledReachCensus`
  fails the build if a committing `@[export]` reaches the reader along what the
  compiler runs.
- **The declassification and audit calls run on the register file**
  (`v0.36.163`, WS-ZA ZA5.13).  The entry routes `.declassify`,
  `.declassifySignal`, `.auditRead` and `.auditDrain` as
  `RegisterRoutedSyscall.audited` (`routedAudited`), reading each argument as
  the register's word, behind the shared operand check;
  `dispatchAuditedCheckedR_eq` makes the routed arm `dispatchSyscallChecked`.
  Each call has an admitted form, every check the specification makes read
  from the pre-state, and the specification's arm otherwise (`auditedArmSpec`),
  each with its fused taint step.  A downgrade writes its event over the audit
  ring's next slot in place (`AuditRing.recordEvent`, equal to
  `AuditRing.append` by `recordEvent_eq`); the event holds the actor's taint
  words as its snapshot (`DeclassificationEvent.predecessorWords`, whose decode
  is `predecessorTags`).  An audit read and drain walk the ring's live window
  (`auditWindowVisibleCount`, `auditWindowFindVisible`,
  `auditWindowAllVisible`, each equal to the list view) and build neither the
  trail nor its visible view.  The declassified signal's admitted forms are the
  stored badge, the wake of the head waiter and the delivery to a bound
  receiver, each writing the record its one downgrade owes; the read's
  covers every opcode, 0 to 29 (since `v0.36.204`, ZA6.35).  Other cases take
  the specification's arm.  The shipped QEMU labeling is unchanged and refuses all
  four calls (`qemuVirt_shippedLabeling_denies`); the allocation exerciser
  measures them on its own test-image entry (`exerciserKernelMain`), whose
  labeling permits one downgrade (the boot domain to the upper partition) and
  configures the audit monitor.  Each reads
  0 allocations, and so does an IPC carrying the resulting taint.  That entry
  is a library of its own (`SeLe4nQemuVirtExerciser`, outside `SeLe4n.lean`'s
  closure) compiled into a second archive, `libsele4n_exerciser.a`, which only
  the `virt` exerciser image links; the shipped RPi5 and `virt` images define
  none of its symbols (`scripts/check_kernel_image.py --excludes`).
- **A refused declassification records its refusal in place** (`v0.37.14`).
  The refusal ledger holds each refusal as a fixed-size word slot
  (`RefusalSlot`: an occupancy flag, the scalar fields, a receiver flag and
  id) rather than an optional record, and a recorded refusal overwrites its
  slot's own cell (`recordRefusalWords`, the seam's form by the `@[csimp]`
  `recordSyscallRefusal_eq_impl`); the boot rebuilds the ledger out of its
  closed term (`SystemState.withFreshRefusalLedger`), so the first record
  owns the cells it writes.  Since `v0.37.23` a slot holds the refusal's error
  as its discriminant and five payload words (`RefusalSlot.reasonCode`,
  `reasonW0`–`reasonW4`, read through `RefusalSlot.reason`), and the entry's
  record writes the words as handed (`recordSyscallRefusalW_eq`), so a refused
  lookup's payload builds no error.  The declassify and declassified-signal arms answer
  a refusal without the specification's general arm (`declassifyRefusal`, and
  `declassifySignalPresentRefused` deciding `.declassificationDenied`, each
  proven equal to `auditedArmSpec`), and the audit read splits a slot on its
  receiver flag instead of building the optional receiver.  Since `v0.37.37` no
  refusal names a receiver (the declassified signal's second-hop refusal is
  deleted), so every slot's receiver flag is clear; retiring the field and
  audit-read opcodes 25/26 is registered debt.  A refused audit read
  answers from the read's own inputs (`auditReadFastRefusal`, proven the
  specification's refusal by `auditReadFastRefusal_spec`), not from its
  payload words.  A refused declassification
  read 19 to 25 heap cells before; it reads 0.
- **The timer tick, the reschedule SGI and each core's first entry allocate
  nothing** (`v0.36.164`, WS-ZA ZA6.1).  Each entry reads its restore
  target's parts and the core's current thread off the committed state as
  words.  The tick's dispatch and domain accounting never refuse
  (`scheduleEffectiveOnCore_eq_state`, `scheduleDomainOnCore_eq_state`), and
  the compiled step is the specification's
  (`perCoreTimerTickStepWithClockAdvance_eq_impl`).  The reschedule step is the receiver's state form
  (`perCoreRescheduleStep_eq_impl`), and boot gives every core's slots their
  own cells (`SystemState.withFreshPerCoreSlots`).  The exerciser reads each
  at 0.
- **The fault, unknown-syscall and FP/SIMD access entries cross their commit
  as words** (`v0.36.194`, WS-ZA ZA6.31).  Each decodes the raw core id once
  and reads the restore target's parts, the current-thread code and the raised
  flags off the committed state.  The fault entries run state-only steps
  proven equal to the specification's (`faultEntryStep_eq_state`,
  `unknownSyscallEntryStep_eq_state`), and the FP/SIMD entry crosses the
  switch as its outcome's tag and the thread's own saved context
  (`fpAccessOnCore_eq_tagged`); each committed state is the one the entry's
  carries are stated over (`faultEntryCommitted_eq`,
  `unknownSyscallEntryCommitted_eq`, `fpAccessEntryCommitted_eq`).  The FP/SIMD
  owner table holds codes (`MachineState.fpOwnerCode`), and the owner and
  release checks build nothing (`fpOwnedElsewhere_eq_impl`,
  `fpReleaseNeeded_eq_impl`).  The exerciser drives every fault path,
  including a capability fault at an address `≥ 2^63`, whose fault now carries
  the address's word.  The fault record is
  words in the TCB (`ThreadFaultWords`, with `TCB.pendingFault` the decoded
  view); delivery to a waiting handler, a queued fault's receive and the reply
  write the handler's and the faulter's cells in place
  (`faultDeliverHandledWords_eq`, `receiveFaultTake_delivered`,
  `faultReplyTransferChecked_inPlace`); a capability fault is named from the
  decode and lookup the syscall entry ran (`syscallEntryCheckedK_outcome_eq`);
  and the FP/SIMD release captures into the owner's own context, which the
  thread's retype makes with its TCB, as seL4 allocates FPU state.  Every
  fault scenario reads 0, and a thread's retype 25.
- **A device interrupt enters the kernel as seL4's `handleInterrupt`**
  (`v0.36.195`, WS-ZA ZA6.32).  The HAL enters every shared peripheral
  interrupt into `interruptEntry` (`lean_handle_interrupt`) in ZA3.1's form.
  The step (`handleInterruptOnCore`) signals the handler's notification with
  the bound-aware signal on the executing core, with the badge of the
  notification capability in the line's node (`Architecture.irqBinding?`), and
  masks the line until the handler acknowledges it; as seL4's `sendSignal`
  sets a woken thread's badge register, the signal (`interruptSignal`) stages
  the badge into the frame of the thread it wakes, and its `@[csimp]` form
  wakes a waiter in place; an unbound line is masked;
  a spurious or non-device INTID, or a line at or past the board's line
  count (`MachineState.interruptLineCount`, the board's own count, as seL4's
  `Arch_checkIRQ` bounds lines by `maxIRQ`), enters nothing, the acknowledge
  refuses it before any write, and the boot issues no handler capability
  for it.  The acknowledge is the
  `.irqHandlerAck` syscall (44) on an interrupt-handler capability
  (`CapTarget.irqHandler`, write right), which unmasks the line in place
  through its refusal-carrying arm.  The mask is
  machine state and reaches the distributor as physical write tag 5.  PPIs
  other than the timer's are banked per core and masked by the HAL.  The entry
  carries the run-queue, bank-match, census, blocked-not-resident, footprint,
  mapping and per-core non-interference obligations every entry carries, and
  every branch reads 0 in the exerciser.  **The interrupt nodes and
  IRQControl** (same release): the line-to-notification table is gone.  As in
  seL4's abstract specification (`interrupt_irq_node`), each line has a
  one-slot CNode the boot creates (`installIrqNodes`, one per line below the
  board's `interruptLineCount`, at the reserved ids `irqNodeId line`, kept
  free by the `wellFormed` conjunct `irqNodeIdsReserved` and counted in the
  object budget), and the line's state (`IRQInactive` / `IRQSignal`) is the
  capability tree's issued-line set (`SystemState.irqSignalLines`).  Delivery
  reads the node's slot: a notification capability with the send right is
  signalled with that capability's badge.  No capability names a node's slot
  (`syscallResolveCap_ok_not_irqNode`: `capTargetsReservedKernelObject`
  refuses it at the resolution every invoked capability passes through), and the
  per-core non-interference projection labels a line by its node
  (`projectIrqSignalLines`), as seL4 labels `irq_node` slots.  The boot hands
  the root task the IRQControl capability (`CapTarget.irqControl`), which
  invokes `.irqControlGet` (45, `seL4_IRQControl_Get`: a line past the board's
  last is `RangeError(0, maxIRQ)`, as seL4's `Arch_checkIRQ`; a device line of the
  board no handler holds is put at `IRQSignal` and its handler capability is
  inserted as a derivation child of the control capability);
  `.irqHandlerSetNotification` (46) empties the node's slot by the finalising
  delete and copies a send-right notification capability there, and
  `.irqHandlerClear` (47) empties it.  The last handler capability's delete
  runs `deletingIRQHandler` (the zombie loop empties the node's slot) and
  `deletedIRQHandler` (`retireIrqNode`, the line put at `IRQInactive` and
  masked).  The issue writes in place on the slots' words, and so does the
  bind when the node slot's delete is the plain one: the slot is emptied and
  the copy's writes follow, which is the delete and the copy on every
  well-formed object table (`irqHandlerSetNotification_inPlace_copy`).  Each
  invocation has its decode, dispatch-arm, census, lock-set, taint,
  enforcement, refusal, non-interference and run-queue coverage, and the
  exerciser's issue, bind, clear and delete each read 0, as does a revoke of
  the notification's slot, after which the raised line signals nothing.
- **The syscall entry dispatches over out-of-line arms** (`v0.36.196`, a
  build-structure change in WS-ZA).  The continued entry
  `syscallEntryCheckedK` is a specification; it runs as `syscallEntryRoutedK`
  (`syscallEntryCheckedK_eq_routed`), whose route calls one `@[noinline]` arm
  per syscall route (`SeLe4n/Kernel/RoutedArms/`).  An arm takes machine words
  and the state owned and returns the state with a report code pushed onto
  `MachineState.entryReport`; the entry pops it at one join point and hands the
  state to the continuation it names, and a push followed by its pop is the
  identity (`popEntryReport_pushEntryReport`), so the committed state is the
  arm's own.  The ABI entry `syscallDispatchFromAbiImpl` is the word entry
  with its words decoded (`SyscallOutcome.ofWords`).  Each exported entry is
  a dispatch of at most 20,000 C lines (Tier 2,
  `check_kernel_entry_c_function_size.py`), not a copy of the kernel.
- **The tick is total and reports through the reschedule flags**
  (`v0.36.165`, WS-ZA ZA6.2).  As seL4's `timerTick`, the tick never refuses:
  a current thread or bound context the store does not hold is charged
  nothing (`timerTickChargeCurrentOnCore`), and the frames the replenishment
  drain needs come from the store's invariant
  (`processReplenishmentsDueOnCore_preserves_bidirectional`).  The drain's
  wakes and an exhausting charge's timeout wakes raise the flag of every core
  whose decision they staled (`markRescheduleTargets`,
  `markCandidacyGainFor`, `markRefillKeyChange`), as seL4's `possibleSwitchTo`
  sets `ksSchedulerAction`; the ticking core reschedules locally
  (`rescheduleIfPendingOnCore`) and the step's SGIs are the raised flags.
  Completeness: every core whose decision the tick staled is flagged, and in
  the SGI set unless it is the ticking core
  (`perCoreTimerTickStep_stepCovers`, `perCoreTimerTickStep_sgis_complete`,
  `perCoreTimerTickStep_sgis_cover_diff`, `perCoreTimerTickStep_raised_self`).
  The coverage relation reads everything the chooser reads, budget
  eligibility included (`keyInputsOf`, `candidacyNotGained`), and the
  chooser's result depends only on those views
  (`chooseBestRunnableEffective_eq_of_views`).  The drain, the refill and the
  exhausting charge write in place (`refillSchedContextImpl`,
  `refillRecord_eq`, `budgetExhaustOnCoreImpl`; since ZA6.3 the drain walks
  the linked release queue, `drainDueOnCore`), and boot gives each idle TCB its
  own cells (`storeIdleThreadOnCoreImpl`).  The exerciser reads a tick that
  drains a refill at 0.
- **The release queue links through the scheduling contexts** (`v0.36.166`,
  WS-ZA ZA6.3).  Each core's release queue is singly linked through its
  contexts (`SchedContext.releaseNextCode`, `releaseCoreCode`, `releaseAt`),
  with the head and the count in the core's slots (`releaseHeadOnCore`,
  `releaseCountOnCore`); the sorted `List` stays as the ghost abstract queue
  (`replenishQueueOnCore`), and `releaseQueueRefined`, the proof-layer
  bundle's 19th conjunct, ties the links to it: each core's chain is its
  queue's ids, without duplicates, every link names its own core, each link
  holds its entry's release time, and the count is the length.  A context
  holds at most one entry, keyed by its earliest pending refill
  (`SchedContext.releaseKey?`), as seL4-MCS keys its release queue by the head
  refill's release time.  The charge and the drain place a context again by
  that key (`releasePlace`, `replenishOnCore`: seL4's `postpone`), so a
  second charge of a queued context moves its entry instead of adding one.
  The removals (configure, unbind, suspend, destroy) unlink the context from
  the core its own link names (`purgeReplenishment`, `releaseRemoveAnywhere`),
  never a computed home, and their footprints declare that core
  (`purgeReplenishCores`).  The requeue edits only the requeuing core's queue;
  its branch that leaves both queues as they are, a context linked on another
  core, is unreachable at the tick, the yield and the drain
  (`spendBudget_requeue_releaseFreeFor`, `yieldCharge_requeue_releaseFreeFor`),
  from the placement invariant's clause that a thread current on core `c` has
  home `c` (`currentBoundHomedOnCore_of_placement`).  That clause holds at
  every committed state because an affinity change vacates a thread running on
  its old home and queues it on the new one (`vacateForAffinityChange`,
  `requeueVacatedOnNewHome`: seL4's `remoteTCBStall` and `SCHED_APPEND`); the
  old home's frame is saved by that core at its next kernel entry
  (`Architecture.saveVacatedFrameOnCore`, after the HAL's stall,
  `Concurrency.stallChangedCores`), and until then no other core resumes the
  thread (`PriorityInheritance.deferResidentElsewhere`).  The projection
  erases the successor link and, since `v0.36.193` (ZA6.30), keeps each
  context's release core and release time, so each core's release queue is
  projected filtered to the observable contexts
  (`releaseQueuedOn_eq_of_projectObjects`); a release-queue edit of a hidden
  context leaves every observer's projection unchanged
  (`projectState_of_releaseOnlyWrite`, `releasePlace_preserves_projection`),
  and the per-core tick, the drain and the yield's charge are inside the
  per-core non-interference step relation (below).  The compiled link edits, the re-placement and the charge each read
  what they need before they write and write through one call
  (`releaseUnlinkWrite`, `releaseLinkWrite`, `releasePlaceImpl`,
  `spendBudgetWrite`), and a refill behind the first is one straight-line
  record (`SchedContext.appendTailRecord`).  The exerciser reads the bound
  yield (`refill-yield`, 11 at ZA6.2), the refilling tick
  (`refill-drain-tick`), the exhausting tick and the tick that drains its
  refill (`exhaust-tick`, `exhaust-drain-tick`) at 0, first call and steady;
  the waiting tick between those two went in ZA6.4, whose seL4 refill
  semantics make the used refill due on the next tick.
- **Configure takes seL4's SchedControl authority, and budgets are charged as
  seL4-MCS charges them** (`v0.36.167`, WS-ZA ZA6.4; a security fix).  Before
  this cut a configure was an invocation of the scheduling context's own
  capability, and it set `budgetRemaining` to the full budget while queueing a
  pending refill of the same budget: a thread holding its own context's
  capability could reconfigure it every period and run two budgets per period,
  without bound over time.  Now:
  - **Authority.**  A configure is invoked on a per-core SchedControl
    capability (`CapTarget.schedControl core`, `Capability.schedControlOf`), as
    seL4-MCS's `seL4_SchedControl_ConfigureFlags` is; the context is named by
    its capability address in MR0 and resolved with the write right
    (`resolveSchedControlConfigureTarget`, shared by the live arm, the fast path
    and the lock-operand builder).  The control's core is where the context
    runs, as in seL4's `invokeSchedControl_ConfigureFlags`: a context bound to a
    thread homed on another core moves to the control's core with its thread
    before it is configured (`schedControlConfigure`, through the affinity
    change's migration — `setThreadCpuAffinityWithMigration`, which vacates a
    thread running elsewhere with a remote stall, moves its release entry and
    requeues it on its new home), and the configure's footprint is exactly the
    move's and the configure's (`schedControlConfigureWriteSet`).  A configure
    then ends in seL4-MCS's resume tail (`configureResumeBound`:
    `schedContext_resume` and `possibleSwitchTo`): a runnable bound thread whose
    refill is ready and sufficient is enqueued on its home core, and one its
    context cannot run is taken off its queue.  A configure through a scheduling-context
    capability is refused (`.invalidCapability`).  Bind and unbind stay on the
    context's capability.  Boot installs core `c`'s control in the root task's
    CNode at slot `base + c` (`schedControlBootSlots`; RPi5 slots 12–15, QEMU
    `virt` slots 16–19).  ABI: MR0 the context's capability address, MR1
    budget, MR2 period, MR3 `priority | domain << 8`, MR4 (the IPC buffer's
    overflow word) deadline.  MR3 holds the priority in bits 0–7 and the domain
    in bits 8–11; the kernel refuses a word of 4096 or more
    (`decodeSchedContextConfigureArgsChecked`, `.invalidArgument`), and the
    Rust encoder refuses a priority above 255 or a domain above 15
    (`InvalidSyscallArgument`) rather than masking either into another valid
    configuration.  The frozen configure mirrors the resume tail
    (`frozenConfigureResumeBound`), so a parked bound thread it places is one
    `frozenChooseThread` can select.
  - **Refills.**  The charge is seL4-MCS's: `refillBudgetCheck`
    (`refill_budget_check`), `scheduleUsed` merging into the tail refill at
    capacity, so no budget is dropped (`schedule_used`), and
    `refillUnblockCheck` / `releaseReadyHead` (`refill_unblock_check`).  A
    configure is head-only: `refillUpdate` for a context in use (configured
    before, its bound thread runnable, not round robin) and `refillNew` for any
    other (`refill_update` / `refill_new`, `configureKeepsHead`,
    `configuredSchedContext`), so the budget is held once.  Admission counts
    every context in the object store, the reconfigured one at its new
    parameters (`checkAdmission`).
  - **No refill is stranded.**  `SystemState.releaseNoRefillStranded`: every
    context whose holder is active (`heldReleaseKey?`) and whose head refill is
    used up and pending is on some core's release queue at that refill's time.
    Configure places the bound context on its thread's home core, and bind
    releases a ready head and otherwise postpones the context there
    (`releasePlace`: seL4's `postpone`).  Since `v0.36.199` suspend keeps the
    context bound and takes it off the release queues (`releaseRemoveThread`,
    seL4's `tcbReleaseRemove`), which the exemption for an inactive holder
    permits; resume runs `refillUnblockCheck` and postpones a context whose
    refill is not yet due (`resumeContext`, seL4's `schedContext_resume`).  Placing preserves the
    invariant (`releasePlace_noRefillStranded`), and so does every step that
    writes no release field and no queue (`releaseNoRefillStranded_of_frame`);
    the runtime check (`releaseNoRefillStrandedChecks`) runs in every suite's
    state-invariant surface.
  - **Proofs.**  Refill conservation (`refillsConserved`: the refills plus the
    remaining budget sum to the configured budget) is part of
    `schedContextWellFormed` and preserved by the charge, the release, the
    deadline update and both configure forms
    (`chargeBudget_preserves_schedContextWellFormed`,
    `releaseReadyHead_preserves_schedContextWellFormed`,
    `cbsUpdateDeadline_preserves_schedContextWellFormed`,
    `configuredSchedContext_schedContextWellFormed`).  The window bound: a
    context runs at most its budget in any window of one period
    (`refill_window_bound`, `rpi5_cbs_window_budget_bounded`).
  - **Kernel-wide.**  The refill state's soundness (`SystemState.refillsSound`:
    every context well formed, `releaseNoRefillStranded`, and every queued
    context bound) is the proof-layer bundle's 20th conjunct, carried as
    `releaseQueueRefined` is.  Every run-queue link stage keeps it off a set of
    contexts (`RunQueueLinkStage.refills`, `refillsSoundExcept`); a step that
    writes a context's refills is a frame off that context, closed by the
    placement after it (`closePlace`).  The default state and boot establish
    it (`default_refillsSound`, `refillsSound_of_empty`), and every kernel
    entry keeps it (`syscallDispatchEntryState_preserves_refillsSound` and its
    timer, reschedule, fault, unknown-syscall and FP/SIMD
    siblings).  At system level, conservation and the window bound are read
    off the bundle (`proofLayerInvariantBundle_refillsConserved`,
    `proofLayerInvariantBundle_refill_window_bound`).
  - **The removed budget transfer.**  The kernel-internal `schedContextYieldTo`
    was a budget transfer wired to no syscall.  It wrote `budgetRemaining` on
    two contexts outside every refill rule, so it broke refill conservation, and
    it is removed.  It was not seL4's yieldTo.  seL4-MCS's
    `seL4_SchedContext_YieldTo` is a scheduling-context capability invocation,
    and the zero-allocation plan adds it in rows ZA6.5 to ZA6.29:
    consumed-time accounting (landed at `v0.36.168`, below), the yield link
    (`v0.36.169`), the activation step (`v0.36.170`, below), the live-register
    invariant (`v0.36.171`), the Consumed invocation (ZA6.9, `v0.36.172`) and
    the YieldTo invocation (ZA6.29, `v0.36.192`, below).
  - **Zero allocation.**  The configure, the bind and the refill scenarios
    read 0 heap cells at first call and steady state on the QEMU exerciser.
    The configure's resolution runs in continuation form
    (`resolveSchedControlConfigureTargetK`), and the configure's context
    update and a refill's release compile to in-place writes
    (`configuredSchedContextImpl`, `SchedContext.releaseOneImpl`, each an
    `@[csimp]` form proven equal to its specification).
- **Every charge records the time it consumed** (`v0.36.168`, WS-ZA ZA6.5).
  A scheduling context keeps seL4-MCS's consumed time (`sc->scConsumed`) as
  `SchedContext.consumed`, a number in its own slot.
  - **Accumulation.**  Every charge goes through `SchedContext.chargeBudget`,
    which adds the time run, `now - start`, as seL4-MCS's `chargeBudget` adds
    its `consumed` (`chargeBudget_consumed`).  The timer tick, per-core and
    single-core, and its exhausting charge add the unit they ran
    (`chargeBudget_tick_consumed`), and so does the frozen tick, through the
    same function.  The yield's whole-head charge starts at `now` and adds
    nothing (`chargeBudget_forfeit_consumed`): seL4-MCS's `handleYield` keeps
    `scConsumed` at the time actually run, and this kernel charges every unit
    at the tick that ends it.  A configure keeps the count; a boot context
    carries none (`bootSafeSchedContextCheck`).
  - **The read.**  `SchedContext.consumedReading` and
    `SchedContext.updateConsumed` are seL4-MCS's `schedContext_updateConsumed`:
    the count is returned, at most a word (`consumedReadMax`), and what was
    returned is taken off (`consumedReading_add_updateConsumed`,
    `updateConsumed_cases`).  The Consumed invocation (ZA6.9, `v0.36.172`)
    and the yieldTo invocation (ZA6.29, `v0.36.192`) return it in MR0.
  - **Outside the refill view.**  The count is in no refill invariant's view
    (`addConsumed_refillView`, `chargeBudget_refillView`) and is erased with
    the refills (`SchedContext.refillsErased`), so `refillsSound`, refill
    conservation, the window bound and the run-queue stages are unchanged.
    It is projected as the context's other budget fields are (decided with
    the per-core tick's non-interference, ZA6.30, `v0.36.193`): a hidden
    context's count is invisible with the context, and an observable context's
    count is read only by its own capability's holders.
  - **Zero allocation.**  The count is one field written in the charge's own
    record update, so every charge scenario still reads 0 heap cells.
- **A pending yield completes when the yielder next runs** (`v0.36.170`, WS-ZA
  ZA6.7).  seL4-MCS's `activateThread` begins with
  `if (ksCurThread->tcbYieldTo) schedContext_completeYieldTo(ksCurThread)`.
  This kernel restores the committed state at exit without writing it, and a
  core's current thread is chosen at many sites, so the completion is one write
  step at the tail of every entry: `activateThreadOnCore`
  (`Scheduler/ActivateThread.lean`).
  - **Where it runs.**  After the residency settle and before the restore
    target is read, on the executing core, in every entry: the syscall step
    (`syscallDispatchCrossCoreStep`), the timer tick, the reschedule SGI and
    the secondary core's first entry (the reschedule entry), the cross-core
    suspend (`suspendThreadBracket`), the fault, unknown-syscall and FP/SIMD
    entries (`activateThreadAt`, which writes nothing for a core id naming no
    core).
  - **What it writes.**  When the core's current thread has a yield link, the
    completion of ZA6.6 (`completeYieldTo`): the context's consumed time into
    the thread's saved `x2` with a one-register message info in `x1`, the
    count taken off the context, and both ends cleared.  The core's register
    bank takes the same two registers (`completeCurrentYield`), because the
    bank holds the current thread's live context
    (`activateThreadOnCore_preserves_contextMatchesCurrentOnCore`), as a
    still-current caller's result is staged into both.  What it does is
    `activateThreadOnCore_completes`.  With no link it is the identity
    (`activateThreadOnCore_of_unlinked`); the yieldTo invocation (ZA6.29,
    `v0.36.192`) is the one transition that sets one.
  - **Compiled form.**  `activateThreadOnCoreImpl`, the `@[csimp]` form
    (`activateThreadOnCore_eq_impl`), reads the core's current-thread code, so
    no `some` is built, then that thread's yield-to code, and answers its
    input when either is 0.  It and `activateThreadAt` are out of line, as is
    the linked case (`completeCurrentYield`): inlined, the step's branches met
    in the timer entry's body and the join point built the tick's result pair,
    one heap cell per tick.  The linked case's own compiled form
    (`completeCurrentYieldImpl`, `completeCurrentYield_eq_impl`, `v0.36.193`)
    writes the bank out of line (`writeConsumedToBank`), so the state and
    machine records are rewritten in place, and writes the register file by a
    call (`RegisterFile.withConsumedOwned`) after its slot hands it over, so
    the file is not copied.
  - **Lock coverage.**  Every footprint the kernel declares names the table
    write lock (`schedFootprintOfCores`,
    `mem_unifiedLockSetForSyscall_objStore`), which covers every object at
    once, and the step writes no scheduler state, so the footprint each entry
    declared from its pre-state covers the thread and context it writes
    although the thread is chosen after the footprint was computed
    (`activateThreadOnCore_coversWrites`), as seL4's big kernel lock covers
    `activateThread`.  The register bank is per-core state no lock guards.
    The syscall commit's tail (`syscallCommitTail_coversWrites`) includes it, and the
    timer and reschedule entries' declared footprints cover their whole tail,
    the step, the settle and the activation
    (`perCoreTimerTickEntryTail_coversWrites`,
    `perCoreRescheduleEntryTail_coversWrites`).
  - **Proofs.**  The step is a run-queue stage
    (`activateThreadOnCore_runQueueStage`, so every entry's refill, yield-link
    and table-reference payoffs carry it), a mapping-record stage
    (`activateThreadOnCore_mappingStage`), covered by the reschedule-pending
    accounting (`activateThreadOnCore_stepCovers`), confined to its core's
    slots (`activateThreadOnCore_confinedToCores`), a table-reference frame
    that propagates no taint (`activateThreadOnCore_declassificationTaint`),
    and invisible to an observer who sees neither the linked context nor, on
    the boot core, the current thread
    (`activateThreadOnCore_preserves_projection`).  Its per-core
    non-interference is `activateThreadOnCore_lowEquivalent` and, for an
    observable yielder, `activateThreadOnCore_lowEquivalent_pair` (ZA6.30).
  - **The yielder's saved registers are its live ones.**  A context's final
    delete completes its yielder's yield by writing the yielder's saved
    context (`setConsumed`, ZA6.6), which is sound only while no core holds
    the yielder's registers unsaved: as a current thread with its frame in
    flight, or as a core's resident thread a remote deschedule left for
    `saveVacatedFrameOnCore`.  The property is
    `SystemState.yieldLinkedNotResident`: no core's current or resident
    thread has a yield link.  Each entry's tail establishes it on its own
    core: after the residency settle the resident thread is the current one
    or none (`settleResidencyOnCore_resident`), and after the activation the
    current one is unlinked (`activateThreadOnCore_current_unlinked`,
    `activateThreadOnCore_settle_unlinkedOnCore`).  A link is set only on a
    yieldTo caller, whose frame its own trap saved and which the yield then
    deschedules, so no path leaves a linked thread resident elsewhere and
    no path needs the remote-stall save first.
  - **Kernel-wide** (`v0.36.171`, WS-ZA ZA6.8).  Every run-queue link stage
    carries `live` (`YieldLinkLiveFrame`): the step sets no yield-to code
    (`YieldToCodesUnset`) and makes no linked thread resident
    (`ResidentsRecordUnlinked`), proven at every producer.  The residency
    record, the one write that sets a resident, is a stage only with the
    activation after it (`settleThenActivateOnCore_runQueueEntryStage`).  With
    the coverage relation's remote current-slot frame (`currentKeptOffCore`)
    this carries `yieldLinkedNotResident` across the syscall, timer tick,
    reschedule SGI and secondary entry, fault,
    unknown-syscall and FP/SIMD entries for every core
    (`syscallDispatchEntryState_preserves_yieldLinkedNotResident` and its
    siblings, `IPC/Invariant/RunQueueAgreement/YieldLinkedNotResident.lean`;
    the syscall entry's theorem is in `CurrentNotResidentElsewhere.lean`
    since `v0.36.192`).
    Boot establishes it, every code being 0
    (`bootFromPlatformCheckedStartedFor_yieldLinkedNotResident`), as does the
    default state.  Since `v0.36.192` (ZA6.29) the yieldTo invocation's linked
    branch sets its caller's code, so the dispatch chain's stage is
    `RunQueueEntryStageOn (currentObjOn st e)`: its `live` field
    (`YieldLinkLiveFrameOn L`) lets a step set the yield-to code of the
    executing core's current thread at the entry and of no other thread
    (`YieldToCodesSetOnly`).  The payoff reads it through the activation: the
    linked caller is descheduled before the scheduling point and, current on
    the executing core at the entry, is resident on no other core
    (`currentNotResidentElsewhere`), so after the settle and activation no
    core holds it (`settleThenActivateOnCore_linkedOnUnlinked`,
    `yieldLinkedNotResident_of_liveOn`).  The syscall entry's theorem
    therefore takes `currentNotResidentElsewhere` and lives in
    `CurrentNotResidentElsewhere.lean`.
  - **A core's current thread is resident on no other core** (`v0.36.173`,
    WS-ZA ZA6.10).  A remote deschedule empties a core's `current` slot while
    its thread still runs there at EL0, so its live registers are that core's
    resident (`MachineState.residentOnCore`) until the core's next entry saves
    them.  seL4 holds them in the TCB before another core can choose the
    thread (`remoteTCBStall`); this kernel holds the thread off instead
    (`deferResidentElsewhere`).  The property is
    `SystemState.currentNotResidentElsewhere`: a core's non-idle current thread
    is resident on no other core, and no core holds an idle thread's frame.
    The coverage relation's `residentKept` (`residentKeptOffCore`: an entry
    makes no thread resident on another core), with `currentKeptOffCore` and
    the deferral, carries it across the syscall, timer tick, reschedule SGI and
    secondary entry, fault, unknown-syscall and FP/SIMD entries
    (`syscallDispatchEntryState_preserves_currentNotResidentElsewhere` and its
    siblings, `IPC/Invariant/RunQueueAgreement/CurrentNotResidentElsewhere.lean`)
    from boot (`bootFromPlatformCheckedStartedFor_currentNotResidentElsewhere`)
    and the default state.  The raw cross-core suspend seam, which skipped the
    settle, is retired; the live suspend is the `.tcbSuspend` arm.
  - **The release wakes the deferring core.**  The settle that moves a core's
    resident record off a thread queued on another core raises that core's
    reschedule flag (`PriorityInheritance.pokeReleasedResident`,
    `settleResidencyOnCore_pokes`), and every entry fires the flags its settle
    raised as `.reschedule` SGIs, so the deferred thread runs at that core's
    next entry, not after its idle thread's time slice.  The settle keeps the
    executing core's bank its current thread's context
    (`settleResidencyOnCore_preserves_contextMatchesCurrentOnCore`), carried
    across the timer, reschedule and FP/SIMD entries
    (`IPC/Invariant/RunQueueAgreement/EntryContextMatches.lean`), and since
    `v0.36.175` (ZA6.12) across the fault and unknown-syscall entries
    (`faultEntryState_preserves_contextMatchesCurrentOnCore`,
    `unknownSyscallEntryState_preserves_contextMatchesCurrentOnCore`): the
    shared delivery vacates the executing core and makes no thread current on
    any core (`faultDeliveredState_vacates`), so the successor's switch
    establishes the match whatever the spill and the handler's return frame
    wrote.  Since `v0.36.176` (ZA6.13) the coverage relation carries the
    banks' cross-core frame: every step of every arm leaves each core but the
    executing one its register bank (`stepCovers.banksKept`,
    `banksKeptOffCore`), the half of a remote core's match its bank supplies.
    The other half is the register census.  Since `v0.36.177` (ZA6.14) its
    relation is `savedRegsKeptOffCore` (every thread current or resident on a
    core other than the executing one keeps its saved registers;
    `IPC/Invariant/RunQueueAgreement/SavedRegisters.lean`), which composes
    through the coverage relation's `currentKept` and `residentKept`; the
    executing core's own writes keep it (the FFI argument spill, the caller's
    return staging, the scheduling point's save).  Since `v0.36.178` (ZA6.15)
    the final delete's writes keep it too: the yield completion
    (`completeYieldFrom_savedRegsKeptOffCore`) names a linked thread, which
    no core holds at an entry boundary (`offCoreFree_of_yieldCode`, from
    `yieldLinkedNotResident`), and the cancellation restore
    (`restoreToReadyCancelled_savedRegsKeptOffCore`) names the cancelled
    thread.  Since `v0.36.179` (ZA6.16) a thread blocked in IPC being
    resident on no core is stated (`SystemState.blockedNotResident`), holds
    at boot (`bootFromPlatformCheckedStartedFor_blockedNotResident`) and gives
    a blocked thread's free-ness with `blockedCurrentNowhere`
    (`offCoreFree_of_blocked`); since `v0.36.180` (ZA6.17) its preservation
    across an entry decomposes into the other cores' residents kept ready
    and the executing core's own resident ready
    (`BlockedNotResident.of_entry`); since `v0.36.181` (ZA6.18) every
    run-queue stage keeps each thread's readiness (`StateMono`'s
    `readyOrAbsent` clause, read as `readyKeptExcept`), the two halves are
    discharged at an entry's tail (`BlockedNotResident.of_tail`, the settle
    recording only the core's current thread), and the reschedule entry (the
    secondary core's first entry with it) and the FP/SIMD entry carry it
    (`perCoreRescheduleEntryState_preserves_blockedNotResident`,
    `fpAccessEntryState_preserves_blockedNotResident`); since `v0.36.182`
    (ZA6.19) a preemption window keeps `StateMono`
    (`RunQueueWindowStage`'s third clause), the fault delivery blocks only
    the executing core's current thread (`readyKeptStage`,
    `faultEntryDeliver_readyKeptStage`), and the timer, fault and
    unknown-syscall entries carry it
    (`perCoreTimerTickEntryState_preserves_blockedNotResident`,
    `faultEntryState_preserves_blockedNotResident`,
    `unknownSyscallEntryState_preserves_blockedNotResident`); since
    `v0.36.183` (ZA6.20) every syscall dispatch arm blocks at most its
    caller (`dispatchSyscallChecked_readyKeptStage`,
    `syscallDispatchFromAbi_readyKeptStage`) and the syscall entry carries
    it (`syscallDispatchEntryState_preserves_blockedNotResident`), so every
    entry does; since `v0.36.184` (ZA6.21) every core's resident thread
    has a TCB (`SystemState.residentsHaveTcbs`), at boot
    (`bootFromPlatformCheckedStartedFor_residentsHaveTcbs`) and across every
    committing entry (`syscallDispatchEntryState_preserves_residentsHaveTcbs`
    and its five siblings), through the coverage relation's new
    `stepCovers.residentTcbKept` (the final retire admits only a thread held
    on no core, `retireFinalObject_residentTcbKept`); since `v0.36.185`
    (ZA6.22) every cancellation restore and the budget-timeout abort retire
    the thread's fault record (`TCB.restoredToReady`,
    `abortPendingIpcOnEndpoint`, as seL4's `cancelIPC` resets `tcbFault`),
    so no reply answers a later ordinary Call through the fault branch
    (`threadHasPendingFault_restoreToReadyStaging`,
    `threadHasPendingFault_eq_false_of_faultRecordParked`), and the
    resume writes its restart frame only into a thread no core holds
    (`retirePendingFaultForResume_savedRegsKeptOffCore`); since `v0.36.186`
    (ZA6.23) the capability-only dispatch's object arms (the reply-capability
    mint, the untyped, VSpace and page-table arms, the service revoke and
    query) keep every saved context (`savedRegsKept`), which under the
    syscall's premises is the census (`savedRegsKeptOffCore_of_savedRegsKept`);
    since
    `v0.36.187` (ZA6.24) the final delete and revoke write only threads
    no other core held at the entry's start (a cancellation's thread,
    blocked in IPC, `offCoreFree_of_blockedSince`; a completion's yielder,
    yield-linked, `offCoreFree_of_yieldFromSince`;
    `finaliseFinalObject_savedRegsWrittenFree`) or that no core holds after
    the retire (`retireFinalObject_savedRegs`), so their census holds
    (`cspaceDeleteSlotZombie_savedRegsKeptOffCore`,
    `cspaceRevokeCdtFinalising_savedRegsKeptOffCore`); since `v0.36.188`
    (ZA6.25) the TCB and scheduling-context arms write only the caller, a
    blocked victim, a suspended thread no core runs or holds, or their
    scheduling point's outgoing thread, the executing core's current thread
    at the entry (`savedRegsWrittenFree_schedPoint`,
    `suspendThreadOnCore_savedRegsWrittenFree`,
    `tcbResume_savedRegsKeptOffCore`,
    `schedContextConsumedOnCore_savedRegsWrittenFree`,
    `copyThreadSpacesZombie_savedRegsKeptOffCore`), so the whole
    capability-only dispatch keeps the census
    (`dispatchCapabilityOnly_savedRegsKeptOffCore`, every arm); since
    `v0.36.189` (ZA6.26) the IPC and notification arms write only threads
    blocked in IPC at the entry's start (the receive and send queues' heads,
    the bound thread and the notification's head waiter, the answered
    caller, the faulted thread; `offCoreFree_of_notReady`) or the caller,
    the yield writes the caller alone (`yieldOnCore_savedRegsWrittenFree`),
    the CSpace, registry, declassification and audit arms and the taint pass
    write no other thread's saved context, and the capability fault's
    delivery writes only the handler endpoint's receive head, so every
    routed arm, the checked dispatch, the checked entry and the ABI dispatch
    keep the census (`dispatchWithCapChecked_savedRegsKeptOffCore`,
    `dispatchSyscallChecked_savedRegsKeptOffCore`,
    `syscallEntryChecked_savedRegsKeptOffCore`,
    `syscallDispatchFromAbi_savedRegsKeptOffCore`); since `v0.36.190`
    (ZA6.27) the syscall entry reads the syscall number (`x7`) and its
    arguments from the frame it saves, and the export takes no argument
    (`lean_syscall_dispatch_cross_core()`); the entry admits only a frame
    taken from EL0 whose `x7` is a `u32`, failing closed with `.faulted`
    otherwise (`syscallEntryContextOrFaulted_ok`), so the dispatch's argument
    spill rewrites the caller's context with the words the save put there
    and keeps every core's bank match (`syscallEntrySpill_getTcb?`,
    `syscallEntrySpill_contextMatchesCurrentOnCore_iff`,
    `syscallEntrySpill_contextMatchesCurrentOnCore`); since `v0.36.191`
    (ZA6.28) every core's bank matches its current thread at every entry
    boundary.  Every other core's match holds after the syscall, reschedule,
    FP/SIMD, fault, unknown-syscall and timer entries
    (`syscallDispatchEntryState_preserves_contextMatchesCurrentOffCore`,
    `perCoreRescheduleEntryState_preserves_contextMatchesCurrentOffCore`,
    `fpAccessEntryState_preserves_contextMatchesCurrentOffCore`,
    `faultEntryState_preserves_contextMatchesCurrentOffCore`,
    `unknownSyscallEntryState_preserves_contextMatchesCurrentOffCore`,
    `perCoreTimerTickEntryState_preserves_contextMatchesCurrentOffCore`): each
    entry writes the saved registers of no thread current on another core
    (`currentSavedRegsKeptOffCore`), and the residency deferral restores the
    executing core's bank from the thread's saved context before it preempts
    a thread resident on another core, so the preemption writes back what it
    read and no saved register changes (`deferResidentElsewhere_savedRegs`,
    `settleResidencyOnCore_savedRegs`).  The executing core's match holds
    after a syscall
    (`syscallDispatchEntryState_preserves_contextMatchesCurrentOnCore`, and
    with the other cores
    `syscallDispatchEntryState_preserves_contextMatchesCurrentEveryCore`):
    every dispatch arm keeps the bank agreeing with the caller's saved context
    outside the return window x0..x5 (`bankAgree`,
    `syscallEntryChecked_bankAgree`), so the commit's staging of a returning
    caller makes it the match again, a caller that blocks is current nowhere,
    and a delivered capability fault vacates the core.
  - **The remote stall waits for the remote save** (`v0.36.174`, WS-ZA
    ZA6.11), as seL4's `remoteTCBStall` waits for the remote core to
    reschedule.  Each core's entry advances a save epoch inside the
    kernel-entry lock, after its commit, whose first stage saves the frame the
    core trapped with (`remote_stall::note_locked_entry_in`); the stall samples
    each changed core's epoch under the lock (`record_pending_save_in`); and
    the initiator's exit gate waits outside the lock, before it resumes
    anything, until each has completed an entry since, serving its own stall
    request and shootdown obligation while it polls
    (`await_remote_saves_in`), so every entry stays one atomic transition and
    two waiting cores cannot deadlock.  The model
    (`IPC/Invariant/RunQueueAgreement/RemoteSave.lean`) proves the stall set
    (`Concurrency.stallsOn`) holds every core the commit took a thread off
    (`Concurrency.stallsOn_of_taken`); the target is still vacated and holds
    the thread, or nobody, at its entry whatever other cores commit
    (`keptOnCore_of_stepCovers`, `vacatedHolding_of_keptOnCore`); its save
    writes the trapped frame into the thread's TCB
    (`saveCapturedTrapFrame_saves_resident`, and the syscall form rewound to
    the `SVC`); and every entry leaves its core holding no registers but its
    current thread's (`*EntryState_holdsOnlyCurrentOn`).
    `RemoteSaveObligation` states the HAL side.  Loom checks one initiator,
    two against each other and a three-core ring of stalls.  An invocation
    that touches no registers does not stall; any future invocation that reads
    or writes another thread's registers must first wait on the target's save
    epoch.
  - **Zero allocation.**  The unlinked path builds nothing and writes nothing:
    on the QEMU exerciser every scenario reads its pin, 0 for every syscall,
    tick and entry, at first call and steady state.
- **Thread and notification invocations write in place** (`v0.36.97`, WS-ZA
  ZA5.2 part 1).  Priority, maximum priority, affinity, fault handler, IPC
  buffer, CSpace and VSpace, suspend and resume run every check before any
  write (`RefusalCarrying.ofChecked`, each arm's `…_of_admitted` theorem), and
  notification bind and unbind write both objects in their slots.  The local
  reschedule never refuses: `handleRescheduleSgiOnCore` treats a candidate
  `switchToThreadOnCore` refuses as no candidate
  (`handleRescheduleSgiOnCore_eq_state`).  Each of the ten reads 0
  allocations.
- **Scheduling-context invocations write in place** (`v0.36.98`, WS-ZA ZA5.2
  part 2).  Configure is routed, its fifth word read from IPC-buffer overflow
  slot 0; it, bind and unbind run every check before any write and change
  the context and the thread in their slots.  A context names its one bound
  thread in a word (`SchedContext.boundThread`), a thread's binding is two
  words (`SchedContextBinding.ofCodes`), and a context's first refill is
  plain fields behind the `SchedContext.replenishments` view.  The suspend
  of a thread holding a bound context and the resume of a thread with a
  pending fault are admitted checks-first.  The
  entry captures a caller's overflow message words into a per-core buffer
  of (address, word) pairs and never writes model memory
  (`ffi_capture_user_words`, `overflowRuns`, `userWordAt`), and a core's TLB
  view holds each translation once (`tlbInsertOnCore_of_mem`).  Each of the
  five scheduling-context scenarios reads 0 allocations.  Since `v0.36.199`
  (ZA6.33) the suspend is total and is seL4-MCS's `suspend`: `cancelIPC`
  (the targeted endpoint dequeue `removeFromBlockingEndpoint`, the reply's
  `reply_remove_tcb` through `cutCancelledCallerHead`, the notification's
  in-place cancel), `tcbSchedDequeue`, `tcbReleaseRemove`
  (`releaseRemoveThread`), `schedContext_cancelYieldTo`, then `Inactive`.  It
  unbinds no context and returns no loan.  `suspendAdmitted` admits every arm
  (`suspendThreadOnCore_of_admitted`).  The resume follows seL4's `restart`
  and `schedContext_resume`: the context's `refillUnblockCheck`, a postpone
  onto the release queue when its refill is not yet due, and an enqueue only
  when the thread is then schedulable (`resumeContext`, `resumeSchedulable`);
  the single-core resume runs the same steps (`resumeThread`).  The donation
  routes write in place: a donating call, nested or across two home cores
  (`performCallDonating`, its release link migrated in its slot), and a
  reply or reply-receive whose frame heads the loaned context's stack
  (seL4's `reply_pop`: `returnDonatedSchedContextInPlace`,
  `popDonationSettledInPlace`, `replyTransferChecked_donated_inPlace`,
  `replyRecvOnCore_arm_delivered`).
  Since `v0.36.203` (ZA6.34) the final deletes that end a reply stack's
  callers write in place, as seL4-MCS's `reply_remove` does: a head reply's
  pops the loaned context back to its caller (`cancelHeadReplyCaller`), a
  middle reply's severs the stack at the frame, and a context's
  (`schedContext_unbindReply`) clears the head reply's upward link in its
  slot.  A rendezvous with a queue head that has a successor, a block behind a
  waiter, an endpoint's final delete with several waiters (`cancelAllIPC`) and
  the resume of a thread callers wait on build no cell.  The
  exerciser's third and fourth threads measure each at 0.
  Since `v0.36.204` (ZA6.35) the gate holds every kernel entry at 0 and a
  retype's carve at exactly its object's cells (`CLAUDE.md`, *A kernel entry
  allocates nothing*).  A core's run-queue buckets are a fixed array by
  priority, as seL4's `ksReadyQueues` is (`BucketTable`).  A capability copy
  writes the destination slot's own target cell (`CapTarget.copyOver`).  The
  audit-trail and interrupt-control targets carry one word
  (`CapTarget.authorityCode`, read by no check), so every target is a cell its
  record owns, and a copy or a mint of any rights or badge writes the slot's
  record and that cell in place.  A
  send of more than four words copies its overflow words from the sender's
  IPC buffer into the receiver's in place (`sendLongRoutedArm`,
  `performSendDeliveredLong`).  A signal, declassified signal or interrupt to
  a notification whose bound thread is blocked receiving delivers to that
  thread in place (`performSignalBoundDelivered`,
  `declassifySignalBoundPerform`), its removal guard read off the queue's end
  codes (`dualQueueRemovalEnabledCode`), and a downgrade writes its record over
  the trail (`declassifySignalRecord`).
  Since `v0.37.3` a signal, wait, receive, yield, invocation, audited call
  or five-word call of more than four words, a five-word call short of its
  fifth word, a refused message-info word and an unnamed syscall number each
  take a routed arm that refuses in the state it was handed
  (`RegisterRoutedSyscall.overflowed`, `.shortArgs`, `.refused`;
  `dispatchOverflowedCheckedR_eq`, `dispatchShortArgsCheckedR_eq`), not the
  decoded arm, whose `RefusalCarrying.ofKernel` keeps the pre-state alive
  and so copies each table the dispatch writes.  A long form's overflow
  slots lie on slot 0's page and at most the next (`firstPageSlots`); both
  pages are read and filled in place (`ipcBufferOverflowReadable`,
  `tlbFillIpcBufferInOnCore_eq`), so no long form takes the decoded arm for
  its page.  The router and the compiled decode read the message-info
  register as its word (`decodeMsgInfoWord_readReg`).  Since `v0.37.4` a
  call, reply or reply-receive of more than four words copies its overflow
  words into the receiver's buffer in place, seL4's `copyMRs`
  (`RegisterRoutedSyscall.callLong`, `.replyLong`, `.replyRecvLong`;
  `dispatchCallLongCheckedR_eq`, `dispatchReplyLongCheckedR_eq`,
  `dispatchReplyRecvLongCheckedR_eq`), a call or a long call that blocks with
  no receiver waiting writes in place, and a send or a call that transfers
  capabilities takes its own arm (`RegisterRoutedSyscall.transferring`,
  `dispatchTransferringCheckedR_eq`).  As in seL4, such a message's
  capabilities are looked up only at the rendezvous: one that blocks writes in
  place.  One of at most four words whose transfer transfers nothing writes
  the send or call rendezvous in place (`capTransferInert`: the receiver has
  no IPC buffer the kernel may write, or its buffer names no receive slot and
  the first extra capability is not one the transfer unwraps, so seL4's
  `transferCaps` stops at it; decided before any write from the sender's
  registers and the receiver's buffer, `senderTransferInertW`,
  `capTransferInert_sendCapRequest_of_W`).  The transfer runs after the
  rendezvous, which writes no CNode (`ipcBufferReadsAgree.getCNode?`), so it is
  the identity and reports zero (`receiveTransferCaps_of_inert`,
  `sendDispatchChecked_inPlace_inert`, `callDispatchChecked_inPlace_inert`);
  the receive that takes a blocked capability-carrying send of at most four
  words whose transfer transfers nothing writes in place too
  (`receiveTakeCaps_delivered`), as does the receive that takes a blocked short
  call (`receiveCallTake_delivered`).  Since `v0.37.7` a rendezvous of at
  most four words whose transfer installs into the receive slot or unwraps a
  capability to the endpoint writes in place too — a send or a call meeting a
  waiting receiver and the take of a blocked capability-carrying send or call
  (`performSendCapsDelivered`, `performCallCapsDelivered`,
  `performTakeCapsDelivered`, `performCallTakeCapsDelivered`): the rendezvous
  is written, then each of at most three capabilities is resolved, unwrapped
  or installed in place (`capTransferK`, proven equal to `receiveTransferCaps`
  by `capTransferK_eq`), then the receiver's frame is written with the
  transfer's report.  The transfer writes no thread's binding or IPC state
  (`receiveTransferCaps_keepsBindings`, `receiveTransferCaps_carriesThreads`),
  so the donation and priority hand-off it precedes read what the
  specification reads.  The receiver's side is read in the pre-state
  (`receiverCapTarget?`).  A granting reply of at most four words to an
  unfaulted caller that the reply wakes in place installs in place too
  (`performReplyCapsDelivered`, `replyTransferChecked_caps_inPlace`): the
  caller is woken and the server's priority chain walked, then the same loop
  runs on no endpoint, so nothing unwraps (`capTransferK_eq_at`), from the
  replier's request read off its own saved frame
  (`replyCapRequest_of_routedReply`).  Since `v0.37.8` the same holds at any
  length and for every reply shape: a capability-carrying send, call or take
  of more than four words runs the transfer in place and then the long frame,
  which copies the overflow words from the sender's IPC buffer into the
  receiver's (`performSendCapsDeliveredLong`, `performCallCapsDeliveredLong`,
  `performTakeCapsDeliveredLong`, `performCallTakeCapsDeliveredLong`); a
  granting reply on a donated reply object hands the loaned context back down
  its stack in place before the transfer (`performReplyDonatedCapsDelivered`,
  `replyTransferChecked_donatedCaps_inPlace`), and one to a caller recording no
  server returns the context no thread holds in place before it
  (`performReplyUnheldCapsDelivered`,
  `replyTransferChecked_unheldCaps_inPlace`); a reply of more than four words
  does each of these with the long frame (`performReplyCapsDeliveredLong`,
  `performReplyDonatedCapsDeliveredLong`, `performReplyUnheldCapsDeliveredLong`,
  `ReplyCapsLongDelivered.lean`).  These writes leave every buffer address,
  VSpace root and CNode the transfer reads where they were
  (`ipcBufferReadsAgree_replyDonationPopInPlace`,
  `ipcBufferReadsAgree_returnUnheldSchedContextInPlace`), and the transfer
  leaves the replier's overflow words where they were
  (`ipcWordReadsAgree_receiveTransferCaps`).  A granting reply-receive whose
  reply leg installs a capability writes in place too, in each shape that
  blocks in place: the reply's writes (and the donation pop, on a donated
  reply object or to a caller recording no server), then the transfer in
  place, then the receive's block, with the receive leg's guard and the pop's
  carried across the transfer (`receiveTransferCaps_reply_transferFrame`,
  `receiveGuard_of_transferFrame`; `performReplyRecvArmCapsDelivered`
  and, past four words, `performReplyRecvArmCapsDeliveredLong`;
  `ReplyRecvCapsFrame.lean`, `ReplyRecvCapsDelivered.lean`).  The arm runs
  them when its pre-state checks pass (`replyRecvCapsArmR_blocks_inPlace`,
  `replyRecvCapsArmR_donated_inPlace`, `replyRecvCapsArmR_unheld_inPlace`),
  so its general path is reached only when a check read before any write
  fails.  A reply-receive whose receive leg meets a waiting sender takes it
  in place after the reply leg (and its transfer, when it installs): the
  sender's message words are kept across the reply's writes
  (`SenderWordsKept`, `ReplyRecvTakeFrame.lean`), the take's guard is carried
  across them and the transfer (`storeReplyRendezvous_takeGuard`,
  `takeGuard_of_transferFrame`), and the composite is proven the
  specification's over every reply arm (`replyRecvOnCore_arm_takeDelivered`,
  `replyRecvOnCore_arm_takeCapsDelivered`, routed by `replyRecvArmTakeR` over
  `replyRecvTakeArmCode`).  The take writes the server's own frame out
  of line after its legs (`writeTakerFrame`), once the arm has released the
  server's register file, which it reads the reply from.  The long
  reply-receive on a donated reply object or to a caller recording no server
  writes in place too, inert and installing
  (`replyRecvOnCore_arm_deliveredLong` and their installing forms;
  `ReplyRecvBlockComposed.lean`).  A long reply or reply-receive answering a
  faulted caller answers it in place on each shape the short answer does, as
  seL4's `handleFaultReply` does, its restart words past the fourth read from
  the replier's IPC buffer (`performFaultAnswerLong`, `faultReplyWordLong`;
  `faultReplyTransferChecked_inPlaceLong` and its donated and unheld forms,
  `replyRecvTransferOnCore_arm_fault_inPlaceLong` and its donated and
  unheld forms; `LongFaultAnswerInPlace.lean`).  Since `v0.37.15` (WS-UC
  UC2) every in-place arm's store guard (`storeLeavesIndexAndTypes`) asks
  only that the key keep its kind (`storeKeepsKind`): the object-index set
  and the type table are ghosts, so no resize load can fail it.  With the default layout the router hands the decoded arm
  nothing (`registerRoutedSyscall_viaDecode`); the arm stays for a layout
  whose registers lie out of bounds or which has no message register.
  An IPC buffer is found through its page (`validateIpcBufferAddress` looks
  up `addr.pageBase`), so any 1024-byte-aligned buffer in a mapped, writable
  page is accepted, and it lies in that one page.
- **Address-space operations write in place** (`v0.36.112`, WS-ZA ZA5.4
  part 2).  The frame map and unmap, the instruction-cache unify and the
  page-table install and removal run every check before any write
  (`Kernel/VSpacePerform.lean`, `RefusalCarrying.ofChecked`, each arm's
  `…_of_admitted` theorem) and change the root, the frame, the page table and
  the capability's mapping record in their store slots (`storeVSpaceRootWith`,
  `storeFrameWith`, `storePageTableWith`, `storeCNodeWith`).  A root stored
  over a root of the same ASID leaves the ASID table as it is
  (`storeKeepsAsid`).  A ledger entry is read back from the root as stored,
  equal to the specification's since the page tables are unchanged.
- **Address-space reads and the shootdown round allocate only their data**
  (`v0.36.113`, WS-ZA ZA5.4 part 3).  The page-table walk reads, the descriptor
  stores and the memory-kind check compile to first-order forms
  (`@[csimp]`, each proven equal to its specification).  A shootdown round
  reads its descriptor and generation once and writes the per-core queue and
  acknowledgment vectors in place (`postShootdownRoundCoalescingOnce`,
  `beginShootdownRoundForOnce`, `drainShootdownsInWindowWhole`,
  `handleTlbShootdownReqOnCorePerCoreInWindowOnce`); each core's target list is
  a table built at image initialisation (`shootdownTargetsTable`); the commit
  seam keeps only the pre-state's round generation: its targets are the cores
  whose queue holds a descriptor in the commit's round window, so posting
  writes the queue vector in place (`shootdownPostedTargetsFrom`,
  `shootdownPostedTargetsOne`, `shootdownPostedOpsOfOne`).  The state keeps
  the cells the last round retired (`SystemState.shootdownDescriptorSpare`,
  `shootdownOpsSpare`, each logically one value), and a page unmap's round
  writes its queue, descriptor and operand over them
  (`tlbShootdownBroadcastPage`, proven equal to the coalescing broadcast), so
  an unmap allocates nothing (`v0.36.118`); the boot gives the shootdown record
  its own cells and seeds both spares (`withShootdownSparesSeeded`), so the
  first unmap after boot allocates nothing either.  The
  teardown's unmap of a live page is the frame unmap's in-slot writes where
  they are admitted (`unmapPageStateInPlace`,
  `Architecture/VSpaceUnmapPerform.lean`).
- **The physical-write ledger is a word buffer** (`v0.36.114`, WS-ZA ZA5.4
  part 4).  `SystemState.physicalWrites` is a `PhysicalWriteLedger`: a byte
  buffer of three-word entries (tag, address, value) with the write list as
  ghost state the buffer is proven to encode (`decodeLedger`).  A write stores
  its words in place (`SystemState.recordPhysicalWrite`); a seam hands the
  ledger to the HAL (`SystemState.drainedPhysicalWrites`) and drains it by a
  flag (`physicalWritesDrained`, `clearPhysicalWrites`), the next write starting
  the buffer over; the HAL performs the entries in order
  (`completePhysicalWrites_eq`).  `pendingPhysicalWrites` is the ghost list,
  empty once drained.  A mapped frame's capability teardown reads the mapping
  record as words (`cspaceDeleteTeardownAtFrame`, `mappedPageLiveWords`).
- **A capability's mapping record is words** (`v0.36.115`, WS-ZA ZA5.4 part 5).
  `Capability` holds the record a map wrote as `mapAsid`, `mapVaddr`, `mapEpoch`
  and the `mapped` flag, read through the `mapping` view and set by
  `withMapping`, as seL4's frame capability holds its mapped ASID and address.
  A map writes the words into the slot's own capability where it stands
  (`CNode.recordMappingCells`, proven equal to `CNode.recordMapping`).  The
  permission decode reads the word's bits inline (`PagePermissions.ofNatChecked`),
  and the initiator's drain of one page invalidation compares the operand's
  words with its view (`drainInitiatorPageOnCore`), leaving an untouched view
  where it is.
- **A core's TLB view reuses its entry cells** (`v0.36.116`, WS-ZA ZA5.4 part 6).
  Each core keeps the entries an invalidation removed from its view
  (`SystemState.perCoreTlbSpare`, logically one value per core, so no theorem
  reads it), as a hardware TLB keeps a fixed set of entries and marks an
  invalidated one free.  A fill writes its translation over a spare in place
  (`tlbFillOnCoreWords`, proven equal to `tlbFillOnCore`), and the drain of one
  page invalidation moves each covered entry and its list cell onto the spares
  (`tlbDrainPage`, proven equal to the filter).
- **An address space's mapping table reuses its entry cells** (`v0.36.117`,
  WS-ZA ZA5.4 part 7).  A VSpace root keeps the table entry an unmap erased
  (`VSpaceRoot.mappingSpare`, logically one value, so no theorem reads it), and
  the next map writes its mapping over it in place (`rootWithMappingCells`,
  proven equal to `rootWithMapping`).  The table places a given cell
  (`RHTable.insertCell`, proven equal to `RHTable.insert`) and erases by index,
  returning the cell it removed (`RHTable.eraseAt`, `rootWithoutMappingCells`,
  proven equal to `rootWithoutMapping`).
- **An address space's epoch table holds only live mappings** (`v0.36.117`).
  A root's mapping epoch for an address is erased with the address's
  translation (`VSpaceRoot.unmapPage`), so the table is bounded by the live
  mappings and no sequence of maps and unmaps grows the kernel heap.  The unmap
  keeps the erased epoch cell (`VSpaceRoot.epochSpare`) and the next map places
  its epoch in it (`rootWithEpoch_eq_cells`).  `vspaceMappingsWellFormed`
  carries both tables' `invExtK`, established at boot from `RHTable.vacant`.
- **Each table holds its own entries** (`v0.37.117`, WS-SX SX53.3 part 3.1,
  D101).  A page table (`PageTableObject.entries`) and an address space's top
  level (`VSpaceRoot.topEntries`) each carry 512 entries as one unboxed
  8192-byte array (`TableEntries`), 16 bytes an entry: the descriptor word,
  then the mapping epoch at a leaf entry or the child table's object at a table
  entry.  An array is built only at the carve and the boot
  (`TableEntries.fresh`), so none is shared and a write is in place
  (`TableEntries.writeEntry`).  The carve charges the array's heap run, three
  4 KiB pages, from one function mirroring the HAL's rounding
  (`kernelHeapCellBytes`).  Nothing reads the entries yet; 3.2 keeps them in
  step with the address space's maps.
- **A mapping epoch fits 64 bits** (`v0.37.117`, D101).  A map whose frame's
  counter would reach `2^64` is refused with `resourceExhausted`, after every
  check seL4 makes and before any write (`mapEpochRoomFor`, in
  `tagFrameMapping`, the remap's refusals and the in-place admission).  Every
  epoch handed out is below `2^64` (`tagFrameMapping_epoch_lt`), and an earlier
  epoch never equals a later one as a 64-bit word
  (`tagFrameMapping_word_fresh`).  Reaching the bound takes `2^64` maps of one
  frame.
- **A table is referenced from one place** (`v0.37.117`, D101).  Every slot an
  address space holds names a page table whose install record is that slot
  (`tableRefsRecorded`, l4v's `unique_table_refs` with `valid_vs_lookup`), so
  two slots naming one table are one slot (`tableRefsRecorded.unique`).  Kept
  by `pageTableMap`, `pageTableUnmap` and frame steps.
- **Every mapping has its tables** (`v0.37.118`, SX53.3 part 3.2).  In an
  address space with a table page, every translation's walk is complete: its
  level-1 to level-3 slots are present (`mappingsCovered`,
  `VSpaceRoot.walkComplete`), as seL4 maps a page only through the leaf table
  `lookupPTSlot` reaches.  The kernel's own boot root has no table page and is
  outside it.  `mappingsCovered` and `tableRefsRecorded` are each proved kept
  by: the map (`vspaceMapPage`, the live frame map and the remap, which map only
  where the walk is complete), the unmap and the live `.vspaceUnmap` arm,
  `pageTableMap`, `pageTableUnmap`, the finalisation's detach, the carve and
  the live `.untypedRetype` arm, `.cspaceDelete`, the zombie delete and the
  finalising revoke, and the boot's root-server stage
  (`installRootServer_preserves_mappingsCovered`,
  `installRootServer_preserves_tableRefsRecorded`), which installs the three
  tables on the walk to the IPC buffer before it maps the buffer.  They are not
  yet carried as part of a whole-kernel invariant bundle across every
  transition.
- **The checked boot establishes the table facts** (`v0.37.121`, SX53.3 part
  3.4).  The started stage (`bootFromPlatformCheckedStartedFor`, from
  `bootFromPlatform` through `linkBootCapabilities`) ends in a state meeting
  `mappingsCovered`, `tableRefsRecorded` and `tableEntriesAgree`
  (`bootFromPlatformCheckedStartedFor_mappingsCovered`,
  `bootFromPlatformCheckedStartedFor_tableRefsRecorded`,
  `bootFromPlatformCheckedStartedFor_tableEntriesAgree`).  Up to the
  root-server stage no page table exists and every address space holds no
  table (`tablesAbsent`, `bootFromPlatformChecked_tablesAbsent`); the
  root-server stage keeps the three facts and the linking writes derivation
  links alone.  Two boot refusals of trusted platform configuration make this
  hold, of the same kind as the checks beside them and not ABI changes: a
  configured root's top-level entries must all be invalid
  (`bootSafeUserVSpaceRootCheck`, read in place by `TableEntries.allInvalid`),
  and the kernel's boot root must carry no table page
  (`bootSafeVSpaceRootCheck`, `VSpaceRootNoTablePage`).  The idle-slot check
  reads a root's table slots and every top-level entry's object word
  (`vspaceRootReferencesReservedIdleSlot`).  The deployments decide their
  checks with each root's fresh entries read through
  `bootSafeObjectCheck_vspaceRoot_of_freshTop` and
  `bootObjectReferencesReservedIdleSlot_vspaceRoot_of_freshTop`, since the
  kernel cannot evaluate an entry array.  These are facts of the boot's
  result, the base case of the per-transition theorems, not a whole-kernel
  invariant.
- **The frame map's and unmap's footprints lock the leaf table** (`v0.37.122`,
  SX53.3 part 3.5.1).  seL4's map writes the page's entry in the leaf page
  table and its unmap invalidates it, so both footprints declare for write the
  table the root's level-3 slot names for the address (`leafTableAt?`):
  `lockSet_vspaceMap` always, the map's arm refusing before any write a root
  with no such table (`asidTranslationReady`), and `lockSet_vspaceUnmap` when
  the root holds one.  Each footprint, built from the root and leaf table
  resolved on the state the call is made in (which a remap's unmap keeps), is
  proved to hold for write the root, the leaf table, the frame and the frame
  capability's CNode (`vspaceMapFromFrameCap_footprint_covers`,
  `vspaceMapOrRemapFromFrameCap_footprint_covers`,
  `vspaceUnmapPage_footprint_covers`).  The leaf entry writes themselves are
  part 3.5.2, below.
- **The frame map and unmap write the page's leaf entry** (`v0.37.123`, SX53.3
  part 3.5.2).  seL4's map stores the page's PTE in the leaf page table
  (`storePTE`) and its unmap stores `InvalidPTE` there; `vspaceMapPage` now
  stores the root and then writes the leaf entry in place
  (`storeThenWriteEntry`, `writeSlotEntry` at level 4, index
  `leafEntryIndex`), the descriptor (`userPageDescriptorValue`) and a zero
  second word, and `vspaceUnmapPage` writes both words zero.  Every frame step
  built on them writes it too: the live frame map, the shootdown unmap, the
  remap and the teardown's unmap pass (`unmapPageState`), and the compiled
  forms (`vspaceMapStepAt`, `vspaceUnmapPerformAt`) write the same entry in
  place, joined to the specification by their `_of_admitted` and `@[csimp]`
  proofs, allocating nothing.  The root server's level-3 table holds the
  buffer's leaf entry (`rootServerTable`), as seL4's `map_it_frame_cap`.  The
  root-only write frame (`vspaceRootOnlyWrite`) is retired: every frame step
  concludes `vspaceObjectOnlyWrite`.  The table-entry agreement is kept over
  the new writes (`tableFactsKept`; its link clause by
  `tableLinkEntriesAgree_writeSlotEntry_leaf`, its leaf clause, part 3.5.3, by
  `leafEntriesAgree_storeRootThenLeaf`), and the frame
  steps' non-interference theorems take `tableLabelsFollowRoots` as a
  premise, which labels the leaf table as its address space, so a write to it
  is unobservable wherever the root is.
- **Leaf entries agree with the translations** (`v0.37.124`, SX53.3 part
  3.5.3).  `tableEntriesAgree` is the link agreement
  (`tableLinkEntriesAgree`, below) and the leaf agreement
  (`leafEntriesAgree`): for every address space with a table page, every
  translation sits at a page boundary, and every level-3 table the address
  space holds (a table one of its slots names) holds, at entry `j` of the
  slot at index `i`, the descriptor of the translation at page
  `i * 512 + j` (`mappingDescriptorWord`, the word the descriptor store
  `mappingStore?` writes) and a zero second word, and two zero words where
  the address space maps nothing (`VSpaceRoot.leavesAgree`), as seL4's page
  table holds the PTE of each frame mapped through it and `InvalidPTE`
  elsewhere.  The clause reads only the tables a root holds: a table the
  finalisation detached keeps its stale words, as seL4's `finaliseCap` leaves
  a detached table's memory, and is covered by the clear-record facts (it is
  never installed again until retired or rebuilt clear), not by the clause; a
  live root's translations beneath a detached table stay until the teardown's
  unmap pass, and no slot the root keeps reads them.  The second word of a
  leaf entry is the epoch's (part 3.5.4, below).  The clause is proved kept by every
  transition the link agreement is: the table install (given
  `mappingsCovered`, since a fresh leaf table covers no translation), the
  table unmap and the detach (given each root's well-formed translation
  table), the frame map, unmap, remap and epoch tag, the teardown's unmap
  pass, the retype (a carved root maps nothing), the finalising delete and its
  zombie and revoke loops, the root-server stage (its address space maps only
  the buffer, whose leaf entry the level-3 table holds, the buffer page
  aligned by `rootServerVAddrPlaced`) and the whole checked boot
  (`bootFromPlatformCheckedStartedFor_tableEntriesAgree`).
- **The leaf entry carries the mapping epoch** (`v0.37.125`, SX53.3 part
  3.5.4; seLe4n hardening beyond seL4, whose PTE has no epoch).  The epoch tag
  (`tagFrameMapping`) stores the root with the epoch beside the translation,
  writes the page's leaf entry in place with the translation's descriptor and
  the epoch in its second word, then advances the frame's counter; the
  compiled map (`vspaceMapPerformAt`) writes the same words through the
  in-place entry write, joined to the specification by
  `tagFrameMapping_eq_inSlot` and `vspaceMapFromFrameCap_of_admitted`,
  allocating nothing.  The leaf clause (`VSpaceRoot.leavesAgree`) states that
  every recorded epoch is a translation's, and that each level-3 entry's
  second word is the epoch the root records for that page
  (`mappingEpochWord`), zero where it records none, so (0, 0) still where
  nothing is mapped.  The clause is re-proved over every transition part
  3.5.3 covered; the tag keeps it at a root that maps the address
  (`tagFrameMapping_tableFactsKept`), which the map before it leaves.  The
  tag's projection theorem takes `tableLabelsFollowRoots`, which labels the
  leaf table it writes as the hidden root, and the map keeps the labels
  (`vspaceMapPage_preserves_tableLabelsFollowRoots`).
- **A frame map with no leaf table is seL4's failed lookup** (`v0.37.126`,
  SX53.3 part 3.6).  A frame map, or a remap, into an address space whose walk
  to the address stops short is refused before any write, as seL4's
  `decodeARMFrameInvocation` refuses it when `lookupPTSlot`'s `ptBitsLeft` is
  not the frame's page bits: `seL4_FailedLookup`, not the source's, with the
  missing-capability lookup fault and the bits the walk left
  (`mapWalkRefusal`, `asidWalkRefusal`, `VSpaceRoot.walkBitsLeft`; the arms
  answer through `mapWalkRefused` and `asidWalkRefused`, one constant result
  per branch, so the refusal allocates nothing): 39 where
  the level-1 table is missing, 30 where the level-2 table is, 21 where the
  leaf table is; 12 (`seL4_PageBits`) exactly where the walk is complete
  (`walkBitsLeft_eq_pageBits_iff`).  The reply's words are seL4's: `x2` 0
  (`wasSource`), `x3` 2 (`seL4_MissingCapability`), `x4` the bits, length 3
  (`mapWalkRefusal_errorFrame`); the label is the failed lookup's
  (`errorLabelBase` plus its discriminant until SX73).  The refusal reads
  only the table page and slots of the address space the caller's capability
  names (`asidWalkRefusal_congr`).
- **The physical-write ledger is provisioned at boot** (`v0.37.127`, SX53.3
  part 3.7.1).  The per-syscall ledger a committed transition records its
  physical writes in is a word buffer of `ledgerCapacity` = 1024 entries
  (`ledgerCapacityBytes`, 24 KiB), made once (`PhysicalWriteLedger.empty`,
  `empty_bytes_size`) and copied once into the installed state at boot
  (`PhysicalWriteLedger.fresh`, `size_fresh`); each seam marks it drained and
  the next write starts it over.  A write recorded with fewer than
  `ledgerCapacity` entries before it is stored where the buffer lies, which
  neither grows nor reallocates it (`size_pushWords_of_room`).  The delete
  loop's preemption check reads the same capacity: it stops before a unit
  when fewer than `deleteUnitLedgerMargin` = 512 entries remain
  (`deletePreemptAfter`, `deletePreemptAfter_false_room`).  The QEMU heap gate
  drives the largest single unit a delete runs, a level-1 table's final delete
  with its subtree installed and a page live beneath
  (`populated-table-delete-1`), the same with four pages beneath
  (`four-pages-table-delete-1`), each reading 0: after the detach the
  compiled finalisation unmaps the pages beneath in place, one at a time,
  each found as the first slot of the root's own translations holding an
  address beneath the table (`unmapBeneathLoop`), in the order the
  specification reads them off the root (`mappingsBeneathFrom`,
  `unmapBeneathLoop_eq`).  Every TLB shootdown round of the entry is
  posted over pools provisioned at boot to fixed sizes: a page round's
  descriptor over the page-descriptor pool (`pageCellOnto`), a queue's
  collapse to one full invalidate at 16 over the collapse descriptors
  (`collapseCellOnto`), the posted operands over the operand pool and the
  collapse operand cell (`postedOpsOver`); each drained cell goes back to its
  own pool (`routeCells`, `routeOpsCells`) and no pool is pushed past its
  size (`pushCellCapped_length_le`).  The growth path (`roomFor`,
  `growZeros`) stays in `pushWords` until every arm's write bound is proved
  (part 3.7.9) and `pushWords` takes a room proof (part 3.7.10).
- **Refusals answered without the specification** (`v0.37.128`, SX53.3 part
  3.7.2).  No compiled kernel entry runs a specification dispatcher
  (`dispatchInvocationBy`, `dispatchCopyBy`, `dispatchMintBy`): each routed
  invocation arm answers a refusal read from the state it was handed, or a
  constant, each reader proved equal to the refusal the specification
  answers (`SeLe4n/Kernel/RefusalReads/`), so a refusal holds no state shared
  and copies nothing.  The IRQ issue (`irqControlGet`) checks the line, then
  the destination slot (`cspaceDstRefusalAt`, seL4's `ensureEmptySlot`), and
  only then writes the line's signal state and the handler capability; its
  former order is a theorem (`irqControlGet_eq_signalThenInsert`).  The Tier 1
  check `SeLe4n.Testing.SpecificationDispatchUnreached` walks the compiled
  code from every export and initializer and fails on any path to a
  specification dispatcher or any body it cannot read; the QEMU heap gate
  drives one refusal of each kind, each reading 0.
- **The ghost run queue's links are a function** (`v0.37.131`, SX53.3 part
  3.7.4.1).  The compiled kernel keeps each thread's run-queue links in its
  TCB and each queue's ends in `RunQueueEnds`; the ghost queue they refine
  (`SchedulerState.runQueue`, `runQueueRefined`) holds its links as a function
  from threads to entries (`RunQueue.Links`), not a hash table, so no proof
  carries a table's well-formedness for them.
- **The interface registry is a sorted array** (`v0.37.132`, SX53.3 part
  3.7.4.2).  `InterfaceRegistry` holds at most `maxInterfaces` (64) entries in
  ascending id order, both carried in its type, and is read by binary search
  (`@[csimp] get?_eq_search`); the boot fills it and checks the bound
  (`bootInterfacesWellFormed`), and no Robin Hood table is left behind it, so
  `allTablesInvExtK` has three conjuncts.
- **The proof-only index set and type map are functions** (`v0.37.133`,
  SX53.3 part 3.7.4.3).  The object-index set is a `GhostSet ObjId`
  (`ObjId → Bool`) and the lifecycle type map a `GhostMap ObjId
  KernelObjectType` (`ObjId → Option KernelObjectType`), both inside
  `Erased` (`SeLe4n/Model/GhostMap.lean`); a write is the function rewritten
  at one key.  Neither carries a well-formedness predicate, so
  `allTablesInvExtK` is the object table's `invExtK` alone, the agreement
  `bookkeepingAgrees` keeps no table invariant for them, and no store,
  transition or information-flow theorem takes one as a hypothesis.  The
  Robin Hood set (`RHSet`), left with no user, is deleted.
- **A CNode is read whole from its slot array** (`v0.37.134`, SX53.3 part
  3.7.4.4).  The capability list a CNode's slots hold (`KernelObject.slotCaps`),
  the slot conjunction (`CNode.allSlots`), the boot CNode check
  (`bootSafeCnodeCheck`) and the slot-count bound (`CNode.slotCountBounded`,
  now `occupiedCount ≤ slotCount`) each walk `CNode.cells`, as seL4 walks a
  CNode's `cte_t` array, and none reads the ghost slot map whole.  The frozen
  CNode's radix tree is the slot array as it stands (`freezeCNodeSlots`), so
  `buildCNodeRadix`, the fold that rebuilt it from the hash table, and its
  configuration record are deleted; a slot reads the same capability from the
  live and the frozen CNode (`lookup_freeze_cnode_slots_some`,
  `lookup_freeze_cnode_slots_none`) with no uniqueness premise.
- **A CNode's slot map is read from its slot array** (`v0.37.135`, SX53.3
  part 3.7.4.5).  `CNode` keeps no ghost table: `CNode.slots` is
  `fun s => slotArrayGet cn.cells s`, so no CNode write carries an agreement
  proof, and a CNode is built from a `(slot, capability)` list
  (`CNode.ofSlots`, the last pair for a slot winning, slots past the radix
  width dropped).  `UniqueSlotMap` and the Robin Hood table's `filter` are
  deleted; `CNode.slotsUnique` states that every occupied slot lies within
  the slot array, and holds for every CNode (`slotsUnique_holds`).
- **A frozen map is a sorted key array** (`v0.37.136`, SX53.3 part
  3.7.4.6).  `FrozenMap` holds its keys in an array sorted by an injective
  word (`word`, passed by the builder: `ObjId.val`, `Priority.val`,
  `ThreadId.val`, `VAddr.val`) and its values beside them; `get?`, `set`,
  `contains` and `insert` find a key by the binary search the interface
  registry compiles (`SeLe4n.lowerBoundIndex`), and an absent key is inserted
  where the search stops, so the keys stay ascending (`ascending_insertAt`).
  No frozen map carries a Robin Hood index: `freezeMap` inserts a table's
  entries in turn, and the freeze lemmas read that fold
  (`freezeMap_get?_eq`, `freezeMap_data_size`, `freezeMap_keys_ascending`).
- **The object store has an interface** (`v0.37.139`, SX53.3 part
  3.7.4.7).  `SystemState.objects` has the type `ObjectStore`
  (`Model/ObjectStore.lean`): a lookup `objects[oid]?`, a write
  `objects.insert`, the store's well-formedness `objects.invExt`, a lookup
  after a write to the same id (`ObjectStore.getElem?_insert_self`) and to a
  different id (`ObjectStore.getElem?_insert_ne`), and a write keeping the
  store well-formed (`ObjectStore.invExt_insert`).  It is still the Robin Hood
  table underneath; the proofs move onto the interface before an array
  indexed by object id replaces the table.
- **Model and boot read the store through its interface** (`v0.37.138`,
  SX53.3 part 3.7.4.8).  The object-store proofs in `Model/` and
  `Platform/Boot` read a lookup after a write through the interface's lemmas,
  in bracket form; the interface also states that a write keeps the table's
  load bound (`ObjectStore.invExtK_insert`), that an update in place of a
  present object is the write of its new value
  (`ObjectStore.modify_of_getElem?`) and that it keeps the store well-formed
  (`ObjectStore.invExt_mapValueAt`).  The boot's empty store and the default
  state's store hold no object (`SystemState.bootEmpty_objects_getElem?`,
  `SystemState.default_objects_getElem?`).
- **Capability and Lifecycle read the store through its interface**
  (`v0.37.141`, SX53.3 part 3.7.4.9).  The interface states a lookup after a
  write as one case split (`ObjectStore.getElem?_insert`), after an in-place
  update (`ObjectStore.getElem?_mapValueAt`) and after a removal of the same id
  (`ObjectStore.getElem?_erase_self`).
- **IPC reads the store through its interface** (`v0.37.142`, SX53.3 part
  3.7.4.10).  `Kernel/IPC`'s lookup-after-write proofs use the interface's
  lemmas; the table's own mechanics stay until the swap.
- **The rest of the kernel reads the store through its interface**
  (`v0.37.143`, SX53.3 part 3.7.4.11).  Every object-store lookup-after-write
  proof in `Kernel/` now uses the interface; the per-root mapping tables, the
  run-queue tables and the table's own mechanics stay on the table.
- **Object ids are dense** (`v0.37.144`, SX53.3 part 3.7.4.12).  Every
  reserved id and every label range of a shipped deployment lies below
  `maxObjects`: sentinel `0`, boot VSpace root `1`, lower range
  `[2, 0x7002)`, idle threads `[0x7002, 0x7006)`, interrupt nodes
  `[0x7006, 0x7146)`, upper range `[0x7200, 0xE200)` (57,856 ids).  The boot
  refuses a range that ends past `maxObjects` (`objIdRangesPlaced`), and the
  pools keep the bound (`idPoolsPlaced.dense`).
- **The object store is an array indexed by id** (`v0.37.145`, SX53.3 part
  3.7.4.13).  `SystemState.objects : ObjectStore` holds one cell per id, so a
  lookup and a write each touch one cell, with no hash, probe sequence or
  load-factor reserve.  An insert past the array's capacity grows it to
  `max (2·capacity) (id+1)` cells; on a deployed state no insert does: every id
  the object index holds is below `maxObjects` (`SystemState.objectIndexBounded`,
  part of `bookkeepingAgrees`), the boot checks its own ids
  (`bootObjIdsIndexed`, the last conjunct of `objIdRangesPlaced`) and every id
  a retype draws lies in its pool's range (`idPoolsPlaced.windowObjId_lt`).  A
  retype's heap charge counts the grown array where its insert does not fit
  (`storeInsertGrowHeapBytes`, over a window `storeWindowGrowHeapBytes`).
  `invExt` keeps its name as the store's well-formedness (its count is the
  number of stored objects).  The Robin Hood table remains only as the per-root
  mapping maps, which 3.8 retires.
- **Every refusal is read exactly** (`v0.37.130`, SX53.3 part 3.7.3).  An
  insert at a present key never resizes (`RHTable.resizeDue`), so no admission
  asks that a table be found in place: the load conditions `findsInPlace` and
  `noResizeDue` are deleted with every hypothesis and conjunct that carried
  them.  Every split arm's refusal reader is
  `none` exactly where its checks pass, and a state neither admitted nor
  refused answers `illegalState` (`RefusalCarrying.ofCheckedRefusing`), so no
  such arm falls back to its operation's specification.  The IRQ handler's SetNotification
  refuses the states seL4's `irq_node` invariant excludes
  (`irqNodesWellFormed`), and the remap refuses a root table holding its
  address twice (`remapAddressHeldOnce`), which no table with no duplicate key
  does (`RHTable.keyOnlyAt_of_get?`).
- **Table links agree with installed tables** (`v0.37.119`, `v0.37.120`, SX53.3
  part 3.3).  Each address space's top level and each installed table hold, at
  each slot the root's table links name, the child table's descriptor and
  object, every other table entry is invalid, and every table installed nowhere
  has every entry invalid (`tableEntriesAgree`).  It is proved kept by exactly
  these transitions: the table install (`pageTableMap`), the table unmap
  (`pageTableUnmap`) and the finalisation's table detach
  (`detachPageTablesState`); the frame map, unmap, remap and epoch tag
  (`vspaceMapPage`, `vspaceUnmapPage`, `tagFrameMapping`,
  `vspaceMapFromFrameCap`, `vspaceUnmapPageWithShootdownAndIcacheBroadcast`,
  `vspaceMapOrRemapFromFrameCap`), and the teardown's unmap pass
  (`unmapLivePagesState`), the epoch tag keeping every table link
  (`tableLinksKept`) and the others writing besides only a leaf entry, which
  the agreement does not read (`tableFactsKept`);
  the retype (`untypedRetypeObject`, `untypedRetypeFromCap`), whose child at a
  fresh id is a clear table or a root with no slot and fresh top entries; the
  finalising delete and its loops (`finaliseDestroyedCapabilities`,
  `retireFinalisedObject`, `cspaceDeleteSlotFinalising`,
  `cspaceDeleteSlotZombie`, `cspaceRevokeCdtFinalising`), whose retire erases a
  page table only where no slot names it
  (`finaliseDestroyedCapabilities_retireUnnamed`); and the boot's root-server
  stage (`installRootServer`), whose builders write the entries of the tables
  they install (`rootServerTableLinks`, `rootServerTable`), as seL4's
  `create_it_pt_cap` stores each table's entry.  It is not a whole-kernel
  invariant: no transition beyond these is covered.  The whole checked boot
  establishes it (`bootFromPlatformCheckedStartedFor_tableEntriesAgree`,
  `v0.37.121`, SX53.3 part 3.4).  The install, the unmap and the detach each write the
  parent entry in place (`writeSlotEntry`); the detach clears one parent entry
  per detached table and leaves the orphan's entries and record stale, as
  seL4's `finaliseCap` clears nothing in a table it detaches (the ledger's page
  zero, `tablePageZero?`, is a seLe4n hardening beyond it).  The table install
  reads only a table installed nowhere, so a stale orphan is never installed
  again (`pageTableMap_refuses_recorded`), and a carve builds every table
  clear (`CarveRequest.object_pageTable_clear`).  Every table an address space
  holds carries the address space's label (`tableLabelsFollowRoots`), the
  page-table clause of `pasRefined` whose preservation is SX53.7's obligation;
  the projection theorems of the table install, the table unmap and the
  finalising delete take it as a premise.
- **A final delete retires only the kind its capability names** (`v0.37.118`).
  The retire target (`slotRetireTarget`) follows seL4's `finaliseCap`, which
  dispatches on the capability's type: a reply capability retires a reply, a
  CNode-slot capability a CNode, an ASID pool capability an ASID pool, and an
  interrupt handler capability only its node in the reserved range, whose
  retire clears the handler and writes no object (`slotRetireTarget_kind`).  A
  page table is retired only through its own final capability
  (`slotRetireTarget_pageTable`), after the finalisation has detached it, so no
  slot names the table the retire erases.
- **MMIO adapter**: `mmioReadByte`/`mmioWrite` in `Platform/RPi5/MmioAdapter.lean`
  validate device-region membership. `mmioWrite32`/`mmioWrite64`/`mmioWrite32W1C`
  validate the full byte range of the write (AF3-B: prevents boundary-spill into
  adjacent memory). `MemoryBarrier` inductive (DMB, DSB, ISB) models ARM64
  memory ordering. `mmioAccessAllowed` runtime contract predicate gates access.
- **TLB flush operations**: `tlbFlushByPage`, `tlbFlushAll`
  with state frame proofs for targeted invalidation.  The per-ASID flush is the
  released ASID's round (`asidReleaseRound`); the standalone `tlbFlushByASID`
  and `tlbFlushByASIDWithShootdown`, reached by no kernel path, were retired at
  v0.37.111.

### 8.10.1 Checked Send Capability Transfer (AH1 / H-01)

Prior to AH1, the checked `.send` path (`endpointSendDualChecked`) delegated to
`endpointSendDual` (without capability transfer), while the unchecked path
correctly used `endpointSendDualWithCaps`. This meant IPC messages sent through
the information-flow enforcement layer silently dropped capability transfer on
rendezvous.

**Fix**: `endpointSendDualChecked` now delegates to `endpointSendDualWithCaps`,
adding three parameters (`endpointRights`, `senderCspaceRoot`, `receiverSlotBase`)
and changing the return type to `Kernel CapTransferSummary`. Both checked and
unchecked `.send` paths now perform identical capability transfer semantics.
Since `v0.37.5` the receive slot is named by the receiver's IPC buffer, so the
`receiverSlotBase` parameter is gone from both paths.

**Proof impact**: 8 theorems updated across Wrappers.lean, Soundness.lean, and
Operations.lean (NI). The enforcement-NI bridge (`enforcementBridge_to_NonInterferenceStep`)
carries the updated signature. All proofs mechanically verified.

### 8.10.2 Device Memory Execute Permission Validation (AH1 / M-01)

`validateVSpaceMapPermsForMemoryKind` (SyscallArgDecode.lean) was defined and
tested but not wired into the `.vspaceMap` dispatch arm. Device memory regions
could theoretically receive execute permission through the syscall path (undefined
behavior on ARM64).

**Fix**: The `.vspaceMap` dispatch in `dispatchCapabilityOnly` now calls
`validateVSpaceMapPermsForMemoryKind` after decode and before mapping. Device
regions with `perms.execute = true` return `.error .policyDenied`.

### 8.10.2a Frames: `.vspaceMap` maps only memory the caller holds (WS-BP BP7.1, v0.36.4)

Before `v0.36.4` MR2 of `.vspaceMap` was a raw physical address, so a writable
capability to one's own VSpace root was authority over every page of physical
memory — the kernel image, other address spaces and device windows included
(severity High; closed in the cut that reported it).  The model now carries
seL4's memory-as-authority kind: `FrameObject` (`base : PAddr`, `isDevice`,
`lock`; well-formed when `base` is page-aligned) is the ninth kernel object
(`KernelObjectType.frame`, retype tag `8`), locked at `LockKind.page`.

- **ABI**: MR2 is the address of a frame capability in the caller's CSpace
  (`VSpaceMapArgs.frame : CPtr`), resolved with `.read`
  (`resolveVSpaceMapFrame`); the page installed is the frame's own `base`.
  Since WS-SX SX6.3 the call has seL4's `ARMPageMap` shape: the *invoked*
  capability is the frame, the words are vaddr, rights (`CanWrite` bit 0,
  `CanRead` bit 1) and VM attributes (`PageCacheable` bit 0, `ExecuteNever`
  bit 2) (`decodePageMapArgs`, `pagePermissionsOfWords`), and the VSpace root
  is extra capability 0, whose own ASID names the address space — there is no
  ASID word.  `resolvePageMapOperands` follows seL4's order: a missing extra
  capability is `.truncatedMessage`, a root slot that is empty or holds no
  VSpace root is `.invalidCapability 1`, an unbound ASID `.asidNotBound`, a
  root that is not the ASID's bound root `.invalidCapability 1`, an address
  past the user window `.invalidArgument 0`; the rights and attributes words
  are then masked by the invoked frame capability's rights (WS-SX SX44,
  `maskedPageMapRights` and `maskedPageMapAttr`, seL4's `maskVMRights` and
  `makeUserPagePTE`'s `cap_read`: write survives only through a capability
  with read and write, and a capability without read maps the page
  kernel-only and execute-never), and the masked request, if writable and
  executable, is refused `.policyDenied` (`vspaceMapArgsOfWords`).  So a
  writable and executable request through a read-only capability masks to
  read-execute and is admitted, as in seL4.  A remap on a frame capability
  whose mapping is live answers `.invalidCapability 1` for another address
  space and `.invalidArgument 0` for another address (`vspaceRemapRefusal`).
- **Rights**: neither Page_Map nor Page_Unmap asks a right of the frame
  capability (`syscallRequiredRight` is `none` for both, as seL4); the mask
  above bounds the mapping by the capability's rights, so a writable mapping
  is made only through a capability with `.write`
  (`maskedPageMapRights_write`; `frameMappingAdmissible`'s own write check is
  kept, unreachable after the mask).  A device frame maps neither executable nor
  cacheable, and a RAM frame maps cacheable or not at all (`.policyDenied`) —
  `frameMappingAdmissible`, with `frameMappingAdmissible_cacheable_iff_ram` the
  statement that an admitted mapping's cacheability *is* the frame's kind.  The
  last clause is `v0.36.32`'s: the kernel writes RAM (the carve's scrub, a
  delivered message register) through its cacheable identity map, so an
  uncached user alias of the same page is a mismatched-attribute alias (ARM ARM
  B2.8) that could observe the page's previous contents after the scrub.
- **Per-frame W^X, sticky (WS-SX SX43, D72, v0.37.73)**: a frame carries a
  mode, two flags (`FrameObject.writeMode`, `FrameObject.executeMode`):
  unset, write or execute.  The first mapping that grants write or execute
  sets its flag (`FrameObject.withMappingMode`, in
  the same frame write that advances the frame's mapping epoch,
  `tagFrameMapping`), and nothing clears it while the frame exists: a retype
  makes a frame unset, and no unmap, table unmap, teardown or delete writes
  a frame.  Page_Map refuses a mapping granting the right the mode excludes
  (`FrameObject.modeConflicts`, the last check of `frameMappingAdmissible`, so read
  before any write on the fresh map and on the remap) with seL4's rights
  refusal for an invocation, `seL4_InvalidCapability` on the invoked frame
  capability (`.invalidCapability 0`; `decodeInvocation`, `objecttype.c`).
  The compiled fresh-map arm answers the frame's refusals on the call's own
  state (`vspaceMapOrRemapFromFrameCap_of_frameRefused`), as the remap arm
  answers its own, so the refusal holds no state and allocates nothing.
  So a frame mapped writable, unmapped and mapped executable is refused until
  it is retyped — seLe4n hardening beyond seL4's ABI, which masks rights and
  refuses nothing here.  The frame lock was already a write member of
  `lockSet_vspaceMap`, so the footprint is unchanged: at most six members (`lockSet_vspaceMap_size_le`).  The invariant is
  carried in the proof-layer bundle's 18th component: every live mapping is
  recorded on a capability to a frame whose mode admits the mapping's rights
  (`SystemState.mappingRecordedAt`, `FrameObject.modeAdmits`), so it is preserved by
  every step that keeps `liveMappingsRecorded` (Page_Map, Page_Unmap,
  PageTable_Unmap, every teardown, retype and reset).  From it: no mode admits
  both a writable and an executable mapping
  (`FrameObject.modeAdmits_not_execute_of_write`); a writable and an executable
  mapping of one page, in one address space or two, are recorded on two
  different frames (`liveMappingsRecorded.writable_executable_distinctFrames`);
  and on a state whose frames own distinct pages
  (`SystemState.framesOwnDistinctPages`, a premise, not yet a bundle
  invariant) no page is mapped writable and executable at once
  (`liveMappingsRecorded.pageWxExclusive`).  Per-mapping W^X
  (`wxExclusiveInvariant`) stays.
- **Composition**: `vspaceMapFromFrameCap` is the arm past its address-space
  check; `dispatchWithCapChecked_vspaceMap_requires_frame_cap` and
  `dispatchWithCapChecked_vspaceMap_maps_frame_base` state the two claims.
- **No other source of memory authority**: every object is carved
  (`v0.36.125`; the in-place retype is retired), the boot refuses a configured
  frame (`bootSafeObject`), and the destroy cleanup refuses a frame
  (`.revocationRequired`) — a frame's memory returns through its untyped (the
  reset, below), as in seL4.
- **The untyped carve** (`v0.36.5`, `.untypedRetype`, syscall 36): the one
  source of frames.  `untypedRetypeObject` (at `.frame`) carves the next page of an untyped
  the caller holds `.retype` on — its untyped stage (`UntypedStage`) at
  `untypedNextFrame ut idx` (the base is the untyped's own region base plus
  the invoked capability's free index `idx`, so the frame lies inside the
  untyped's memory and is
  page-aligned: `untypedNextFrame_of_retype_ok`), zeroes a RAM frame's page
  before any capability to it exists (`carveZeroFrame`; a device frame is not
  scrubbed, since writing a device register is not zeroing), installs a
  read/write/grant frame capability in an empty slot of a CNode the caller
  holds `.write` on, and records a `.retype` derivation edge from the
  untyped's slot, so revoking the untyped reaches the frame capability.
  The carve admits a device untyped for memory-backed kinds only.
  The arm preserves `ipcInvariantFull`
  (`untypedRetypeObject_preserves_ipcInvariantFull`) and declares a
  seven-member lock footprint (`lockSet_untypedRetype`: the new object's key
  under the kind it will hold — `carvedObjectLock` — and, since `v0.36.124`,
  the authority capability's CNode in write mode, since the carve advances
  that slot's free index).
  Since `v0.36.120` the carve asks the destination slot's refusals
  (`cspaceDstRefusal`) of the state it was handed before it writes anything,
  as seL4's `decodeUntypedInvocation` checks the destination slots before
  `invokeUntyped`, so a request refused for both its slot and its untyped
  reports the slot; the dispatcher runs it as a check and a perform
  (`untypedRetypeAdmittedAt`, `untypedRetypePerformAt`), the new key is stored
  one table at a time (`storeFresh`) and the capability is written over the
  slot's record (`CNode.insertObjectCap`), so a retype allocates only the new
  object's own cells, as seL4 charges the object to its untyped.
  Since `v0.37.2` (WS-UC UC1) the allocation exerciser pins each kind's cells
  and their bytes (`carve_cells`, `scripts/qemu_exerciser_lib.sh`).  Every
  carve's cells include 5 bookkeeping cells (120 bytes: the index row, the
  index set and the type table), the object-table entry (2 cells, 48 bytes) and
  the child record (2 cells, 56 bytes); the per-kind table is
  `docs/planning/UNTYPED_BACKED_CELLS_PLAN.md` §5.  The kinds the gate holds to
  a carve and a delete are derived from `decodeUntypedRetypeArgs`.
- **Child untypeds** (`v0.36.8`, BP7.1 slice 4a): MR0 carries the object's
  size as a power of two in bits `[8, 64)` beside the type tag (seL4's
  `size_bits`); `carveRequestOf?` accepts `.frame` at size `0` and `.untyped`
  at `[minUntypedSizeBits, maxUntypedSizeBits] = [12, 47]`, and refuses the
  rest with `.invalidArgument`.  One carve, `untypedRetypeObject` over a
  `CarveRequest`, makes both: a child untyped is `untypedNextChild` — the
  region at the invoked capability's free index, of its kind, **parent
  stamped** — handed
  back with read/write/retype (`untypedCapability`) and not written
  (`untypedNextChild_of_retype_ok`, `untypedRetypeObject_ok_untyped`).
  Page-table objects are slice 4b (registered in `docs/REGISTERED_DEBT.md`
  table B).
- **The free index is in the capability** (`v0.36.124`, WS-ZA ZA5.4 part 13):
  seL4's `capFreeIndex`.  `Capability.freeIndex` is the offset of an untyped
  capability's next carve, and `UntypedObject` has no watermark.  The carve reads
  the invoked capability's index, allocates there (`UntypedObject.allocate idx`)
  and advances the slot's index in place (`setCapFreeIndex`).  Deriving an
  untyped capability follows seL4's rule on every path — `.cspaceCopy`,
  CDT-tracked `.cspaceMint` and IPC capability transfer
  (`ipcTransferSingleCap`).  It is refused while the source slot has a
  derivation child (`untypedDeriveRefused`, `.revocationRequired`; seL4's
  `ensureNoChildren`).  Otherwise the derived capability takes the source's
  index and the source is set full (`untypedSourceSetFull`, seL4's
  `setUntypedCapAsFull`), so only the derived capability carves from then
  on.  A refused transfer stops the transfer: capabilities already installed
  stay, and the rest report `.noSlot`, as seL4's `transferCaps` breaks.  The
  untyped invariants are stated over capabilities, as seL4's `untyped_inc`:
  every naming capability's index is valid (`untypedFreeIndexInvariant`) and
  above every child (`untypedChildrenBoundsInvariant`), and of two slots
  naming one untyped one is full (`untypedSoleCarverInvariant`).  Boot
  capabilities start at index 0 (`bootSafeCapCheck`), and boot refuses a
  configuration that names one untyped through two capabilities
  (`untypedCapabilitiesUnique`, `PlatformConfig.wellFormed`'s ninth conjunct).
  The free index is derivation metadata beside the link words: every write of
  it holds `stateLevelLock` in write mode.  Copy and mint declare the source
  CNode in write mode, and the carve declares its authority CNode in write
  mode.
- **The untyped reset** (`v0.36.6` to `v0.37.32`, `.untypedReset`, syscall
  37) is retired at `v0.37.33` (WS-SX SX7.1). seL4 has no separate reset
  invocation: `Untyped_Retype` through a capability with no derivation child
  resets the untyped (`resetUntypedCap`), as the carve below does. Code 37 is
  reserved (`SyscallId.retiredNumbers`).
- **The retype resets a childless capability** (`v0.36.154`, WS-ZA ZA5.4
  part 41): seL4's `decodeUntypedInvocation`, where a capability whose
  `ensureNoChildren` succeeds is carved from free index 0.  The carve starts at
  `retypeFreeIndex` — the invoked capability's free index while its slot has a
  derivation child (`hasCdtChildren`), and 0 otherwise — and rounds it up
  (`alignedCarveIndex`).  A carve that resets also makes the reset's extra
  refusal (`retypeResetAdmitted`, `.revocationRequired`): an untyped whose child
  list still records a carved object is not carved from 0 over it.  The
  decision is one read of the slot's first-child word and one of the untyped's
  child list, made with the carve's other checks before any write
  (`untypedStageAdmitted`, `untypedRetypeObject_of_admitted`).  Through a
  childless capability the carve is therefore the reset's rewind followed by
  the carve.  The carve's theorems are stated over that index
  (`untypedStage_ok_decompose`, `untypedStage_ok_resetAdmitted`,
  `retypeFreeIndex_cases`); `untypedStage_preserves_untypedMemoryInvariant`
  reads the derivation tree's shape for the reset case
  (`untypedOthersFull_of_childless`, shared with the reset), and the capability
  bundle's preservation reads `untypedStage_authority_noUntypedBelow`.
- **A frame capability owns the mapping it made** (`v0.36.7`, closing the
  divergence slice 3 registered: a revoked frame capability's mapping used to
  persist until the reset).  `Capability.mapping : Option FrameMapping` is
  seL4's `capFMappedASID` / `capFMappedAddress`: `.vspaceMap` records the
  mapping on the capability that made it (`cspaceRecordFrameMapping`).  A
  capability whose recorded mapping is still live (`capabilityMappingLive`) is
  remapped, as seL4's `Page_Map` does (since `v0.37.10`), when the call names
  the ASID and the address it records: the unmap of that address, then the
  fresh mapping with the new rights (`vspaceMapOrRemapFromFrameCap`).  Every
  refusal is decided before the unmap writes, in the order of seL4's
  `decodeARMFrameInvocation` (`vspaceRemapRefusal`): the ASID's root
  (`.asidNotBound`), the page alignment (`.alignmentError`), the record's ASID
  (`.invalidCapability`) and address (`.invalidArgument`), the walk
  (`.translationFault`), then this kernel's own checks in the fresh map's
  order; a refused remap changes nothing
  (`vspaceMapOrRemapFromFrameCap_of_remapRefused`), and either half refusing
  refuses the call.  The fast arm reads the same refusals and the in-place
  conditions (`vspaceRemapInPlaceAt`), then runs the unmap and the map in
  place (`vspaceMapOrRemapFromFrameCap_of_remapAdmitted`), the map admitted on
  the state the unmap leaves (`vspaceMapAdmittedAt_of_remapInPlace`); a copy and an IPC transfer
  insert `cap.withoutMapping` (seL4's `deriveCap`).  The live `.cspaceDelete`
  and `.cspaceRevoke` arms are `cspaceDeleteSlotFinalising` /
  `cspaceRevokeCdtFinalising`: the destroying step, then the removal of every
  mapping a destroyed capability recorded through the `.vspaceUnmap` arm's
  own transition.  Neither refuses after its writes (since `v0.36.110`): on a
  state with every mapping table well formed and every root resolved by its
  own ASID (`teardownWellFormed`, the VSpace bundle's `vspaceMappingsWellFormed`
  with the object and ASID tables' invariants) no recorded page survives, a
  theorem rather than an `.illegalState` check afterwards, and a delete whose
  CNode exists is its writes (`cspaceDeleteFinalisingPerformAt`), run through
  `RefusalCarrying.ofChecked`.  Since `v0.36.111` the revocation is seL4's
  `cteRevoke`: a loop of those finalising deletes over the source's first
  child (`deleteLoopK`'s revoke phase, since `v0.37.116`), so each destroyed capability's page is
  removed by its own delete and there is no batch teardown after a traversal.
  Payoffs, on a well-formed state: `cspaceDeleteSlotFinalising_ok_unmapped`,
  `cspaceRevokeCdtFinalising_ok_unmapped`, `finaliseDestroyedCapabilities_ok_tables`.  A stale record — its address
  unmapped through a VSpace capability — removes nothing unless the address
  maps the same frame's page again (seL4's `unmapPage` paddr comparison).  A
  CNode holding a recording capability is refused an in-place retype
  (`CNode.holdsFrameMappingRecord`), the boot refuses a configured record
  (`bootSafeCapCheck`), and the frozen delete refuses what it cannot
  finalise.  `lockSet_cspaceDelete` names the unmapped VSpace root and
  `lockSet_vspaceMap` the frame capability's CNode and the frame.  Since
  `v0.36.150` every live mapping is recorded
  (`SystemState.liveMappingsRecorded`, `Model/MappingRecords.lean`, the 18th
  `proofLayerInvariantBundle` conjunct): every translation a root holds with a
  mapping epoch is recorded, with that ASID, address and epoch, on a capability
  in some slot to a frame whose base is the translation's page.  The boot
  establishes it (its roots carry no epoch,
  `SystemState.liveMappingsRecorded_of_epochsVacant`); a write that keeps each
  object's kind and mapping view keeps it
  (`SystemState.liveMappingsRecorded.of_kindPreservingWrite`); and the map, the
  unmap, the instruction-page unify, the page-table writes, copy, mint, move,
  the reply-cap mint, the reset, the finalising delete, the revocation and the
  zombie delete are proven to keep it
  (`vspaceMapFromFrameCap_preserves_liveMappingsRecorded`,
  `cspaceDeleteSlotFinalising_preserves_liveMappingsRecorded` and their
  siblings, `Kernel/MappingRecordPreservation.lean` and
  `Capability/Invariant/Preservation/MappingRecords.lean`).  Since
  `v0.36.151` every step of the IPC paths (with their capability transfer), the
  thread, scheduling-context, notification, service, audit and
  declassification arms, the scheduling point, the timer tick, the fault
  delivery and the retype keeps it too, each a `MappingStage`
  (`Kernel/MappingRecordStage/*.lean`: from a state whose store keeps its table
  invariant, a step reaching one that keeps it and the records; stages compose
  with `MappingStage.trans`).  The carve stores its child at a key no object
  held, and a carved root holds no epoch
  (`SystemState.liveMappingsRecorded.of_freshObject`).  Since `v0.36.152` the
  invariant also says that no thread's space slot holds a capability recording
  a mapping (`SystemState.threadSlotsRecordNoMapping`, its second half beside
  `liveMappingsWitnessed`): the boot refuses a configured record
  (`bootSpaceSlotCapsSafe`), a carved thread's slots are empty, and every
  proven step keeps each thread slot's capability or writes one recording
  nothing (`SystemState.threadSlotsDrawnFrom`).  So the thread-space set, which
  overwrites a thread slot's old capability without unmapping, keeps the
  records: the capability it overwrites recorded nothing, the copy it writes
  (`TCB.spaceCopyOf`, as seL4's `deriveCap`) records nothing, and the retire
  after it erases an object no slot names
  (`copyThreadSpacesZombie_preserves_liveMappingsRecorded`,
  `Capability/Invariant/Preservation/SetSpaceMappingRecords.lean`).  Since
  `v0.36.153` the dispatchers and every committing kernel entry keep it: the
  capability-only, capability and syscall dispatchers, checked and unchecked
  (`Kernel/MappingRecordStage/Dispatch.lean`), and the syscall, suspend, timer,
  reschedule, fault, unknown-syscall and FP/SIMD entries
  (`Kernel/MappingRecordStage/Entry.lean`), each a `MappingStage`.  The map,
  the unmap, the deletes and the space set read the capability invariants and
  the teardown's well-formedness (`MappingArmPremises`) on the state they run
  on, which is the dispatcher's, since its lookups and decodes write nothing;
  the syscall entry reads them off the state it starts from and carries them
  across its register spill, trap-frame save, IPC-buffer words and TLB fill.
  Both follow from `proofLayerInvariantBundle` and the kernel records
  (`SystemState.kernelRecordsSound`, whose first conjunct is the teardown's
  well-formedness; `MappingArmPremises.of_kernelRecordsSound`), so the syscall
  entry keeps every live mapping recorded from those two
  (`syscallDispatchEntryState_preserves_liveMappingsRecorded`).
- `decodeVSpaceMapArgsChecked` is retired with the physical-address operand
  it bounded; the PA-width bound on the frame's `base` is
  `vspaceMapPageCheckedWithFlushFromState`'s.
- **A VSpace root is never created in place** (`v0.36.9`).  A translation
  table is memory, so `KernelObjectType.memoryBacked` holds of `.vspaceRoot`
  and the in-place retype's admissibility guard refuses one (`.illegalState`).
  Until then the retype built a root at ASID `0` — the boot VSpace root's — and
  nothing checked the ASID was free, so `storeObject` moved the ASID table's
  entry to the caller's root while the owner's was still stored:
  `vspaceAsidRootsUnique` and `asidTableConsistent` were false on a state an
  ordinary retype capability reached, and `resolveAsidRoot 0` named the
  caller's root.  Which kinds a **device** untyped may back is a separate
  question (`KernelObjectType.deviceBackable`: untypeds and frames), because a
  table must be RAM.  A root's carve from an untyped, with a fresh ASID and a
  physical table base, is slice 4b's (next item).  The in-place retype is
  retired at `v0.36.125`, and its witness (`tests/VSpaceCapabilityBindingSuite.lean`
  §5h) with it.
- **...nor destroyed in place** (`v0.36.35`).  The pre-retype cleanup
  (`lifecyclePreRetypeCleanup`) refuses a VSpace-root target with
  `.revocationRequired`, as it refuses a frame, a page table and an untyped:
  it was the identity there, so an in-place retype replaced a live root while
  the threads running in it, its installed page tables and the hardware
  translation all went on naming it.  A root's memory returns through the
  untyped it was carved from.  The cleanup's refusal is kept for the finalising
  delete; the in-place retype that ran it is retired at `v0.36.125`
  (`tests/SmpTlbShootdownSuite.lean` §4.9 drives the cleanup directly).
- **An address space is carved memory** (slice 4b, `v0.36.10`).
  `.untypedRetype` at the VSpace-root tag (size `0`) carves a root from a RAM
  untyped: one page, zeroed, which is its top-level table
  (`VSpaceRoot.tableBase`, `untypedNextVSpaceRoot`), unassigned since
  `v0.37.108` (ASID 0, bound by `seL4_ARM_ASIDPool_Assign`; until `v0.37.107`
  it took the least free ASID of a global scan), with a read/write capability (`vspaceRootCapability`).  A boot-configured
  root has `tableBase = none`.  Since `v0.36.149` a carved root leaves the store
  when its final capability is deleted (`retireRecordedObject`, §8.6), which
  releases its ASID with one acknowledged `.aside1` round (`asidReleaseRound`);
  the reset retires nothing.  Payoffs:
  `untypedRetypeObject_ok_vspaceRoot`, `untypedNextVSpaceRoot_of_retype_ok`.  Open: a boot-configured root has no table
  page (intermediate page tables landed at `v0.36.12`, below).  Witness: §5i.
- **A thread runs in a carved address space** (`v0.36.11`, `.tcbSetSpace`,
  syscall 38, `.write` on the target TCB — seL4's `TCB_SetSpace`).
  **A thread's roots are capability slots** (`v0.36.122`, WS-ZA ZA5.4 part 12):
  a TCB holds its CSpace and VSpace roots as two slots of its own
  (`TCB.spaceCells`, with their derivation-link words `TCB.spaceLinks`), seL4's
  `tcbCTable` and `tcbVTable`.  They are derivation nodes like a CNode's slots,
  read and written through the object-slot dispatch (`KernelObject.slotCap`,
  `Model/ObjectSlots.lean`), and `TCB.cspaceRoot` / `TCB.vspaceRoot` are reads
  of them (the sentinel when a slot is empty).  So the delete, the revocation
  walk and the retype cleanup (`detachTcbSlots`) reach a thread's slots.
  `copyThreadSpaces` sets the two slots of a suspended thread and nothing else,
  each as seL4's `invokeTCB_ThreadControl` does (`threadSlotCopied`): the slot's
  old content is deleted through the slot delete (its capability cleared, its
  node spliced out of the tree), then the capability the source slot holds is
  inserted with rights = the source's rights ∩ the root's rights
  (`TCB.cspaceRootRights`, `TCB.vspaceRootRights`) and no badge, with the
  derivation edge from the source slot (`.copy`).  Revoking the source, or any
  ancestor of it, therefore empties the thread's slot.  The roots are extra
  capabilities 1 and 2, the fault endpoint extra capability 0, each resolved
  to its slot in the **caller's** CSpace by `resolveSetSpace`.  No right is
  asked of either root capability, as seL4's `decodeSetSpace` asks none (its
  CNode and VSpace capabilities carry no rights): the installed copy keeps only
  the source's rights, it is never invoked, and a CNode capability of any
  rights already lets its holder reach every slot below it (the CSpace walk,
  a CNode operation's source root and the receive path read no right of a
  CNode capability).  Each source is re-checked against the store for its kind
  (`cspaceRootSourceAdmitted`, `vspaceRootSourceAdmitted`), and every check
  precedes every write.  Suspended
  means the stored flag is `.Inactive` **and** `inferThreadState` classifies
  the thread so — a stale flag cannot admit a running thread
  (`copyThreadSpaces_refuses_active`).  Payoffs: `copyThreadSpaces_ok_tcb`,
  `resolveSetSpaceAt_ok_sources`, `copyThreadSpaces_preserves_ipcInvariantFull`,
  `copyThreadSpaces_preserves_capabilityInvariantBundle` (completeness,
  acyclicity and `cdtLinksAgree`), `copyThreadSpaces_preserves_projection`;
  footprint `lockSet_tcbSetSpace`.  Witness: §5j, which also revokes a
  set-space source and sees the thread's slot emptied, and revokes the untyped
  and sees the carved root's copy go with it.
- **Intermediate page tables** (`v0.36.12`, `.pageTableMap` syscall 39 and
  `.pageTableUnmap` syscall 40, `.write` on the page-table capability — seL4's
  `seL4_ARM_PageTable_Map` / `_Unmap`; `Architecture/PageTableInstall.lean`).  A
  page table (`KernelObject.pageTable`, retype tag 9) is carved like a frame: one
  zeroed RAM page, never device memory, never created in place.  `pageTableMap`
  installs it in the address space MR0 names (a `.write` capability in the
  caller's CSpace) at the **shallowest level the walk to MR1 is missing**
  (`VSpaceRoot.missingLevel?`), writing the table's `installedIn` and the root's
  `tables` slot together; it refuses a table with an install record, live or stale (since v0.37.114, seL4's `capPTIsMapped`), a boot-configured
  root, an address past `2^48` and a complete walk (`.targetSlotOccupied`, seL4's `seL4_DeleteFirst`).
  `pageTableUnmap` is seL4's `performPageTableInvocationUnmap` (since
  `v0.37.72`, D71): the table leaves its root with every table beneath it, the
  table's own page is zeroed (since v0.37.114, as seL4's `unmapPageTable`
  zeroes only the table it unmaps: a table beneath keeps its install record,
  which reads as stale, and is refused by the map until its own unmap zeroes
  its page and clears the record, `pageTableUnmap_of_stale`, so a detach
  records at most three writes, `detachWrites_length_le`), the translations and epochs beneath it are
  erased in place (`VSpaceRoot.withoutSubtree`, `Architecture.eraseBeneath`) and
  the ASID is invalidated, even while mappings pass through it.  A frame
  capability whose record names such a mapping keeps the record, as seL4 leaves
  `capFMappedASID` stale, and the record reads as not live
  (`pageTableUnmap_ok_recordsDead`): its epoch is gone from the root, and a
  frame never hands out an epoch twice.  A carved root maps a frame only where all three
  levels are present (`asidTranslationReady`, `.translationFault`).  The reset
  retires page tables with its subtree and refuses an install crossing the
  subtree's boundary (`carvedSubtreeInstallsClosed`).  Payoffs:
  `pageTableMap_ok_installed`, `pageTableUnmap_ok_live`,
  `pageTableUnmap_ok_recordsDead`, `pageTableUnmap_mappingStage`,
  `pageTableMap_preserves_ipcInvariantFull`,
  `pageTableUnmap_preserves_ipcInvariantFull`; footprints `lockSet_pageTableMap`
  / `lockSet_pageTableUnmap`.  Destroying a table's **last** capability — the
  live `.cspaceDelete` and `.cspaceRevoke` arms — takes it out of its address
  space with everything beneath it (`finaliseDestroyedCapabilities`,
  `pageTablesOrphaned`, `detachPageTables`; payoff
  `finaliseDestroyedCapabilities_ok_tables`), seL4's `finaliseCap` →
  `unmapPageTable`; a CNode holding such a capability is not retyped in place.
  "Last" is seL4's `isFinalCapability` since `v0.36.131`: before the delete,
  the destroyed slot's capability is compared by object id with the four slots
  its derivation links name (`SystemState.capIsFinal`, read by `slotPageTables`
  and the page-table delete teardown), which under the capability bundle is
  "no other slot names the object" (`capIsFinal_iff_capFinalSpec`,
  `mem_slotPageTables_iff_of_bundle`; §8.6).  From `v0.36.122` to `v0.36.130`
  it was a scan of every slot of every object after the step
  (`carvedSubtreeUnreferenced`, CNode slots only from `v0.36.38`), which the
  untyped reset ran until `v0.36.149`.
  Since `v0.36.132` the table itself then leaves the store and its untyped's
  record (`retireFinalObject`, §8.6), as a frame, a root and a childless untyped
  do when their final capability goes.
  The root is the truth and a table's record a pointer (`pageTableInstallLive`):
  a stale record reads as installed nowhere.  The record is plain fields under
  a flag (`PageTableObject.installed`, seL4's `capPTIsMapped`), cleared with its slot words
  on removal (`PageTableObject.uninstalled`) so a removed table projects the
  same whatever slot named it, and each table
  carries the slot cell it takes in its root's list (`PageTableObject.slotCell`,
  logically one value): an install writes the root's slot over it and a removal
  hands it back (`pageTableMapPerformCells`, `pageTableUnmapPerformCells`, each
  `@[csimp]`), so an install, a removal and the delete of an uninstalled table's
  capability allocate nothing (`v0.36.119`).  Witness: §5k.
- **Yield** (`v0.36.78`, `.yield` syscall 41, no capability — seL4 MCS's
  `seL4_Yield`; `yieldOnCore` in `Scheduler/Operations/Core.lean`).  The
  caller forfeits what is left of its allotment on the core it runs on.  A
  caller bound to a SchedContext (or running on a donated one) gives up its
  remaining budget until the next refill: the budget is charged in full, the
  refill is scheduled one period on and the CBS deadline moves
  (`spendBudgetOnCore`, the part of the timer's budget-exhausted arm the two
  share).  An unbound caller ends its time slice and goes to the back of its
  priority queue with a fresh slice (`sliceExpireOnCore`, the timer's
  slice-expired arm).  The core then re-selects (`scheduleEffectiveOnCore`).
  The forfeit times out no IPC: a server yielding on a client's donated budget
  leaves the client's call standing, and only a budget that runs out on the
  timer aborts the calls it bounded.  Both dispatchers run the yield from a
  guard ahead of the caller's CSpace lookup (`syscallDelegates_yield`), so a
  yield never raises a capability fault.  A refused yield (no current thread,
  or a binding to a missing SchedContext) reports the state it was handed
  (`yieldOnCoreR`, proven equal to `yieldOnCore`); the re-selection cannot
  refuse (`scheduleEffectiveOnCore_ne_error`), since every run queue carries
  its bucket invariant (`RunQueue.bucket_wf`), and the charge writes the TCB
  and the SchedContext in place.  Payoffs:
  `yieldOnCore_preserves_ipcInvariantFull`, `yieldOnCore_stepCovers`,
  `schedLockSet_yieldOnCore_coversWrites` (it locks only its own core),
  `yieldOnCore_confinedToCores`, `yieldOnCore_crossCoreNonInterference`.
- **Consumed** (`v0.36.172`, `.schedContextConsumed` syscall 42, a
  scheduling-context capability with write right — seL4 MCS's
  `seL4_SchedContext_Consumed`; `schedContextConsumedOnCore` in
  `SchedContext/YieldLink.lean`).  The invocation returns the context's
  consumed time and resets it (`setConsumed`, seL4's
  `schedContext_updateConsumed` with `setConsumed`): the caller's `x1` takes the
  consumed-info word and `x2` the time.  It checks before it writes: no current
  thread is refused `.illegalState` and a capability that names no context
  `.invalidCapability` (`schedContextConsumedOnCore_of_admitted`).  It writes the
  caller's TCB and the context and no scheduler slot.  Payoffs:
  `schedContextConsumedOnCore_preserves_ipcInvariantFull`,
  `schedContextConsumedOnCore_stepCovers`,
  `schedContextConsumedOnCore_confinedToCores`,
  `schedContextConsumedOnCore_crossCoreNonInterference`
  (`syscallDelegates_schedContextConsumed`), `lockSet_schedContextConsumed`.
  The exerciser's `sched-context-consumed` scenario checks the call succeeded
  with the consumed-info word in `x1`, and `sched-context-consumed-reset`
  checks that a second call reads 0; both read 0 allocations.
- **YieldTo** (`v0.36.192`, `.schedContextYieldTo` syscall 43, a
  scheduling-context capability with write right — seL4 MCS's
  `seL4_SchedContext_YieldTo`; `schedContextYieldToOnCore` in
  `SchedContext/Operations.lean`).  The checks are seL4's
  `decodeSchedContext_YieldTo`, each made before any write and refused
  `.illegalState` (seL4's `seL4_IllegalOperation`): the executing core has a
  current thread, the context is bound, its thread is not the caller, the
  thread's priority is within the caller's MCP, and the caller has no pending
  yield (`schedContextYieldToOnCore_of_admitted`, `schedContextYieldToOnCore_ok`).
  The invocation (`yieldToBound`, seL4's `invokeSchedContext_YieldTo`) then
  completes the context's earlier yield (`completeYieldFrom`,
  `schedContext_completeYieldTo`) and resumes the context on its thread's home
  core (`releasePlace`, `schedContext_resume`, which postpones a context whose
  head refill is not ready).  For a schedulable thread there are two branches.
  If the thread is homed on another core or ranks below the caller, it is
  dequeued and enqueued at its band's head (`yieldToRequeue`) and the caller's
  MR0 takes the consumed time now (`setConsumed`).  Otherwise the yield is
  linked (`setYieldLink`), the target is dequeued, the caller is taken off its
  slot and enqueued at its band's head and then the target at the head ahead
  of it, and the core reschedules (`yieldToLink`); the caller's consumed time
  is written when it next runs (`activateThreadOnCore`).  An unschedulable
  thread is left alone and the caller gets the time now.  No refill is
  written except by the resume's postpone.  The head enqueue is seL4's
  `tcbSchedEnqueue`: `RunQueue.insertHead` on the abstract queue, refined by
  the per-core links' `runEnqueueHeadOnCore` (`runEnqueueHeadOnCore_refined`)
  and a run-queue stage (`RunQueueStage.runEnqueueHeadOnCore`).  Payoffs:
  `schedContextYieldToOnCore_preserves_ipcInvariantFull`,
  `schedContextYieldToOnCore_runQueueEntryStage`,
  `schedContextYieldToOnCore_mappingStage`,
  `schedContextYieldToOnCore_stepCovers`,
  `schedContextYieldToOnCore_confinedToCores` (the executing core and the
  bound thread's home core, `schedContextYieldToWriteSet`),
  `schedLockSet_schedContextYieldToOnCore_coversWrites`,
  `schedContextYieldToOnCore_savedRegsWrittenFree`,
  `schedContextYieldToOnCore_bankAgree`,
  `schedContextYieldToOnCore_crossCoreNonInterference`
  (`syscallDelegates_schedContextYieldTo`), `lockSet_schedContextYieldTo`.
  The requeue's guard compares the home core's `current` slot as its code
  (`yieldToRequeueImpl`, the `@[csimp]` form, `yieldToRequeue_eq_impl`), so it
  builds no `some` cell.  The exerciser's `sched-context-yield-to` scenario,
  run while the partner is suspended, checks the call succeeded with the
  consumed-info word in `x1` and reads 0 allocations at first call and steady
  state.  Since `v0.36.193` two more cover the other branches, each at 0 at
  first call and steady state: `sched-context-yield-to-requeue` (a partner
  ranked below the caller is requeued and the consumed time returns at once)
  and `sched-context-yield-to-linked` (the link, the partner's run until it
  blocks, and the caller's activation, counted over the whole round trip, with
  the resumed caller's `x1` and the cleared link checked).  The head enqueue's
  bucket ends are rewritten in their cell (`prependEndsImpl`,
  `prependEnds_eq_impl`).
- **The per-core scheduler steps are inside the non-interference step
  relation** (`v0.36.193`, WS-ZA ZA6.30;
  `InformationFlow/PerCoreSchedulerNonInterference.lean`).  The projection
  keeps each scheduling context's release core and release time and erases its
  release successor link, so each core's release queue is projected filtered
  to the observable contexts, in release order
  (`releaseQueuedOn_eq_of_projectObjects`).  A release-only write at one
  context (`releaseWriteAt`) is invisible when that context is hidden
  (`projectObjects_of_releaseWriteAt`, `projectState_of_releaseOnlyWrite`).
  Each per-core step has a one-sided low-equivalence theorem, as the
  relation's other constructors do: the release drain
  (`processReplenishmentsDueOnCore_lowEquivalent`, every context queued on the
  core hidden with its bound thread, `releaseHiddenOn`), the charge with its
  consumed-time accumulation (`timerTickBudgetOnCore_lowEquivalent`), the
  exhaustion (`budgetExhaustOnCore_lowEquivalent`), the tick
  (`timerTickOnCore_lowEquivalent`, `tickHidden`), the yield charge and the
  yield (`yieldChargeOnCore_lowEquivalent`, `yieldOnCore_lowEquivalent`),
  yieldTo (`schedContextYieldToOnCore_lowEquivalent`, `yieldToHidden`), the
  reschedule SGI (`handleRescheduleSgiOnCore_lowEquivalent`,
  `perCoreRescheduleStep_lowEquivalent`), the residency settle
  (`settleResidencyOnCore_lowEquivalent`,
  `deferResidentElsewhere_lowEquivalent`) and the reschedule entry's committed
  state (`perCoreRescheduleEntryState_lowEquivalent`), which is the secondary
  core's entry (`secondaryKernelMain_commits`).  The activation of a hidden
  yielder is `activateThreadOnCore_lowEquivalent`; for an observable yielder,
  two low-equivalent states whose activations read the same current thread,
  linked context and consumed time stay low-equivalent
  (`activateThreadOnCore_lowEquivalent_pair`).  The consumed time is the flow
  seL4-MCS's `schedContext_completeYieldTo` makes to the yielder through its
  capability to the context.  `PerCoreNonInterferenceStep` takes every
  `KernelOperation` lift and one constructor per scheduler step
  (`perCoreNonInterferenceStep_sound`), and `niStepCoverage_perCore_count`
  counts 50 distinct theorems over `PerCoreOperation` (35 kernel operations,
  15 scheduler steps).  Because release cores are projected, the affinity
  change's and the reply cancellation's replenishment migrations take the
  migrated context hidden (`setThreadCpuAffinityWithMigration_preserves_projection`,
  `cancelledDonationContextHigh`, `cancelledDonationContextHigh_of_replyHeadHidden`).
- **Every configured address space owns a table page** (`v0.36.13`).  The
  binding reserves a table-page pool (`MachineConfig.bootTablePool`; on the
  RPi5 `link.ld`'s `.boot_table_pool`, the last sixteen pages of the kernel's
  reserved extent, zeroed by the HAL before the Lean kernel is entered), and
  `bootRootTablesPlaced` — `PlatformConfig.wellFormed`'s eighth conjunct —
  requires every configured root to name a distinct pool page and every pool
  page to lie page-aligned inside the reserved extent.  A root with no table
  page maps nothing (`VSpaceRoot.translationReady` is fail-closed).
- **The user window and 16-bit hardware ASIDs** (`v0.36.14`, WS-BP BP7.2).  A
  thread's root is installed in `TTBR0_EL1` beside the kernel's own window,
  level-0 entry 0 of every user root, so `.vspaceMap` refuses an address below
  `VAddr.userWindowBase` (`2^39`, `.addressOutOfBounds`,
  `vspaceMapFromFrameCap_ok_inUserWindow`) and `.pageTableMap` installs no table
  there (`pageTableAddressable` is `VAddr.inUserWindow`).  `VSpaceRoot.mapPage`
  refuses an unaligned virtual address as it refuses an unaligned physical one
  (`mapPage_vaddrAligned`), answered `.alignmentError` by `vspaceMapPage`
  (`pageMappingAligned`), since two keys in one page would be two mappings in the
  model and one translation on the machine.  `TCR_EL1.AS` selects 16-bit ASIDs,
  a PE implementing fewer halts before it is written
  (`mmu::asid_bits_of_this_pe_or_halt`), and the model's ASID space is held to it
  through `tests/fixtures/boot_map.expected`'s `asidSpace` line.  Witness: §5k.
- **The physical-write ledger and the translation install** (`v0.36.15`, WS-BP
  BP7.2).  Every transition that changes an address space records what it owes
  physical memory in `SystemState.pendingPhysicalWrites`
  (`Architecture.PhysicalWrite`): a mapping or unmap stores the level-3 entry
  (`mappingStore?` — a page descriptor with nG, PXN, Normal or Device by
  cacheability, EL0 access only for a user-readable mapping, or `0`); a table
  install or unmap stores the parent entry (`slotStore?`), an unmap and a
  finalising detach also invalidate the ASID, and the detach zeroes the one table
  page it takes out (`detachWrites`); every carve's scrub records its zeroing and
  a reset's retired root its ASID.  The syscall seam reads and clears the ledger
  in the atomic step (`syscallDispatchCrossCoreStep_drains_physicalWrites`) and
  performs it before the cross-core SGIs and the shootdown round
  (`completePhysicalWrites`); since `v0.36.39` every other state-committing
  entry — the two fault seams, the timer tick, the `.reschedule` receiver, the
  secondary bring-up entry — drains it the same way
  in its own atomic step, before its SGIs and its restore, and drains the
  instruction-cache operand ledger beside it (`Platform.FFI.completeIcacheMaintenance`,
  emitted after the SGIs and before the restore), so no entry leaves a recorded
  write or maintenance operand owed to the hardware.  The HAL validates each operand against the pages
  the kernel owns for threads and halts on a refusal.
  `Platform.FFI.installThreadTranslation` installs a thread's root
  (`Architecture.threadTranslationOperands`: its page and ASID, or the kernel's
  own `(0, 0)`), writing the root's entry 0 with the kernel window (UXNTable,
  APTable = no EL0).  Witness: §5l.
- **A retired ASID is left by every PE, acknowledged** (`v0.36.37`).  Since
  `v0.36.149` a root's ASID is released by the final delete that retires the
  root (`retireRecordedObject`, §8.6): one acknowledged `.aside1` shootdown
  round (`asidReleaseRound`), which writes no object, scheduler, machine or
  CDT state (`asidReleaseRound_objects`, `asidReleaseRound_scheduler`,
  `asidReleaseRound_machine`, `asidReleaseRound_cdt`).  Since `v0.37.73` the
  round's local invalidation retires the ASID on the executing core's own
  modelled view as well as the scalar one, so the retire keeps every core's
  cached translations admissible
  (`retireRecordedObject_preserves_tlbInvalidationConsistent_perCore`).  From `v0.36.37` to
  `v0.36.148` the reset posted these rounds for the roots it retired.  A PE servicing an `.aside1` round, on the precise path and on the
  self-service path, installs the kernel's boot tables in `TTBR0_EL1` when that
  register still carries the retired ASID
  (`shootdown::evict_retired_translation`, `translation_retired_by`) before it
  acknowledges, and the initiator's wait completes inside the kernel-entry
  bracket — so no later carve can hand the retired root's table page out while a
  PE still walks it.  Witness: §5i.
- **The whole trap frame, saved at every entry** (`v0.36.16`, WS-BP BP7.3).
  `RegisterFile` carries `pstate` (`SPSR_EL1`).  The HAL publishes the in-flight
  trap frame for a handler's duration (`trap::InFlightFrame`), and every
  state-committing trap entry — the syscall seam, the fault and unknown-syscall
  entries, the timer tick, the `.reschedule` receiver — reads it
  (`Platform.FFI.ffiTrapContext`: `x0`–`x30`, `SP_EL0`, `ELR_EL1`, `SPSR_EL1`,
  and since v0.36.30 `TPIDR_EL0`; since v0.36.47 in one FFI call each way,
  and since WS-CV CV3.1 (`v0.36.74`) as each core's persistent
  `Architecture.InFlightContext` — `ffiTrapContext` in, a non-heap object the
  core's next trap rewrites and nothing allocates, whose type keeps it out of
  the state, its words copied by the save into the TCB's and the bank's own
  files in place (`InFlightContext.snapshotInto`, `saveCapturedFrameImpl`,
  proven equal to the specified save), and the thread's own file borrowed by
  `ffiRestoreStageContext` out, so no conversion runs either way — with the Lean-internal encode/decode round trip proved
  (`RegisterFile.word_ofWords`, `RegisterFile.ofWords_word`, with no
  hypothesis since WS-CV CV1.1 (`v0.36.61`), the word bound being the type
  rather than a carried predicate) on the thirty-five registers the layout
  carries; the HAL masks `SPSR_EL1`
  to the condition flags at the commit, so the cross-language trip is not the
  identity on `pstate`), the by-index read `RegisterFile.word` a bound test
  and a byte-indexed `match` (`wordOfByte`) the C compiler lowers to a jump
  table rather than a walk of boxed-`Nat` compares, the bracketed syscall
  step handed the whole register file rather than eleven boxed scalars, the
  layout pinned on the Lean side by the positional `ofWords` against the
  by-name `word` and on the Rust side by `const` assertions and the HAL
  reading the staged object only after the kernel heap reports a live
  allocation of exactly the constructor's 288 bytes and its header names tag
  `0` with no object fields, halting every PE on anything else — a size drift
  is refused; a same-size permutation applied consistently on one side, which
  every proof survives, is what the executed cross-language layout test
  catches (`rust/sele4n-lean-boundary`, run by Tier 1 through
  `scripts/test_lean_boundary_layout.sh`: an object built at the HAL's offsets
  with a distinct value in every word is read by the compiled Lean's
  `RegisterFile.word`, and one the compiled Lean built is read back at those
  offsets, in a process linking the compiled host archive and the toolchain's
  runtime; swapping two fields together with `word` and `ofWords` fails it);
  the syscall seam
  reads its arguments from that context, once, the HAL passes it only the
  validated syscall id, and an entry handed no context answers `.faulted`
  with nothing committed (`syscallEntryContextOrFaulted`), on which the trap
  layer halts the PE)
  and saves it into the executing core's bank and the current thread's context
  before its atomic step (`Architecture.saveTrapFrameOnCore`), a frame taken at
  EL1 saving nothing (`trapFromEl0`).  The save preserves `ipcInvariantFull`
  (`saveTrapFrameOnCore_preserves_ipcInvariantFull`), establishes the executing
  core's `contextMatchesCurrentOnCore` and frames every other core's
  (`TrapFrameSaveInvariant.lean`), so a context switch saves every register the
  thread trapped with.  Witness: `tests/SmpSwitchToThreadSuite.lean` §3.11.
- **The context each core resumes, staged per core** (`v0.36.17`, WS-BP BP7.4).
  A syscall's returned frame is staged into the caller's saved context and the
  core's bank before the local reschedule (`Architecture.stageCallerReturn`), so
  a same-entry switch saves the result rather than the arguments; the refusal
  path stages its `.illegalState` frame the same way.  Every state-committing
  entry returns the committed state's restore target for its core
  (`Architecture.restoreTargetOnCore`: a user thread's context and translation,
  the idle loop, or nothing) and hands it to `Platform.FFI.restoreTrapFrame`
  last; the HAL stages it per core and commits it into the in-flight frame with
  `SPSR_EL1` sanitised to EL0t (`trap::restore_commit_in`), or aims the frame at
  `trap::kernel_idle_loop` at EL1h.  Gated at this cut on `contextRestoreSeamLive`,
  which BP7.6 deleted.
  Witness: `tests/SmpSwitchToThreadSuite.lean` §3.12.
- **The staged unblock frames, delivered** (`v0.36.18`, WS-BP BP7.5).  A switch
  resumes the incoming thread with the frame its TCB holds
  (`switchToThreadOnCore_delivers_readReturnFrame`, over the one reading
  `Architecture.RestoreTarget.deliveredFrame?`), since the switch's only object
  write is the outgoing thread's context save; composed with the restart (WS-SX
  SX4), a cancelled thread resumes at its `SVC` with its own arguments, and a
  timed-out one reads `.ipcTimeout`
  (`restoreToReadyCancelled_then_switch_resumes_at_restartPc`,
  `abortPendingIpcOnEndpoint_then_switch_delivers_timeoutFrame`).  Witnesses:
  `tests/SmpCancellationSuite.lean` §3.19b and `tests/SmpTimerSuite.lean` §3.15b,
  each with a switch-before-unblock control.
- **The context restore, live** (`v0.36.19`, WS-BP BP7.6).  The gate is deleted
  rather than flipped: `contextRestoreSeamLive`, `scheduleLocalSuccessorLive`,
  the `…Live` / `…EnqueueOnly` resume and priority-preemption pairs and
  `restoreTrapFrameLive` are gone, so every state-committing entry dispatches its
  core's successor (`scheduleLocalSuccessor`, `resumeThreadOnCore`,
  `priorityRescheduleOnCore`) and hands `Platform.FFI.restoreTrapFrame` the target
  BP7.4 stages.  The SVC arm, the fault delivery and the unknown-syscall delivery
  each return through the restore (`trap::take_restored`) before any mailbox
  write or fallback halt, which now answer only on a core where no
  restore was staged; `build.rs` pins the order (`is_restored_frame_return`).
  Since `v0.36.40` a core another core has vacated (a remote deschedule cleared
  its slot while its thread still ran there) is always staged one: the fault,
  unknown-syscall and FP/SIMD entries run `PriorityInheritance.dispatchVacatedCore`
  (`faultEntryDeliver_vacated`, `fpAccessEntryStep_vacated`), where they had
  committed nothing and the trap layer halted the PE.  Since `v0.36.41` every
  state-committing entry ends its commit in
  `PriorityInheritance.settleResidencyOnCore`: a vacated core is handed a
  successor, a thread still resident on another core is not resumed here
  (`deferResidentElsewhere_current_not_elsewhere`), and the thread the core
  resumes at EL0 is recorded as its resident thread (`MachineState.resident`),
  so the next EL0 exception on a core a remote deschedule vacated saves its frame
  into that thread (`Architecture.saveVacatedFrameOnCore`) — rewound to the `SVC`
  on the syscall entries — instead of dropping it.  The restore installs the
  resumed thread's translation, and lifts the FP/SIMD trap, only once
  `ffiRestoreCommit` has replaced the frame.  A
  caller its own syscall switched out has its result written into its TCB rather
  than the core bank the successor now owns
  (`stageCallerReturn_stages_switched_out`), and the fault progress theorems need
  no hypothesis about the run queues, because every run queue carries its
  bucket invariant (`RunQueue.bucket_wf`) and the successor is chosen from the
  executing core's queue
  (`handleRescheduleSgiOnCore_preserves_not_dispatchable`).  Witnesses:
  `tests/SmpSwitchToThreadSuite.lean` (a switched-out caller, with the retired
  bank-only staging as the control), `tests/SmpInformationFlowSuite.lean` and
  `./scripts/test_rust.sh`.
- **The declassified badge, delivered** (`v0.36.20`, WS-BP BP7.7).  In the
  wait-before-signal ordering a data-carrying declassification's badge reaches
  the waiter only through the return frame.  `tests/SyscallReturnAbiSuite.lean`
  §11 drives the waiter's `.notificationWait`, a cleared signaller's
  `.declassifySignal` from another core and the waiter's `.reschedule` through
  the live bracketed entry step, and asserts the restore target hands the
  hardware the badge in `x0` with the success label in `x1`, one matching trail
  record, and one posted SGI; under the deny-all policy the signal is refused
  and nothing is delivered.
- **Message registers past the fourth, both directions** (`v0.36.21`, WS-BP
  BP7.8).  A thread's IPC buffer is touched only at the address one resolver
  answers (`IpcBufferRead.ipcBufferSlotPAddr?`: the slot's page through the
  thread's own VSpace, eight-byte aligned, declared RAM, writable for a write).
  The syscall seam reads a sender's overflow words from RAM and syncs them into
  the model before the decode (`readCallerOverflowWords`, `syncUserWords`,
  `ipcBufferReadMr_syncUserWord`) — since the `v0.36.47` audit in contiguous
  same-page runs, one `ffi_read_user_words` call per run answering a
  `ByteArray` of `8 · n` bytes (`IpcBufferRead.wordRuns`; the runs are the
  address list, `expandRuns_wordRuns`, and never leave a page,
  `wordRuns_within_page`; a 116-word message is one call, two on a buffer
  straddling a page boundary, where it was 116), the pure decode failing the
  entry closed on an answer of any other size (`overflowWordsOrFaulted`);
  the delivery every wake shares records the
  receiver's as `PhysicalWrite.storeUserWord` stores the seam performs — the
  fault seams now drain the ledger too — and the frame's `MessageInfo` length
  counts exactly the words written (`returnMessageInfo`'s `overflow`).  The HAL
  admits a user word only in RAM past the kernel's extent and never in the
  translation-table pool.  Witness: `tests/SyscallReturnAbiSuite.lean` §12.
- **Per-thread FP/SIMD state, switched lazily** (`v0.36.22`, WS-BP BP7.9).
  `TCB.fpContext` (`v0`–`v31`, `FPCR`, `FPSR`) is erased by
  `projectKernelObject`, and `MachineState.fpOwner` records whose values each
  core's registers hold.  The context crosses the Lean boundary **whole, in
  one FFI call each way** (the FFI slice after PR #912): `FpContext` is a
  structure of 66 `UInt64` fields — the 64 vector doublewords, `FPCR`,
  `FPSR` — handed over by `ffiFpCapture` and staged by `ffiFpStageContext`
  before `ffiFpLoadCommit`, so a capture is one extern call where it was 67
  and a load two where it was 67; the encode/decode round trip is proved
  (`FpContext.ofWords_word`, `FpContext.word_ofWords`,
  `FpContext.ofWords_congr`; `FpContext.default_word` for the fresh thread's
  all-zero context), the layout is pinned as `RegisterFile`'s is (the
  positional `ofWords` against the by-name `word`; `const` assertions on the
  HAL's `FP_CONTEXT_SCALAR_BYTES` of 528 and the exact-size refusal of
  `fp_context_of_lean` at the constructor's 536 bytes, halting every PE on
  anything else — one owner for both contexts' shape, `scalar_words_of_lean`),
  and the same cross-language layout test executes it for all 66 words.  EC `0x07` from EL0 is `fpAccessOnCore` (entry
  `lean_handle_fp_access`): the registers' live values are saved into the
  recorded owner and the trapping thread's **own** context is loaded
  (`fpAccessOnCore_load_eq_own_context`); a thread whose live values are on
  another core retries (`fpAccessOnCore_retry_of_owned_elsewhere`).  Every
  restoring entry releases a switched-out owner between its commit and its
  restore (`fpReleaseOnCore`, `Concurrency.releaseSwitchedFpOwnerOnCore`), and the
  restore lifts the trap exactly while a core resumes its owner
  (`RestoreTarget.user`'s `fpLive`, restore kind `2`).  The release moves to the
  switch-out, where seL4's `CONFIG_HAVE_FPU` waits for the next trap, because
  this kernel's placement is not fixed by affinity.  The destroy path refuses a
  thread a core's registers still hold (`threadHeldOnSomeCore`).  `FPEN` alone is
  lifted, so SVE and SME stay trapped.  Witness: `tests/FaultHandlingSuite.lean`
  §4c.
- **The boot starts both initial threads, one per domain** (`v0.36.23`, WS-BP
  BP7.11).  Every configured thread is installed `.Inactive`; the stage after
  the idle enqueue (`bootFromPlatformCheckedStartedFor`,
  `Platform/Boot/InitialThreads.lean`) starts each thread
  `PlatformConfig.initialThreads` names through the kernel model's own start
  (`startInitialThreadOnCore`: `enqueueRunnableOnCore` preceded by the flag
  write), dispatching nothing, and refuses the boot at a name it cannot start
  (`initialThreadStartable`, `unstartableInitialThreadBootError`).  A binding
  names its labeling's two separation witnesses (`PlatformBinding.initialThreads`,
  installed by `bindPlatformConfig`), so the witnesses the labeling guard is
  decided on are threads that run: on the RPi5 the root task on the boot core
  and the untrusted thread pinned to core 1
  (`rpi5DeploymentBootStateAt_initialThreadsStarted`).  The proof-layer bundle
  holds of the started state by the idle boot's own argument over a named shape
  (`bootStartShape`, `bootToRuntime_invariantBridge_installed`), and the full
  thread-state classification survives every start
  (`startInitialThreadOnCore_preserves_threadStateConsistent`).  Witness:
  `tests/Ak9PlatformSuite.lean`.

### 8.10.3 seL4 Divergence: CNode Intermediate Rights
`resolveCapAddress` (Operations.lean) does NOT check `Read` rights
on intermediate CNode capabilities during multi-level CSpace traversal.
This diverges from seL4, which requires `Read` on each intermediate CNode.

**Impact**: A thread with only `Write` right on an intermediate CNode can
still resolve capabilities through it, broadening the access path. However,
no additional *operations* become accessible — rights are still checked at
the leaf capability by the individual operation handler.

**Rationale**: seLe4n uses a single-resolution-per-syscall model where each
syscall resolves exactly one capability path. The intermediate rights check
in seL4 guards against multi-hop traversals that could bypass CNode access
control; in seLe4n's flat model, this guard is redundant.

**Source annotation**: U-M25 (Operations.lean).

### 8.10.3a A CNode invocation needs a CNode (`v0.36.122`, WS-ZA ZA5.4 part 12)

Every user CNode invocation — delete, revoke, copy, mint, move and
mint-reply-cap, on its source and its destination — refuses with
`.objectNotFound` unless the invoked capability names a CNode
(`cnodeInvoked`, `Capability/Operations.lean`), on the spec, API and
refusal-carrying arms alike.  This is seL4's rule: `decodeCNodeInvocation` is
reached only through a `cap_cnode_cap`.  It matters because a thread's roots
are slots that the internal delete reaches: without the guard, `CNode_Delete`
on a capability to a thread would empty the thread's root slots.  The internal
destroyers (the revocation walk, the retype cleanup) still reach thread slots.
Witness: `tests/NegativeStateSuite.lean`'s thread-slot invocation refusal
checks (both space slots, both calls, the roots kept).

### 8.10.3b A signal's badge is its capability's (`v0.37.12`)

`seL4_Signal` ORs into the notification word the badge minted into the
invoked capability, and zero for an unbadged one: seL4's
`sendSignal(ntfn, cap_notification_cap_get_capNtfnBadge(cap))`.  The caller
has no say in it.  seLe4n now does exactly this: every signal arm — the
dispatcher's arm (`dispatchWithCapChecked`), the refusal-carrying arms, the in-place woken and
bound fast forms, the routed and overflowed entry arms — ORs in
`Capability.signalBadge` (`if cap.badged then cap.badgeWord else 0`), read from
the operand's slot in place, so no `Option` or capability record is built.  No
message register is read and no length is checked, so a signal of length 0 is
accepted (the HAL prefilter's minimum for `NotificationSignal` and
`DeclassifySignal` is 0).  The order of checks is the lookup, then the
capability's target and right; there is no argument decode.

`dispatchWithCapChecked_notificationSignal_badge_of_cap` proves
that two decodes naming the signal dispatch identically on the same
capability, so no word the caller writes can set a badge bit.  Before
`v0.37.12` the badge was taken from the first message register
(`decodeNotificationSignalArgs`, since retired), which let any holder of a
notification write capability forge any badge bits, another client's or an
interrupt handler's.

`.declassifySignal` takes its badge the same way, from the notification
capability it names as extra capability 0 (the invoked capability is the audit
trail's; `dispatchWithCapChecked_declassifySignal_badge_of_cap`): the badge is ORed in
as notification badge bits, and a declassifying signal whose hop is ordinary is
the ordinary signal, so a register-supplied badge was a second
forging path.  What it declassifies is the delivery of the capability's badge
across the label boundary; no caller-supplied word crosses.  Witnesses:
`tests/SyscallReturnAbiSuite.lean` §9s (an unbadged capability delivers 0; a
capability minted with `0x1` delivers exactly `0x1` while MR0 asks for `0x2`; a
length-0 signal is accepted) and `tests/DecodingSuite.lean` SAD-013.

### 8.10.4 IPC Extra Capability Resolution — seL4's `lookupExtraCaps`

A sender names its extra capabilities in its IPC buffer: the first
`extraCaps` words of `caps_or_badges` (words 122-124, seL4's `getExtraCPtr`;
`senderExtraCapAddrs` in `IPC/DualQueue/SenderMessage.lean`), read where the
kernel may read the sender's buffer.  A sender without one names none.  No
message register carries a capability address.

`resolveExtraCaps` resolves the addresses in the sender's CSpace at the
rendezvous, **all or nothing**, as seL4's `lookupExtraCaps`: if any address
fails to resolve to a slot, the message carries no capabilities (seL4's
`doNormalTransfer` clears the list on the lookup fault, raising none).  The
capabilities are then the slots' contents in order, up to the first empty slot
(`extraCapsFromSlots`), where seL4's transfer stops.  A sender without the
grant right transfers nothing, and its addresses are not looked up.  The
receiver learns how many were processed from its message info's `extraCaps`
(`CapTransferSummary.capInfo`), never from the sender's declared count.

**Security**: no information leak — a failed resolution produces no
observable side effect beyond the count the receiver is told.

**Capability transfer is seL4's `transferCaps`** (`v0.37.5`).  The receiver
names one receive slot in its IPC buffer (words 125-127: `receive_cnode`,
`receive_index`, `receive_depth`; `receiveSlot?`): `receive_cnode` looked up
in its CSpace must name a CNode, in which `receive_index` resolves
`receive_depth` bits deep (1-64) to an empty slot, else there is no slot.  A
receiver with no IPC buffer the kernel may write takes no capability
(`receiverCapTarget?`).  The sender's extra capabilities, resolved all or
nothing (`resolveExtraCaps`, seL4's `lookupExtraCaps`) and cut at the first
empty source slot, are processed in order (`ipcUnwrapCapsLoop`): one to the
endpoint the message is sent on is unwrapped — its badge written to the
receiver's `caps_or_badges` word at its index (`recordUnwrappedBadge`, seL4's
`setExtraBadge`) and its bit set in `capsUnwrapped` — and any other is
installed into the receive slot (`ipcTransferSingleCap`) when one is left,
the slot then used up; a capability with no slot left, or whose install is
refused, stops the transfer, with no fault.  Each install's admission (the receive
CNode, revocability, derivation and insert checks, `transferInstallAdmitted`)
is read on the turn's state before the install writes (`v0.37.64`): an
admitted install runs (`transferInstallPerform`), and a refused one stops the
loop on the state it reached, so the loop holds no earlier state across an
install.  The receiver's message info
reports `extraCaps` (the count processed) and `capsUnwrapped`
(`CapTransferSummary.capInfo`, `returnMessageInfo`).  The syscall entry reads
the receive-path words and each sender's `caps_or_badges` words from RAM
(`captureReceivePath`, `captureSenderCapAddrs`).

A reply transfers capabilities as seL4's `doReplyTransfer` does
(`replyTransferCaps`): to an unfaulted caller, the replier's extra
capabilities go through the same transfer with no endpoint, so none unwraps,
and only when the reply capability carries the grant right (otherwise the
replier names none).  They go into the caller's receive slot, and the caller's
staged message info reports the count.  A faulted caller takes no transfer.
The caller's receive slot CNode is declared for write in the reply's lock set
(`replyInstallCNode?`), and so is the CDT the install adds its edge to
(`stateLevelLock`, `replyInstallCdtLock?`); a transfer that changes the CDT is
proven to run under it (`lockSet_endpointReplyOnCore_covers_replyTransferCdt`).  The reply's in-place arms are taken only when the
transfer moves nothing (`replyTransferInertW`): no grant right, a replier
whose saved message info names no extra capability, or a caller with no IPC
buffer or no receive slot, so an ordinary word-only reply stays in place
whatever receive path its caller configured; otherwise the specification
runs.

The grant right a reply capability carries is seL4-MCS's `capReplyCanGrant`
(since `v0.37.6`).  seL4 creates a Reply object's capability with the bit set
(`createObject`'s `cap_reply_cap_new(…, true)`), a derived copy keeps it only
under a grant-bearing mask (`maskCapRights`), and a reply invocation hands it
to `doReplyTransfer` as its grant.  Here the retyped Reply is held as an
`.object` capability, and the reply-capability mint cuts the reply capability
from it: `.write`, the right every reply gate asks, and `.grant` exactly when
the source carries it (`replyCapRightsFrom`, `replyCapRightsFrom_mem_grant`).
A carved Reply's capability carries `.grant` (`kernelObjectRights`), so its
reply capability grants unless the holder masks the grant away, by minting
from a grant-less copy or by a `cspaceMint` that drops it.

A reply-receive's reply leg runs the same transfer (since `v0.37.6`), as seL4's
`handleReplyRecv` → `doReplyTransfer` does: after the donation pop and before
the receive leg (`replyRecvReplyTransfer`, in `endpointReplyRecvAnsweringOnCore`),
under the grant right of the reply capability in `MR0`, into the answered
caller's receive slot, whose staged message info reports the count; a faulted
caller takes none.  The receive leg then runs on the transfer's post-state
(`replyRecvReceiveLegState`), and every scheduler footprint and write set that
replays the arm replays the transfer.  The reply-receive's lock set declares the
answered caller's receive slot CNode for write beside the receive leg's
(`lockSet_endpointReplyRecvOnCore_covers_replyInstall`), and the CDT lock that
install takes (`lockSet_endpointReplyRecvOnCore_covers_replyTransferCdt`).
The receive leg reads its receive slot on the reply leg's post-state, as seL4's
`receiveIPC` calls `getReceiveSlots` after `doReplyTransfer`, so a reply that
installs a CNode capability into a slot the replier's receive path crosses (the
two threads sharing a CSpace) changes the CNode that path reaches; the lock set
declares the slot's CNode as resolved before and after an installing transfer
(`receiveInstallCNode?`, `receiveInstallCNodeAfterReply?`), and a slot read after
the transfer, on either answer and either grant right, is proven declared
(`lockSet_endpointReplyRecvOnCore_covers_receiveLegSlot`).  These take
`maxLockSetSize` to 32; the entry reads both receive paths from RAM
(`replyRecvAnsweredCallerCode`), and the HAL's per-core entry-word buffer holds
both.  The four inert in-place reply-receive arms are taken when the reply leg's
transfer moves nothing (`replyRecvReplyInertW`, `replyRecvReplyTransfer_of_inert`):
no grant right, a replier whose saved message info names no extra capability
(`replyFrameNamesNoCapsW`, decided on the word), or a caller with no IPC buffer
or no receive slot.  A granting reply leg that installs takes the installing
arms (`replyRecvCapsArmR`, and the long arm's blocking branch), which run the
transfer in place between the reply's writes and the receive leg, each proven
equal to the specification (`replyRecvOnCore_arm_capsDelivered`,
`replyRecvOnCore_arm_capsDeliveredLong`, and the take's and the long donated
and unheld forms); a reply-receive whose pre-state checks fail runs the
specification.

**No message holds a capability** (`v0.36.121`, WS-ZA ZA5.4 part 11).  An
`IpcMessage` is registers and a badge: it has no capability field and no grant
bit.  A blocked sender keeps its capability addresses and grant right in its
thread state (`ipcCanGrant`, seL4's `blockingIPCCanGrant`).  The receive
resolves the addresses in the sender's CSpace at the rendezvous and passes the
resolved array straight to the install (`receiveTransferCaps`, `ipcUnwrapCaps`
over `Array TransferCap`), so no resolved capability is ever stored in a
thread.  Every capability that names an object is in a slot, which is what the
seL4 untyped reset relies on (`docs/dev_history/planning/UNTYPED_RESET_PLAN.md`).  The reply
paths' extra-capability refusal could never fire on such a message and is gone.
`ipcMessageTooManyCaps` (28) and `partialResolution` (51) stay as reserved ABI
codes.

### 8.10.5 IPC Buffer Overflow Merge for Syscall Arguments (AK4 / R-ABI-C01)

The ARM64 default register layout (`SeLe4n.arm64DefaultLayout`) provides
four inline message-register positions — `x2`, `x3`, `x4`, `x5`. Syscalls
whose `MessageInfo.length > 4` encode the additional message registers into
the caller's IPC buffer (a per-thread virtual memory region whose base VA
is stored in `TCB.ipcBuffer`). The kernel decode step merges the overflow
into the `msgRegs` array before per-syscall argument decode runs.

**Two affected syscalls in the v0.29 ABI:**

| Syscall ID | Name | Arg count | Inline regs | Overflow regs |
|------------|------|-----------|-------------|---------------|
| 11 | `serviceRegister` | 5 | `x2..x5` | `MR[4]` |
| 17 | `schedContextConfigure` | 5 | `x2..x5` | `MR[4]` |

**Decode pipeline:**

1. Register-only decode (`decodeSyscallArgs`) populates `msgRegs` from
   the inline GPR positions (`x2..x5` = 4 entries on ARM64).
2. State-aware wrapper (`decodeSyscallArgsFromState`) inspects
   `msgInfo.length` and the syscall:
   - If `length ≤ 4`, no overflow is consulted. `inlineCount = 4`,
     `overflowCount = 0`.
   - If `length > 4` and the syscall uses the words past the inline
     registers (`syscallReadsOverflow`: an IPC send, call, reply or
     reply-receive, whose transfer copies them, and the two five-word
     invocations), `length − 4` additional slots are read via
     `ipcBufferReadMr` from the caller's IPC buffer. The overflow results
     are appended to `msgRegs` and `overflowCount = length − 4`.
   - If `length > 4` and the syscall reads no word past the inline
     registers (a receive, a wait, a yield, a signal, every other
     invocation), the IPC buffer is not read at all, however long the
     message-info word says the message is.

**IPC-buffer layout:** the buffer is seL4's `seL4_IPCBuffer`, 128 words
(1024 bytes) from `tcb.ipcBuffer : VAddr`: the `tag` word (0), the 120 `msg`
words (message register `i` at word `1 + i`), `userData` (121),
`caps_or_badges` (122-124) and the receive path (125-127).  The first four
message registers travel in `x2`–`x5`, so overflow slot `i` (0-indexed,
message register `4 + i`) lives at byte offset `(5 + i) * 8`
(`ipcBufferOverflowBaseWord`).  This mirrors
`rust/sele4n-abi/src/ipc_buffer.rs` (`IpcBuffer`, `msg[i]` is register `i`).

**A buffer the kernel cannot read clamps the message to its inline words**
(`clampToInline`), as seL4's `handleInvocation` does (`syscall.c`: `if
(length > n_msgRegisters && !buffer) length = n_msgRegisters`, after the
invoked capability's lookup).  Whatever the internal `IpcBufferReadError`
(`threadNotFound`, `vspaceRootInvalid`, `ipcBufferVAddrUnmapped`,
`overflowIndexOutOfRange`), the decode answers the message with
`length = 4`, `inlineCount = 4` and `overflowCount = 0`, and the call runs
on it: a send or a call transfers its four inline words, a reply or a
reply-receive answers with them, and a five-word invocation is then short of
its fifth argument and refused `seL4_TruncatedMessage` once its capability
is found and checked (§8.10.5a).  No buffer read refuses a call
`InvalidMessageInfo`.  A clamped send or call transfers no capability whose
address the buffer would hold (seL4's `lookupExtraCaps` with no buffer looks
up none).  The compiled entry follows the same rule: each long route's arm,
an overflow slot that does not read, runs its short route's arm on the four
inline words (`RoutedArms.SendLong` and the other long arms,
`shortArgsRoutedArm` for the five-word invocations), proven equal to the
specification by `syscallEntryCheckedR_eq` and `syscallEntryCheckedK_eq_routed`.

**Read-only / NI:** `ipcBufferReadMr` and `decodeSyscallArgsFromState`
never modify `SystemState`. Every IPC-buffer read is parameterised by the
caller's `ThreadId`; no other thread's state is consulted. This guarantees
that a 5-arg syscall cannot leak cross-domain data through the overflow
channel.

**Only the words a syscall uses are read.**  seL4 reads a message register
only where a syscall's decoder or its transfer uses it: `seL4_Signal` reads no
message at all (the badge is the capability's, §8.10.3b), a receive, a wait
and a yield read none, and an invocation's decoder reads only its own
arguments.  `syscallReadsOverflow` (`RegisterDecode`, every kind named, no
wildcard) is the one owner: it is true for `send`, `call`, `reply`,
`replyRecv`, `schedContextConfigure` and `serviceRegister` and false for every
other syscall.  For a syscall it answers false for, the decode keeps the
inline words whatever the length (`decodeSyscallArgsFromState_of_no_overflow`),
so a long receive, wait, yield or signal reads nothing from the caller's IPC
buffer and an unmapped buffer cannot change its outcome.  The router agrees:
a message past the inline registers takes its syscall's short route unless
the syscall number reads its overflow words (`syscallNumberReadsOverflow`),
and only a five-word invocation reaches the `overflowOne` and `overflowed`
routes (`routedLongTail`).

**Source**:
- `SeLe4n/Kernel/Architecture/IpcBufferRead.lean` —
  `ipcBufferReadMr`, `IpcBufferReadError`.
- `SeLe4n/Kernel/Architecture/RegisterDecode.lean` —
  `decodeSyscallArgsFromState`.
- `SeLe4n/Kernel/API.lean` — `syscallEntryChecked`.

### 8.10.5a Truncated messages (`seL4_TruncatedMessage`)

An invocation whose message is shorter than the arguments its decode reads is
refused `KernelError.truncatedMessage` (discriminant 58; Rust
`KernelError::TruncatedMessage`).  This mirrors seL4's `seL4_TruncatedMessage`,
which seL4 numbers 7.  The check runs where seL4's does.  The capability is
looked up first, so an unresolvable CPtr is the lookup's fault or error.  Then
the capability's type and its right are checked (§8.10.5b), and only then the
length.  The check reads the message-info
word's length (`routedLength`, `requireMessageLength`), never a decoded
record, so the refusal allocates nothing.  The HAL's inline-argument prefilter
is retired: every short message reaches the kernel.

The minimum is the number of words the model's decode reads.  A capability
argument is an extra capability, as in seL4 (WS-SX SX6), so the figures are
seL4's own except where the model reads a word seL4 does not (the retype's
object id); a missing extra capability is `.truncatedMessage`, as seL4 refuses
a null `excaprefs[0]`.

| Syscall | Minimum | seL4 counterpart and its check |
|---------|---------|--------------------------------|
| `cspaceMint` | 6 | `decodeCNodeInvocation`, Mint `length < 6` |
| `cspaceCopy` | 5 | `decodeCNodeInvocation`, Copy `length < 5` |
| `cspaceMove` | 4 | `decodeCNodeInvocation`, Move `length < 4` |
| `cspaceDelete`, `cspaceRevoke` | 1 | `decodeCNodeInvocation`, `length < 2` |
| `untypedRetype` | 6 | `decodeUntypedInvocation`, `length < 6` |
| `vspaceMap` | 3 | `decodeARMFrameInvocation`, Map `length < 3` or no extra capability |
| `vspaceUnmap`, `vspaceUnifyInstruction` | 2 | `decodeARMFrameInvocation`, Unify `length < 2` |
| `pageTableMap` | 2 | `decodeARMPageTableInvocation`, `length < 2` or no extra capability |
| `tcbSetPriority`, `tcbSetMCPriority`, `tcbSetIPCBuffer`, `tcbSetAffinity` | 1 | `decodeSetPriority` / `decodeSetMCPriority` / `decodeSetIPCBuffer`, `length < 1` |
| `tcbSetSpace` | 2 | MCS `decodeSetSpace`, `length < 2` or fewer than three extra capabilities |
| `schedContextConfigure` | 5 | `decodeSchedControl_ConfigureFlags`, `length < 5` |
| `irqControlGet` | 3 | `Arch_decodeIRQControlInvocation`, IssueIRQHandler `length < 3` |
| `schedContextBind`, `tcbBindNotification`, `irqHandlerSetNotification` | 0 | none: seL4 checks only for the extra capability |
| `serviceRegister` 5, `mintReplyCap` 2, `auditRead` 3, `auditDrain` 1 | | model calls with no seL4 counterpart |

The IPC calls, the signal (`notificationSignal`) and the declassifications
have minimum 0, because seL4 checks no length for an IPC or a signal.

**The CNode operation word.**  `cspaceCopy` and `cspaceMove` address their two
slots as seL4's `seL4_CNode_Copy` and `seL4_CNode_Move` do, by an index and a
depth each: x2 is the destination index, resolved in the invoked CNode; x3 is
the source root, the address of a CNode capability in the caller's CSpace,
resolved at the caller's root depth; x4 is the source index, resolved in that
CNode; and x5 packs the destination depth in bits `[0, 8)` and the source
depth in bits `[8, 16)`.  Bits `[16, 21)` are a mint's rights.  A copy or a
move that sets any bit from 16 up is refused `.invalidArgument`.  seL4 passes
the source root as an extra capability and each depth as a word of its own.
Packing the depths is what keeps the two operations within the four inline
argument registers, so they read no IPC-buffer word.  The layout has one owner,
`CNodeOpWord` (`SyscallArgDecode`), which the decoders read through.  The Lean
suite and the Rust ABI crate (`sele4n_abi::args::cspace::cnode_op_word`) each
render the layout by decoding every bit alone, and both renderings must equal
`tests/fixtures/abi_layout.expected`.

The slots resolve in seL4's order (`resolveCNodeOpSlots`).  First each depth
is checked against `1 .. 64`, the destination's and then the source's, before
any lookup; a depth outside that range is `.rangeError`.  Then the
destination is resolved to exactly its depth (`resolveCNodeOpAddress`) and
must be empty (`.targetSlotOccupied`).  Then the source root must name a
CNode, or the call is refused `.invalidCapability`.  Last, the source is
resolved to exactly its depth.  A lookup that stops with bits still to resolve
is `.depthMismatch`.  Every other lookup refusal is the resolver's own code.
On the compiled path the resolution runs in continuation form
(`resolveCNodeOpSlotsK`), so it builds no slot reference or pair.
`mintReplyCap` names two slots of the invoked CNode by number
(`decodeMintReplyCapArgs`).

**One owner.** `truncationMinimum` (`SyscallArgDecode`) is the table.  The
router (`routedShortTail`), every decode's first action and the audit arms
(`auditTruncated`) all read it.  `#assert_decoder_arities`
(`Architecture/DecoderArity.lean`) reads the elaborated bodies and fails the
build unless the conditions below hold.  It is an elaborator command, so it
runs in `SeLe4n.Testing.DecoderArityCheck`, a Tier 1 build target, and stays
out of the kernel's import closure, which the archive holds free of `Lean.*`;
Tier 3 refuses an import of `DecoderArity` from the kernel's trees.  The
conditions:

- each listed decode's first action is the check at its syscall's minimum;
- each decode reads exactly words `0 … minimum − 1`, and reads them only
  through `requireMsgReg`;
- every syscall with a nonzero minimum is listed;
- in the checked dispatch (`dispatchWithCapChecked`), each syscall's arm calls
  exactly its listed decode, and no minimum-0 syscall's arm calls a decode
  that has a check.

The compiled routed arms are tied to that dispatch by their equality proofs
(`dispatchShortArgsCheckedR_eq`, `dispatchInvocationCheckedR_eq`,
`dispatchAuditedCheckedR_eq`).

### 8.10.5b The order of the checks on the invoked capability

Every syscall that invokes a capability runs one gate, `syscallInvokeTyped`
(`API.lean`), in every dispatcher and in every compiled routed arm.  It checks,
in order:

1. **Lookup.**  The CPtr resolves to a slot (seL4's `lookupCapAndSlot`).  An
   address that does not resolve is the lookup's capability fault, raised at
   that address in the send phase (`syscallResolveCap`, `syscallCapFaultOf`).
2. **Extra capabilities.**  On every syscall that does not receive on its
   capability, the addresses the message info's `extraCaps` names in the
   caller's IPC buffer are looked up in the caller's CSpace, as seL4's
   `handleInvocation` runs `lookupExtraCaps` before `decodeInvocation`
   (`callerExtraCapsFault?`).  The first that does not resolve is a capability
   fault at its own address in the send phase
   (`dispatchSyscallChecked_extraCaps_before_type`).  A receive-phase syscall
   looks none up (seL4's `handleRecv`).  The declassifying calls
   (`declassify`, `declassifySignal`) are the one exception, by design rather
   than by omission: declassification has no seL4 counterpart, and its refused
   attempts belong in the refusal ledger a monitor reads, so a failed lookup of
   their invoked capability or of their target (extra capability 0) is
   returned as the lookup failure and recorded there, not raised as a fault
   into a handler's mailbox (`capFaultReceivePhase?`,
   `capFaultReceivePhase?_none_iff_records_or_capabilityFree`).
3. **Null capability.**  A slot that holds no capability user space may hold
   is no failure of the lookup in seL4: it is refused only now, after the extra
   capabilities (`syscallResolveRefusal`,
   `dispatchSyscallChecked_extraCaps_before_null`), with seL4's
   `decodeInvocation` error `.invalidCapability`, which raises no fault.  A
   receive-phase syscall raises the receive-phase capability fault for it
   instead, as seL4's `handleRecv` does.
4. **Type.**  The capability is of the type the syscall invokes
   (`syscallTargetAccepted`): its `CapTarget` constructor and, for an
   `.object` capability, the kind of the object it names, read in place with
   no allocation.  A capability of the wrong type answers
   `.invalidCapability` whatever rights it carries, as seL4's
   `decodeInvocation` dispatches on the capability's type before any decoder
   reads a right (`dispatchSyscallChecked_type_before_rights`).  An `.object`
   capability whose object is absent passes the type check and its arm answers
   as before; under `capabilityInvariantBundle` the case is unreachable,
   because `capabilityInvariantBundle_objectCapsBacked` backs every `.object`
   capability a slot holds with a present object (and `capTargetKindBacked`
   types a kind-typed capability's target).
5. **Right.**  The syscall's right (`syscallRequiredRight :
   SyscallId → Option AccessRight`, WS-SX SX44), answered by
   `syscallMissingRightError` (`dispatchSyscallChecked_right_after_type`).  The
   right is optional: `none` where seL4 checks no right of the invoked
   capability — Untyped_Retype, Page_Map, Page_Unmap and SchedContext_Bind,
   with the yield, which invokes none (`syscallRequiredRight_eq_none_iff`) —
   and a gate asking `none` is the resolution alone
   (`syscallLookupCap_of_requiredRight_none`; `Capability.admitsRight`).  Every
   `some` entry where seL4 checks no right is seLe4n hardening, kept; the
   conformance table's `sel4RightRows` names, per syscall, seL4's function and
   whether the right is seL4's, hardening or model-only, and
   `sel4RightRows_agree` decides that it matches `syscallRequiredRight`.
6. **Length**, then the arguments, in the arm (§8.10.5a).

A declared lock footprint covers every lookup in steps 1 and 2: the entry
declares one only for a caller whose CSpace root consumes all 64 address bits,
so each lookup reads the root CNode and nothing else
(`lookupSlot_single_level_read`, `abiEntryGate_lookupSlot_root`), and the root
is the CNode every footprint read-locks.

Every check precedes every write.  The table gives, for each syscall, the
seL4 function whose order it follows.  A right seL4 does not check is an
seLe4n extension: it sits after the type and before the length.

| Syscall | seL4 function | Order | Missing right |
|---------|---------------|-------|---------------|
| `send`, `call` | `decodeInvocation`, endpoint case | lookup, type, CanSend | `.invalidCapability` (seL4 `InvalidCapability`, invalid capability number 0) |
| `notificationSignal` | `decodeInvocation`, notification case | lookup, type, CanSend | `.invalidCapability`, as seL4 |
| `receive`, `notificationWait` | `handleRecv` | lookup, type, CanReceive | capability fault, receive phase, lookup failure `.invalidCapability` (seL4 `missing_capability`) |
| `replyRecv` | MCS `handleSyscall` `SysReplyRecv`: `handleInvocation` on the reply, then `handleRecv` | lookup, type, CanReceive on the endpoint | capability fault, receive phase, as `receive` |
| `reply` | no MCS counterpart (MCS replies through the reply object) | lookup, type, right (extension) | `.illegalAuthority` |
| `cspaceMint`, `cspaceCopy`, `cspaceMove`, `cspaceDelete`, `cspaceRevoke`, `mintReplyCap` | `decodeCNodeInvocation` | lookup, type, right (extension), length | `.illegalAuthority` |
| `untypedRetype` | `decodeUntypedInvocation` | lookup, type, length (no right, as seL4; `lifecycleRetypeAuthority` asks only that the capability name the untyped) | none |
| `vspaceMap`, `vspaceUnmap` | `decodeARMFrameInvocation` | lookup, type, length (no right, as seL4); Page_Map masks the requested rights and attributes by the frame capability's (`maskedPageMapRights`, `maskedPageMapAttr`: seL4's `maskVMRights` and `makeUserPagePTE`'s `cap_read`) before this kernel's W^X check | none |
| `vspaceUnifyInstruction` | `decodeARMFrameInvocation` | lookup, type, right (extension), length | `.illegalAuthority` |
| `pageTableMap`, `pageTableUnmap` | `decodeARMPageTableInvocation` | lookup, type, right (extension), length | `.illegalAuthority` |
| `tcbSuspend`, `tcbResume`, `tcbSet*`, `tcbBindNotification`, `tcbUnbindNotification` | `decodeTCBInvocation` | lookup, type, right (extension), length | `.illegalAuthority` |
| `schedContextBind` | `decodeSchedContext_Bind` | lookup, type, length (no right, as seL4, of the context or of the thread or notification it binds) | none |
| `schedContextUnbind`, `schedContextUnbindObject`, `schedContextConsumed`, `schedContextYieldTo` | `decodeSchedContextInvocation` | lookup, type, right (extension), length | `.illegalAuthority` |
| `schedContextConfigure` | `decodeSchedControlInvocation` | lookup, type, right (extension), length | `.illegalAuthority` |
| `irqControlGet` | `decodeIRQControlInvocation` | lookup, type, right (extension), length | `.illegalAuthority` |
| `irqHandlerAck`, `irqHandlerSetNotification`, `irqHandlerClear` | `decodeIRQHandlerInvocation` | lookup, type, right (extension), length | `.illegalAuthority` |
| `serviceRegister`, `serviceRevoke`, `serviceQuery` | no counterpart: invocations of the service-registry capability (`CapTarget.serviceRegistry`, WS-SX SX6.7); each takes its endpoint as extra capability 0, with the syscall's own right on it (`.write` to register or revoke, `.read` to query), an absent one refused `.truncatedMessage`, an unusable one or one naming no endpoint `.invalidCapability 1` (`resolveServiceEndpoint`) | lookup, type, right, length, then extra capability 0 | `.illegalAuthority` |
| `declassify`, `declassifySignal`, `auditRead`, `auditDrain` | no counterpart: invocations of the audit-trail capability; `declassify` and `declassifySignal` take their target (any object; a notification with the write right for the signal) as extra capability 0, an absent one refused `.truncatedMessage`, an unusable one `.invalidCapability 1` | lookup, type, right, length, then extra capability 0 | `.illegalAuthority` |

seL4's CNode, TCB, untyped, scheduling, page-table and IRQ capabilities carry
no rights, so seL4 checks none of these rights; the model's are extensions.
The yield invokes no capability and runs before any gate.

A bind's notification, extra capability 0, is checked as seL4's
`decodeBindNotification` checks it (`resolveBindNotificationCap`): a lookup
that fails is its lookup fault; then the type (a slot that holds no
notification capability) and then `CanReceive` (`.read`), each refused
`IllegalOperation` (`.illegalState`); a notification already bound, or one a
thread waits on, is refused the same (`bindNotification`).

**Receive-phase capability faults.**  seL4's `handleRecv` raises a capability
fault in the receive phase when the lookup fails, when the capability is not
an endpoint or notification, or when it lacks CanReceive, and delivers it to
the thread's fault handler.  The model does the same for `receive`,
`notificationWait` and `replyRecv`'s receive half: `syscallOperandLookup` is
the lookup the fault reads, the resolution and then, for a receive-phase
syscall, the type and the right, and `syscallCapFaultOf` and the compiled entry
deliver its failure as `.capFault cptr true e`.  With no fault handler the
thread is suspended, as seL4's `handleNoFaultHandler` makes it inactive.

A wait on a notification bound to another thread faults the same way
(`receiveBoundRefuses`, seL4 `handleRecv`'s `ntfnBoundTCB` check), with lookup
failure `missingCapability 0`.

**The reply capability's fault (WS-SX SX3, v0.37.24).**  A receive or
reply-receive that names a reply capability looks it up as seL4-MCS's
`lookupReply` does (`lookupReplyCap`): a failed lookup is its own lookup
fault, and a slot holding no reply capability the receiver may use is
`missingCapability 0`.  Either is the capability fault
`CapFault(replyCPtr, true, fault)`, never an error frame:
`syscallCapFaultOf` raises it when the reply capability's lookup, re-run on
the refusal's state, fails with the refusal's own fault
(`receiveReplyFaults`), and the compiled entry re-runs the same lookup in
place (`lookupReplyCapK`) before it reports the fault.

### 8.10.6 IPC Capability-Transfer NI Symmetry
The three IPC capability-transfer wrappers in
`SeLe4n/Kernel/IPC/DualQueue/WithCaps.lean` —
`endpointSendDualWithCaps`, `endpointReceiveDualWithCaps`, and
`endpointCallWithCaps` — read the receiver's side of the transfer once,
from the pre-state, through one function, `receiverCapTarget?`: the
receiver's TCB and its receive slot when it has an IPC buffer the kernel
may write, `none` otherwise.  All three hand that answer to the one
transfer, `receiveTransferCaps`, so the three paths cannot disagree about
a receiver: a receiver with no IPC buffer, or a dequeued peer whose TCB is
missing (a structural fault excluded on the normal IPC path by
`intrusiveQueueWellFormed` + `tcbQueueLinkIntegrity`), takes no
capability on every path, as seL4's `doNormalTransfer` transfers none to a
receiver without a buffer.  The bare rendezvous refuses a missing TCB
before any transfer runs, so the error a domain observes is the bare
operation's, identical across the three wrappers.

Until `v0.37.5` the wrappers looked the receiver's CSpace root up after the
rendezvous (`lookupCspaceRoot`) and failed closed with `.invalidCapability`
when it was missing (AK1-I, I-M07; WS-RC R1, DEEP-IPC-03).  The receive slot
is now the one the receiver's IPC buffer names (see *Capability transfer is
seL4's `transferCaps`* above), so that lookup and its refusal are gone, and the
symmetry holds by construction rather than by three matching arms.

A send or call that asks to transfer with no receiver waiting stays
`.error .invalidCapability` on the transfer's `recv? = none` arm, which the
bare rendezvous makes unreachable (it blocks the sender instead); the two
wrappers keep that arm symmetrically.

**Test coverage**: `tests/InformationFlowSuite.lean` AK1-I
regression (a non-CNode receive slot stops the transfer with no fault and
no write; a missing receiver TCB has no target and its send errors);
`tests/NegativeStateSuite.lean::runR1IpcCallPathSymmetryChecks`
(healthy state, faulty state must error).

### 8.10.6a One TCB Field Writer (`modifyTcb`, audit IPC-5)

Since `v0.36.49` every IPC writer of a single TCB field group —
`storeTcbIpcState`, `storeTcbPendingMessage`, `storeTcbIpcStateAndMessage`,
`storeTcbReceiveComplete` (`IPC/Operations/Endpoint.lean`) and
`storeTcbQueueLinks` (`IPC/DualQueue/Core.lean`) — is `modifyTcb st tid f` with
a field update for `f`: look the thread up (`.objectNotFound` if it is absent or
reserved), store `f tcb` at the same key.  Behaviour is unchanged.  The frame
facts are proved once for every `f` (`modifyTcb_ok_decompose`,
`modifyTcb_scheduler_eq`, `modifyTcb_machine_eq`, `modifyTcb_preserves_objects_ne`,
`modifyTcb_preserves_objects_invExt`, `modifyTcb_notification_backward`,
`modifyTcb_kindPreservingWrite`, `modifyTcb_cdt_eq`,
`modifyTcb_preserves_badgeWellFormed`), and the per-writer lemmas of those names
are one-line instances.  The `_fromTcb` variants, which skip the lookup, are
unchanged.

### 8.10.7 Structural-Fix Discharge Index
WS-RC R4 (Structural-invariant promotions —
[`docs/audits/AUDIT_v0.30.11_WORKSTREAM_PLAN.md`](../audits/AUDIT_v0.30.11_WORKSTREAM_PLAN.md)
§8) lands four sub-tasks under the structural-fix policy (`§1.5` of
the WS-RC plan).  **All four sub-tasks are COMPLETE** with full
type-level structural promotion:

* **R4.A (DEEP-MODEL-01)** — `CNode.slots : RHTable Slot Capability`
  → `CNode.slots : SeLe4n.UniqueSlotMap Capability`.  The wrapper
  (`SeLe4n/Model/Object/UniqueSlotMap.lean`) carries
  `RHTable.invExtK` (no-duplicate-keys ∧ `size < capacity` ∧
  `4 ≤ capacity`) **structurally** at construction time via the
  smart constructors `empty`, `insert`, `erase`, `filter`, and
  `ofListWF`.  The state-level `cspaceSlotUnique` invariant is now
  **trivially derivable** via `SeLe4n.Model.CNode.slotsUnique_holds :
  ∀ (cn : CNode), cn.slotsUnique` (a one-liner projection of
  `cn.slots.hWF`).  The corresponding preservation theorems
  (`empty/insert/remove/revokeTargetLocal_slotsUnique`) likewise
  collapse to projections of the smart-constructor result's
  `hWF` field.  Structural witness theorem
  `SeLe4n.UniqueSlotMap.keys_unique`.  Since `v0.37.135` (SX53.3 part
  3.7.4.5) the wrapper is deleted: the slot map is read from the CNode's
  slot array, one cell per slot index, so slot uniqueness holds by
  construction and `slotsUnique` states that every occupied slot lies
  within the array.
* **R4.B (DEEP-CAP-04)** — `RetypeTarget` non-bypassable
  construction.  The `cleanupHookDischarged` predicate requires an
  opaque `ScrubToken` whose only public introduction is
  `SeLe4n.Kernel.ScrubToken.fromCleanup`, gated on a successful
  `lifecyclePreRetypeCleanup` outcome.  No-bypass property codified
  by `SeLe4n.Kernel.retypeTarget_implies_scrub_token_held :
  ∀ st (rt : RetypeTarget st), SeLe4n.Kernel.ScrubToken st rt.id`.
  Defined in `SeLe4n/Kernel/Capability/Invariant/Defs.lean`.
* **R4.C (DEEP-IPC-05; subsumes DEEP-IPC-01)** — a notification's
  waiters cannot hold a thread twice.  R4.C first carried this as a
  `NoDupList` waiter list; since `v0.36.82` (WS-ZA ZA4.4) the waiters are
  an intrusive first-in-first-out queue linked through the waiting TCBs
  (`TCB.ntfnPrev` / `TCB.ntfnNext`, with `Notification.waitHead` /
  `waitTail` naming its ends), as seL4's `tcbEPAppend` / `tcbEPDequeue`.
  A TCB has one pair of notification links, so a thread is linked into at
  most one place; `notificationWaiterConsistent` (the IPC invariants below) states the links'
  consistency and every transition preserves it.  A wait refuses a thread
  already blocked on the notification (`.alreadyWaiting`) before it writes.
* **R4.D (DEEP-CAP-02)** — `cspaceMutate` null-cap rejection.  Two
  witness theorems in
  `SeLe4n/Kernel/Capability/Invariant/Preservation/CopyMoveMutate.lean`:
  `cspaceMutate_rejects_null_cap` (every successful mutation
  witnesses a non-null pre-state capability) and
  `cspaceMutate_null_cap_rejected` (every null-cap input totalises
  to `.nullCapability`).  Regression tests in both
  `tests/ModelIntegritySuite.lean::cspaceMutate_from_null_rejected`
  and `tests/NegativeStateSuite.lean::NEG-MUTATE-NULL`.

The R4 closure-form discharge index is
[`docs/audits/AUDIT_v0.30.11_DISCHARGE_INDEX.md`](../audits/AUDIT_v0.30.11_DISCHARGE_INDEX.md)
§3 (sections D/E/F).  Its `True`-valued marker theorems in
`SeLe4n/Kernel/CrossSubsystem.lean` stated nothing but `True`, each a
copy of the others, and were deleted (WS-SX SX50); the structural
promotions they marked are carried by `SeLe4n.Model.CNode.slotsUnique_holds`
and the intrusive TCB queue.

### 8.10.8 Scheduler / Lifecycle Behaviour Symmetry
WS-RC R5 closes the seven scheduler/lifecycle audit findings whose
remediation is a behavioural symmetry or function-split. The phase
implements seven coherent slices (R5.A..R5.G) and lands them on the
v0.31.0 release path; see
[`docs/audits/AUDIT_v0.30.11_WORKSTREAM_PLAN.md`](../audits/AUDIT_v0.30.11_WORKSTREAM_PLAN.md)
§9 for the canonical task breakdown and the closure record in
[`docs/REGISTERED_DEBT.md`](../REGISTERED_DEBT.md) `WS-RC R5`
for the per-sub-task narrative.

* **R5.A (DEEP-SUSP-02) — `cancelDonation` split**: the suspend G3
  step's `cancelDonation` is split into `cancelBoundDonation` (in-place
  unbind) and `cancelDonatedDonation` (return-to-original-owner via
  `cleanupDonatedSchedContext`); the original name survives as a thin
  dispatcher.  Source: `SeLe4n/Kernel/Lifecycle/Suspend.lean`.  Six
  new preservation theorems in
  `SeLe4n/Kernel/Lifecycle/Invariant/SuspendPreservation.lean`.
  *Retired at `v0.37.36` (WS-SX SX8):* no live operation ran the
  three once the suspend took seL4's shape (`cancelIpcKeepingContexts`:
  the victim keeps its context), so they are deleted with their
  theorems, and `cleanupDonatedSchedContext` with them; the destroy
  path's arms are `cancelBoundDonationOnCore`,
  `cancelDonatedDonationOnCore` and `cancelDonationArmOnCore`.
* **R5.B (DEEP-SUSP-01) — PIP recomputation on resume**: `resumeThread`
  re-derives `pipBoost` from the post-suspend blocking graph via
  `PriorityInheritance.computeMaxWaiterPriority`.  Three structural
  witnesses (`restoreToReady_objectIndex_eq`,
  `restoreToReady_objects_eq_at_tid`,
  `resumeThread_pipBoost_consistent_post_restore`) in
  `SeLe4n/Kernel/Lifecycle/Invariant/SuspendPreservation.lean`.
* **R5.C (DEEP-SCH-02) — `effectivePriority` API uniformity**: new
  total form `effectiveSchedParams` returning
  `Priority × Deadline × DomainId`; bridge witness
  `effectiveSchedParams_priority_deadline_eq_resolve` in
  `SeLe4n/Kernel/Scheduler/Operations/Selection.lean`.  **R5.C.1 full
  deprecation (v0.31.2)**: the partial `effectivePriority` def + 3
  helper theorems + bridge `effectivePriority_some_eq_effectiveSchedParams`
  are RETIRED.  All callers (`TraceModel.lean`, `Preservation.lean`,
  `PriorityInheritanceSuite.lean`) migrated to `effectiveSchedParams`.
* **R5.D (DEEP-SCH-03) — shared `restoreToReady` helper**: the
  IPC-state-clearing transition shared between `cancelIpcBlocking`
  (suspend G2) and `resumeThread` (H3) extracted as `restoreToReady`
  (`SeLe4n/Kernel/Lifecycle/Suspend.lean`).  The private
  `clearTcbIpcFields` was retained as a `@[inline]` back-compat shim,
  with `clearTcbIpcFields_eq_restoreToReady` bridging the two names,
  until `v0.35.64` deleted both: nothing named them, and a retired
  spelling kept beside the live one is what this project removes.
  **The field clear itself became a named function at `v0.35.134`**:
  `restoreToReadyStaging` spelled it inline inside `updateTcb`'s lambda,
  so it had no name a second surface could call and `frozenResumeThread`
  carried its own list four fields short — including
  `pendingReceiveReply`, whose survival keeps `replyIsStashed` true and
  so makes lifecycle cleanup of that Reply answer
  `revocationRequired` with no receive pending.  `TCB.restoredToReady`
  (`SeLe4n/Model/Object/Types.lean`, beside `TCB.boostedPriority` and
  `TCB.blockingServer?`) is that function and both surfaces call it, so
  a field added to the restore reaches both by construction.
* **`v0.35.134` — the frozen resume's three scheduling steps**: the same
  cut found `frozenResumeThread` performing none of the live resume's
  scheduling work — the clear above, the `pipBoost` recompute from the
  post-restore blocking graph (live H3b), and a preemption test on the
  **effective** rather than the base priority (live H5).  The last
  disagreed with the live kernel in both directions whenever either
  thread carried an inherited boost.  The shared readings are now
  theorems rather than coincidences:
  `effectiveSchedParams_fst_eq_boostedPriority`
  (`Scheduler/Operations/Selection.lean`) states that the resolver's
  priority component **is** `TCB.boostedPriority` at every binding,
  derived from the existing pair bridge, and
  `frozenComputeMaxWaiterPriority_eq_live_reading`
  (`FrozenOps/Agreement.lean`) carries it across to the frozen waiter
  fold, quantified over every live state because the reading reads none
  of it.  Witnesses: `tests/SuspendResumeSuite.lean` SR-032/033/034,
  each computing the retired reading beside the live one.
* **R5.E (DEEP-SCH-04) — surface `.missingSchedContext`**:
  `timerTickBudget` rejects with `KernelError.missingSchedContext`
  (new discriminant 52) when a bound-budget thread references an
  absent SchedContext, replacing the pre-R5 silent `(state, false)`
  no-preempt fallback.  The Rust `KernelError` enum mirror in
  `rust/sele4n-types/src/error.rs` grows in lock-step (range
  0..=52, sentinel range 53..=254).  Mirrored in
  `FrozenOps.frozenTimerTickBudget` for cross-phase consistency.
* **R5.F (DEEP-SCH-05) — explicit `rotateToBack` precondition**:
  two new assertion theorems
  (`rotateToBack_requires_membership`,
  `rotateToBack_priority_eq_threadPriority`) in
  `SeLe4n/Kernel/Scheduler/RunQueue.lean` discharge the
  membership precondition formally.  Function definition unchanged.
* **R5.G (DEEP-SCH-06) — domain propagation in
  `schedContextConfigure`**: domain-propagation block mirroring the
  existing priority-propagation block, closing the
  `boundThreadDomainConsistent` invariant-drift path.  Two witness
  theorems in `SeLe4n/Kernel/SchedContext/Invariant/Preservation.lean`
  (`schedContextConfigure_bound_tcb_domain_eq`,
  `schedContextConfigure_domain_noop_when_eq`).

R5 test coverage: 4 + 2 + 2 + 3 + 1 = 12 new Lean regression tests
(in `SuspendResumeSuite`, `PriorityManagementSuite`,
`NegativeStateSuite`), 1 new discriminant pin in
`SyscallDispatchSuite`, 23 surface anchors in `LivenessSuite`, and 2
new Rust tests (`decode_missing_sched_context_error` unit,
`missing_sched_context_decode` conformance).  AK7 cascade monotonicity
baseline retained at the v0.30.11 floor.

### 8.11 buildChecked Runtime Invariant Validation
All test states use `BootstrapBuilder.buildChecked` instead of `build`:

- **Runtime structural validation**: No duplicate ObjIds, lifecycle type-tag
  matching, runnable threads reference existing TCBs, CNode capacity bounds,
  current thread in runnable list.
- **31 post-mutation invariant checks** in the trace harness covering all
  major transition families (IPC, VSpace, lifecycle, scheduler, capability).

### 8.11.1 Capability Revocation (`seL4_CNode_Revoke`, WS-RR RR8.16)

`SyscallId.cspaceRevoke` (discriminant 35) revokes every capability derived
from the one in the named slot of the invoked CNode.  It was added at
`v0.35.190`: the revocation family was verified machinery with **no ABI path**
— `API.lean` carried no revocation arm at all, so no capability a thread could
present revoked anything — which the reachability census found and the
implement-the-improvement rule says to close by wiring the syscall rather than
documenting its absence.

**What the arm dispatches, and why.**  `cspaceRevokeCdtFinalising`, which
walks the derivation tree, not the local `cspaceRevoke`.  The local primitive reaches only the
*containing* CNode, so a derived capability copied into any other CSpace would
survive a revocation that claimed to destroy it; the CDT walk follows the
derivation tree across arbitrary CNodes.  No derivation is ever in flight
between syscalls: a blocked sender's extra capabilities are looked up in its
CSpace by the receive that takes its message (`v0.36.92`, WS-ZA ZA4.7), so a
capability revoked while the sender waits is never transferred and the walk
needs no sweep over parked messages.

**What it destroys: exactly the source's derivations (`v0.36.1`).**  Until
`v0.36.1` every entry point opened with the local `cspaceRevoke`, which matches
on the capability's **target**: it deleted an independently rooted capability to
the same object and the source's own parent when they shared the CNode, and it
left their CDT nodes mapped to the emptied slots, so their own derivations could
no longer be revoked by anyone.  The revocation now opens with a read of the
source slot (with the same refusal set and no writes), so it destroys exactly
the source's CDT descendants, in every CNode including its own, which is seL4's
`cteRevoke` (read at `13.0.0`).  Every live
capability-install path records its derivation edge, so nothing derived escapes
the walk; `tests/SyscallDispatchSuite.lean` SD-059 and
`tests/OperationChainSuite.lean`'s `revokeLeavesIndependentSibling` are the
witnesses.

**How it destroys them: `cteRevoke`'s loop (`v0.36.111`, WS-ZA ZA5.3 part 8).**
The source slot's capability is checked before any write
(`cspaceRevokeAdmitted`); then the revoke phase of the delete loop
(`deleteLoopK`, since `v0.37.116`) reads the source's first-child link, and
while there is one, deletes that child: its plain delete when the child
finalises nothing, otherwise its zombie passes and final delete.  Each delete
splices the child out of the tree, its own children moving up to the source, so
the loop reaches every descendant; the loop has no fuel and stops at a
preemption point after 100 units (WS-SX SX53.3 part 2).  Every step is a
finalising delete, so each destroyed frame capability's mapping goes with it,
and the chain theorem (`deleteLoop_slotsShrink`, `FinalisingDeleteChain`)
carries every invariant a single delete preserves.  The general revocation this replaced (a
materialized descendant walk with a batch teardown afterwards) and its strict,
streaming and transactional variants were removed with it.

**ABI.**  The delete's layout — one message register naming the slot
(`decodeCSpaceDeleteArgs`) — since both name one slot of the invoked CNode.
The authority is the **write** right on that CNode, not `.grant`: grant
authorises *creating* a derivation (mint/copy/move), and destroying one is not
that authority.  The return shape is `.unit`.

**The source slot survives.**  Revocation destroys a capability's derivations,
not the capability itself, which is what distinguishes it from the delete.

**A delete splices its node out.**  `cspaceDeleteSlot` never refuses because
the slot has derived capabilities.  The deleted slot's node leaves the tree with
its edges, and each child it had is derived from the node's own parent instead,
by the operation it was derived by (`CapDerivationTree.spliceNode`,
`spliceDeletedCdtNode`), as seL4's `cteDelete` unlinks a capability from the
mapping database: the children take the deleted slot's place among its
siblings, in order, and a root's children take its place in the root chain
(since `v0.36.126`, below).  Revoking an ancestor
therefore still reaches every capability derived through the deleted one, and
the delete's outcome is the core delete's alone
(`cspaceDeleteSlot_isOk_iff_core`): refusing while children existed let a
thread holding a derived copy decide whether another thread's delete succeeded,
a channel between them.  The splice keeps the tree acyclic, since each new edge
shortcuts a two-edge path (`spliceNode_edgeWellFounded`), and the slot links
agreeing with it (`LinksAgree.spliceNode`).  Every destroyer of a slot takes the
same step (`spliceDeletedCdtNode`): retyping a CNode for each slot it held, and
the local revoke for each sibling it empties (`detachRevokedSlots`).  So the
tree holds exactly the derivations of live capabilities, and no sequence of
copies and deletes grows it (`v0.36.101`).

**The slot is the derivation node** (`v0.36.103`, WS-ZA ZA5.3 part 2).  As
seL4's `cte_t` is its own mapping-database node, a derivation edge joins two
slots (`CapDerivationEdge` over `SlotRef`), and the tree is the list of those
edges (since `v0.36.106` also linked through the slots, below).  There is no node identifier, no node counter and no
slot-to-node table: a copy, mint or IPC transfer adds an edge between the two
slots (`CapDerivationTree.addEdge`), a move carries the source's edges to the
destination (`CapDerivationTree.moveNode`), a delete splices the slot out, and a
revoke walks the descendants of the slot itself (`descendantsOf addr`, read
along the slot links since `v0.36.106`) and
removes each one it deletes (`CapDerivationTree.removeNode`).  A transferred
capability names the slot it was resolved from (`TransferCap.srcSlot`), and
completeness reads the tree directly: every slot an edge names lies in a live
object (`cdtCompleteness`).  None of these steps allocates a node, so a
capability operation writes only the slots it names and the tree's edge list
(and, since `v0.36.106`, those slots' links).

**Capability operations write in place** (`v0.36.104`, WS-ZA ZA5.3 part 3).
Copy, mint, move and reply-cap mint split into an admission check and a perform
step, as seL4's decode and perform: the routed arm decides every refusal on the
state it was given (`cspaceCopyAdmitted`, `cspaceMintAdmitted`,
`cspaceMoveAdmitted`, `mintReplyCapAdmitted`), then hands that state alone to
the perform step, which rewrites the CNode in its store slot
(`SystemState.storeCNodeWith`) and the tree in its field
(`SystemState.modifyCdt`).  Each perform is proven equal to the operation on an
admitted state (`cspaceCopy_of_admitted` and its siblings), so the spec
functions and their theorems are unchanged.  The hash index computes a slot's
ideal position as a word remainder when the capacity fits a word
(`idealIndexImpl`, proven equal to `idealIndex`), so no lookup builds a big
number for a hash at or above 2^63.

**A slot the tree names holds a capability** (`v0.36.105`, WS-ZA ZA5.3 part 4).
`cdtCompleteness` requires every slot a derivation edge names to hold a
capability in a live CNode, so an empty slot is outside the tree.  That is what
keeps the tree acyclic as it grows: copy, mint, reply-cap mint and IPC
capability transfer install into a slot the insert found empty, so the new edge
reaches a fresh node (`cdt_addEdge_after_insert`), and a move renames its node
onto an empty slot (`moveNode_edgeWellFounded`).  Each of these proves the
post-state tree complete and acyclic from its pre-state bundle.  A destroyer
holds the relaxed form (`capabilityInvariantBundleOff`) between emptying a slot
and taking it out of the tree; the splice, the move's rename and the local
revoke's detach restore the full form.

**The derivation tree links through the slots** (`v0.36.106`, WS-ZA ZA5.3
part 4), as seL4's mapping database.  The tree is its edge list
(`CapDerivationTree.edges`), with `parentOf` and `childrenOf` read off it; the
child and parent index maps are gone.  Each CNode slot holds four links, its
parent, first child, previous and next sibling, as two words each in
`CNode.links` (a CNode word and a slot word, 0 for none), and a capability
bundle conjunct says they agree with the tree (`cdtLinksAgree`,
`LinksAgree`): a slot's parent link is its tree parent, its first-child link the
newest of its children, and its sibling links its neighbours among its parent's
children.  Every tree update is paired with its link writes
(`SystemState.cdtAddChild`, `cdtSplice`, `cdtMove`), each writing
only the link words of the slots the step touches and proven to keep the
agreement (`cdtAddChild_agree` and its siblings); a splice of a slot outside
every CNode is the identity.  The executable reads walk the links:
whether a slot has children is one word (`hasCdtChildren`, through
`SystemState.linkHasChild`), a node's children are its first-child link and the
next links after it (`linkChildrenOf`), and the revoke's descendants are the
breadth-first walk over those (`linkDescendantsOf`), each proven equal to the
tree's read under the agreement (`linkHasChild_eq`, `linkChildrenOf_eq`,
`linkDescendantsOf_eq`).  A boot CNode carries no link (`CNode.linksClear`, part
of `bootSafeObjectCheck`), retype admits a new CNode only with its links clear,
and the information-flow projection reads a CNode with its links cleared
(`CNode.withoutLinks`), so the links are never observable.  A link write may
reach a slot in a CNode the operation does not name, so the links' lock subject
is the derivation tree's, `stateLevelLock`: every link writer holds it for write,
and the one CNode writer that relinks nothing, `.vspaceMap`, holds it for read,
so it meets every link writer on one key
(`vspaceMap_capabilityOps_share_serialization`).

**Delete and revoke check, then perform** (`v0.36.107`, WS-ZA ZA5.3 part 4;
every delete since `v0.36.110`, every revoke since `v0.36.111`).  A destroying
step names the page tables it may orphan from the capability it destroys, read
before the step (`slotPageTables`), as seL4's `finaliseCap` acts on the
capability being destroyed; it never compares the state before the step with the
state after it.  A delete is admitted when its CNode exists
(`cspaceDeleteFinalisingAdmitted`); one whose capability finalises nothing
(`capabilityFinalisesNothing`: no recorded mapping, not a page table) is the
plain slot write and splice (`cspaceDeletePerform`, proven equal to the
finalising delete by `cspaceDeleteSlotFinalising_of_admitted`), and any other is
that write and splice followed by the teardown, which cannot refuse
(`cspaceDeleteFinalisingPerformAt`).  A revoke is admitted when its source slot
holds a capability (`cspaceRevokeAdmitted`) and runs seL4's `cteRevoke` loop,
deleting and finalising the source's first child until it has none
(`cspaceRevokePerformAt`, the delete loop's revoke phase); each delete splices the
child's children under the source, so no descendant list is built, and every
property the finalising deletes keep the revoke keeps
(`cspaceRevokeCdtFinalising_closed`).  The dispatcher runs both through
`RefusalCarrying.ofChecked`, so the store is written in place.

**The ghost tree** (`v0.36.108`, WS-ZA ZA5.3 part 5).  The derivation tree's
edge list is `Erased` (`CapDerivationTree.edgesGhost`); its reads (`edges`,
`childrenOf`, `parentOf`, `descendantsOf`) are noncomputable, so executable code
reads the tree only through the slot links.  At run time the tree is one word,
`edgeBound`, an upper bound on its edge count (`edges_length_le`): adding an
edge or moving a slot raises it by one, a splice or removal keeps it, and it
fuels the link walks, the revoke loops and the spec's descendant walk.  The
frozen state carries the same tree.  The runtime invariant checks read the tree
through the links (`cdtLinksConsistentCheck`: every link is answered by its
partner).  The capability bundle has seven conjuncts: the slot-count bound is a
theorem of every CNode since part 1 (`CNode.slotCountBounded_holds`), so it
left the bundle with every preservation hypothesis that carried it, and boot's
CNode shape no longer checks it.

**The tree in seL4's MDB order** (`v0.36.126`, WS-ZA ZA5.4 part 15).  The
tree's preorder is seL4's mapping-database list.  The slots with no parent
form one sibling chain (`CapDerivationTree.rootChains`, ghost), so every slot
in the tree has its previous and next links; a parentless slot no chain lists
is a root alone.  An insert puts the new child first under its source, which
is right after the source in preorder (`addEdge`); a delete puts its children
where it was among its siblings (`spliceNode`, the link writer
`linkSpliceNode` walking the children once to re-parent them and closing the
run onto the deleted slot's neighbours); a move keeps the slot's place
(`moveNode`, `linkMoveNode`); and appending a root links it after the chain's
last slot (`appendRoot`, `cdtAppendRoot`).  `LinksAgree` reads a root's
sibling links off its chain, and each writer is proven to keep it
(`LinksAgree.spliceNode_links`, `moveNode_links`, `appendRoot`, `addChild`;
the state-level `cdtSplice_agree`, `cdtMove_agree`, `cdtAppendRoot_agree`,
`cdtAddChild_agree`).  The preorder is a relation
(`CapDerivationTree.TreeOrder`: the forest's preorder from the root chain,
duplicate-free, listing every slot the tree names, over at most one chain),
unique when it exists, and each tree write maps it: an insert after its
source (`TreeOrder.addEdge`, for a source the tree names), a delete by
removing the slot (`TreeOrder.spliceNode`), a move by renaming it
(`TreeOrder.moveNode`), a root append at the end (`TreeOrder.appendRoot`).

**Boot links its capabilities** (`v0.36.126`).  As seL4's
`create_initial_thread` derives the initial thread's capabilities from the root
CNode's, the started boot ends by linking the configuration's capabilities
into the tree (`linkBootCapabilities`, the last stage of
`bootFromPlatformCheckedStartedFor`).  It walks every configured CNode's
occupied slots and then every configured thread's CSpace and VSpace slots
(`bootCapabilitySlots`); the first slot naming a target is appended to the root
chain, and each later slot naming it becomes a copy child of that root
(`bootLinkSlot`), so a thread's space capability is derived from the CNode slot
naming the same object, and the slots naming one target are one contiguous
preorder run.  `BootLinks.Sound` is what each step keeps, and
`linkBootCapabilities_bootLinkedShape` turns a boot-shaped state into one of
linked boot shape (`bootLinkedShape`): the objects agree with the pre-link ones
off their links (`bootObjectShapeOffLinks`), and the tree is complete, acyclic,
spelled by the links and has a preorder (`bootDerivationTreeSound`).  The
unchecked `bootFromPlatform` and the idle stage keep an empty tree.

**Each slot owns its record** (`v0.36.109`, WS-ZA ZA5.3 part 6).  A CNode keeps
a capability record for each of its slots for its whole life, as seL4's
`cte_t` (`CNode.spare`, made with the CNode by `spareCellsFor`).  The records
are a `Squash`, so logically a single value: no theorem reads them, and a CNode
is its other fields (`CNode.ext_of_fields`).  Clearing a slot keeps its
capability as the slot's record (`SpareCells.keep`), and so does a filter that
drops slots (`CNode.filterSlots`, through `SpareCells.keepFiltered`); writing a slot takes the
record out and writes the new capability's fields over it
(`CNode.insertCellWith`, `Capability.overwrite`).  A reply capability's
target is the one its reply object holds (`Reply.capTarget`, equal to
`.replyCap` of the object's id by `capTarget_eq`), so a reply-capability mint
shares it (`replyCapTargetIn`) and builds nothing whatever record the slot
keeps; a copy writes the source's fields with no mapping record straight over
the destination's record (`cspaceCopyPerformImpl`).  The insert
and remove the theorems read are unchanged; the compiled forms are
`@[csimp]` replacements proven equal to them.  A capability's badge is a word
and a flag (`Capability.badgeWord`, `Capability.badged`), read through the
`Capability.badge` view and written by `Capability.withBadge` and
`Capability.ofParts`; the mint invocation hands the register's badge word to
its perform step, 0 meaning no badge (`cspaceMintPerformAt`).  The send, call
and reply fast paths pass the invoked capability's word and flag on as they
are (`regMessageFrameW`, equal to `regMessageFrame` of `Badge.opt`), a blocked
sender records them in its TCB (`recordSendCapWords`), and a receive from a
blocked sender reads them back from the TCB, so a badged IPC builds no
`some badge`.  Copy, move, delete, mint, revoke, both reply-capability
operations and badged send, call, reply and receive allocate nothing.

**Invariants.**  `cspaceRevokeCdtFinalising_preserves_ipcInvariantFull` carries
the arm in the capability-only dispatch payoff, through the loop's closure
theorem (`cspaceRevokeCdtFinalising_closed`: any property every finalising
delete preserves, the revoke preserves), and so does
`cspaceRevokeCdtFinalising_preserves_capabilityInvariantBundle`, from the
finalising delete's own (`cspaceDeleteSlotFinalising_preserves_capabilityInvariantBundle`:
the delete keeps the bundle and the teardown writes no CNode, reply object or
derivation edge).  On a state the bundle holds in the revocation is complete:
the source has no children afterwards
(`cspaceRevokeCdtFinalising_ok_childless`), since each first child the loop
reads is in the tree, so its CNode is live (`cdtCompleteness`) and its delete
is admitted, and each delete splices one edge out of the tree
(`spliceNode_edges_length_lt`), so the fuel, one more than the edge bound, is
never exhausted first.  Three things that chain records:

- `donationReadAgreement` no longer demands `pendingMessage` **equality**.  The
  in-flight sweep is the one transition in the tree that rewrites a
  `TCB.pendingMessage` to a *different* value while the thread stays blocked,
  and equality was strictly more than the bundle reads — only
  `allPendingMessagesBounded` and `blockedThreadsPendingMessageConsistent` read
  the field.  The relation is `pendingMessageReadAgrees` (presence agrees,
  boundedness transfers) and the sweep's write is a *drop*
  (`TCB.pendingCapsDropped`: every other field equal, registers kept,
  capability array shorter), which both conjuncts survive.
- The loop's induction is **predicate-free and lives beside its definition**
  (`deleteLoop_slotsShrink`, `FinalisingDeleteChain`), so the capability
  bundle's argument, the IPC bundle's and the teardown's are one answer rather
  than three: each discharges its property for one finalising delete.
- The arm declares **no static lock footprint**, and that is a decision: the
  CDT walk's CNode set is state-discovered and unbounded while a `LockSet` is
  capped at `maxLockSetSize`, so a footprint naming only the source CNode would
  be *false* of the transition.  `declaresStaticLockFootprint` is the total
  classification that records it, and the SM3.B inventory's coverage theorem is
  stated over that rather than against `SyscallId.count`.

**Information flow.**  Classified `.inert`, on the *scope* ground
`.cspaceMint` rests on rather than the self-loop ground its CSpace siblings do.
It writes no content-tracked field: since `v0.36.92` the walk no longer
rewrites parked messages, so the Tier-1 reach gate needs no
`CONTENT_WRITE_EXEMPT` entry for it.

**Frozen surface.**  No mirror: the traversal's per-node step ends in
`cdt.removeNode`, a *key removal* from the derivation tree, and the frozen CDT
is four `FrozenMap`s with no `erase` — the same reason the two service
operations give.

**Witness.**  `tests/SyscallDispatchSuite.lean` SD-059 drives the live dispatch
on a state whose derivation lives in a **second** CNode, computing the retired
local-only reading beside it (spelled in the suite and nowhere else), so the
assertions are known to discriminate; a mutation of the arm to the local
variant fails exactly the one that names the claim.

### 8.12 Scheduling Context Objects
A `SchedContext` is a first-class kernel object containing CPU budget, period,
priority, deadline, and domain parameters for CBS (Constant Bandwidth Server)
scheduling. Threads bind to SchedContexts via the `schedContextBinding` field
(unbound | bound | donated). `effectiveSchedParams`
(`Scheduler/Operations/Selection.lean`) is the canonical accessor: the
**deadline** comes from the SchedContext the thread runs on, the **domain**
from the one it owns, and the **priority** from the thread's own field at
every binding, since `v0.35.133` gave a base priority one home.  (A second
accessor, `threadSchedulingParams`, stood in `Model/Object/Structures.lean`
as the Z1-N migration bridge and still read the reservation's priority; it had
no consumer and is deleted at `v0.35.134` — PR #897's review.)

Key types: `Budget` (CPU time in ticks), `Period` (replenishment period),
`Bandwidth` (budget/period pair for admission control), `ReplenishmentEntry`
(CBS replenishment event), `SchedContextBinding` (thread ↔ SchedContext relationship).

#### 8.12.1 CBS Budget Engine
The CBS budget engine (`Kernel/SchedContext/Budget.lean`) provides pure-function
budget management operations with machine-checked invariants:

- **Budget consumption**: `consumeBudget` decrements `budgetRemaining` with
  saturating arithmetic (cannot go negative).
- **Replenishment scheduling**: `scheduleReplenishment` creates a
  `ReplenishmentEntry` eligible one period in the future and truncates the
  replenishment list to `maxReplenishments` (= 8).
- **Replenishment processing**: `processReplenishments` partitions the
  replenishment list by eligibility time, sums eligible amounts, and refills
  `budgetRemaining` capped at the configured `budget` ceiling via `applyRefill`.
  `applyRefill` also synchronizes `isActive` to reflect whether budget is positive.
- **CBS deadline rule**: `cbsUpdateDeadline` assigns `deadline := currentTime +
  period` when a SchedContext is replenished after budget exhaustion.
- **Combined entry point**: `cbsBudgetCheck` composes consume → exhaust check →
  replenishment scheduling → processing → deadline update into a single
  atomic step returning `(updatedSc, wasPreempted)`.
- **Admission control**: `admissionCheck` verifies that adding a new SchedContext
  does not exceed total utilization of 1000 per-mille (100% bandwidth).

Invariants (`Kernel/SchedContext/Invariant/Defs.lean`):
- `budgetWithinBounds`: `budgetRemaining ≤ budget ≤ period`
- `replenishmentListWellFormed`: bounded length, no zero-amount entries
- `replenishmentAmountsBounded`: each entry's amount ≤ configured budget
- `refillsConserved`: the head refill and every pending refill sum to the
  configured budget and fit the context's storage (`maxReplenishments`)
- `schedContextWellFormed`: 5-conjunct bundle (`wellFormed ∧ budgetWithinBounds ∧
  replenishmentListWellFormed ∧ replenishmentAmountsBounded ∧ refillsConserved`)

Each charging step preserves the bundle (`chargeBudget_preserves_schedContextWellFormed`,
`releaseReadyHead_preserves_schedContextWellFormed`,
and `refillUnblockCheck_preserves_schedContextWellFormed`).
Bandwidth isolation is `refill_window_bound` (`Kernel/SchedContext/Budget.lean`):
from a context whose refills total its budget, over any time-ordered sequence of
runs, forfeits and releases, the units it runs in any window `[w, w + period)`
number at most its budget — seL4-MCS's sliding-window guarantee for sporadic
servers.

#### 8.12.2 Replenishment Queue
The system-wide `ReplenishQueue` (`Kernel/SchedContext/ReplenishQueue.lean`)
tracks when each SchedContext's budget becomes eligible for refill. The queue
is a sorted list of `(SchedContextId, eligibleAt)` pairs with a cached `size`
field, enabling O(1) `peek`/`hasDue` and O(k) `popDue` (prefix split).

Since `v0.36.166` (WS-ZA ZA6.3) this list is the ghost abstract queue: the
executable queue is singly linked through the scheduling contexts, one entry
per context keyed by its earliest pending refill, and `releaseQueueRefined`
ties the links to the list (§ the ZA6.3 entry above).  The kernel's insert,
removal, requeue and drain write the links (`releaseInsertOn`,
`releaseRemoveOn`, `releasePlace`, `drainDueOnCore`); the list operations
below are the specification they are proven against.

Operations: `insert` (sorted O(n)), `popDue` (prefix split O(k)), `remove`
(filter O(n)). Invariants: `pairwiseSortedBy` (recursive adjacency predicate),
`replenishQueueSorted`, `replenishQueueSizeConsistent`, `replenishQueueConsistent`
(parameterized by object store lookup). 13 preservation/membership theorems
including `insert_preserves_sorted`, `popDue_preserves_sorted`,
`splitDue_length_additive`, `mem_insertSorted`.

#### 8.12.3 Scheduler Integration
The CBS budget engine and replenishment queue are wired into the scheduler via
`effectiveSchedParams` (the total successor to the retired
`effectivePriority`; resolves scheduling params from SchedContext if bound, TCB
fields if unbound), `hasSufficientBudget` (budget eligibility predicate),
`chooseThreadEffective` (budget-filtered selection chain), and `timerTickBudget`
(3-branch: unbound legacy / bound decrement / bound exhaustion+preempt).

6 new invariants: `budgetPositive`, `currentBudgetPositive`,
`schedContextsWellFormed`, `replenishQueueValid`, `schedContextBindingConsistent`,
`effectiveParamsMatchRunQueue`, `boundThreadDomainConsistent` (AE3-A: enforces
`tcb.domain = sc.domain` for all bound thread-SchedContext pairs). Extended
bundle: `schedulerInvariantBundleExtended` (16-tuple: original 9 + 7 new).
Backward compatible: existing `chooseThread`/`schedule`/`timerTick`/`handleYield`
preserved unchanged.

#### 8.12.4 Capability-Controlled Thread Binding
3 new `SyscallId` variants: `.schedContextConfigure` (17), `.schedContextBind`
(18), `.schedContextUnbind` (19). Capability-gated operations:
`validateSchedContextParams`, `schedContextConfigure` (validate + admit + store),
`schedContextBind` (bidirectional TCB↔SchedContext binding + RunQueue
re-insertion + domain consistency enforcement: `tcb.domain == sc.domain`
required), `schedContextUnbind` (unbind + preemption guard + RunQueue
removal). Since `v0.36.167` (WS-ZA ZA6.4) the configure is invoked on a
per-core SchedControl capability, not on the context's own, and the
kernel-internal `schedContextYieldTo` budget transfer, which broke refill
conservation, is removed (seL4's `seL4_SchedContext_YieldTo` invocation is
built in ZA6.5 to ZA6.29: ZA6.5's consumed-time accounting landed at
`v0.36.168` and the invocation itself at `v0.36.192`). 7
preservation theorems including `schedContextBind_output_bidirectional` and
`schedContextConfigure_admission_excludes_eq`. API dispatch via
`dispatchCapabilityOnly` shared path.

Since `v0.35.182` (WS-RR RR8.12 Cut B2) the bind also **places** a parked
runnable thread on its home core — seL4-MCS's `schedContext_bindTCB` tail
(`if (isSchedulable(tcb)) { SCHED_ENQUEUE(tcb); … }`, read at `13.0.0`) — under
`bindPlacesParkedThread`, and since `v0.36.1` (PR #900 review) only when the
reservation being bound has budget left: the guard's fourth conjunct is
`sc.budgetRemaining.isPositive`, which is the selector's own reading
(`bindPlacesParkedThread_budget_eq_hasSufficientBudget`).  A thread bound to an
exhausted reservation therefore stays parked
(`schedContextBind_leaves_unplaced_of_exhausted`) rather than joining a run
queue the selector would skip forever.  What the bind does not do is seL4's
`postpone`: the unbind purges the reservation's replenish-queue entry and nothing
re-arms it, so the parked thread waits for its manager — the WS-CB residual in
[`REGISTERED_DEBT.md`](../REGISTERED_DEBT.md) table C.

#### 8.12.5 API Surface & Syscall Wiring
2 error-exclusivity theorems (`decodeSchedContextConfigureArgs_error_iff`,
`decodeSchedContextUnbindArgs_error_iff`); the bind's thread is extra capability 0
(`schedContextBindArgsOf`, WS-SX SX6.4), read from no message word.
4 frozen SchedContext operations (`frozenSchedContextConfigure`,
`frozenSchedContextBind`, `frozenSchedContextUnbind`, `frozenTimerTickBudget`).

**PR #897 review (`v0.35.96`): the frozen bind and unbind mirror the live guards
and the live clears.**  `frozenSchedContextBind` refuses, in the live order and
with the live error codes, a reservation that heads a reply stack
(`.illegalState`), a cross-domain bind (`.invalidArgument`) and a thread whose own
reply frame is on a live stack (`.illegalState`, decided by
`frozenReplyFrameOnLiveStack`, which asks one-step **reciprocity** rather than
`next.isSome`); it propagates `sc.priority` to the bound TCB, as AK2-B's live
write does, so a frozen post-bind state no longer falsifies
`boundThreadPriorityConsistent`.  (Both operations also cleared the reservation
origin the live ones cleared, until WS-SX SX12 deleted that field.)
Before this cut the mirror carried one of the four refusals, neither write, and so
**succeeded where the kernel refuses** — the direction that matters on a
differential surface.  Witnessed by `FO-047` / `FO-047b` / `FO-047c`, each refusal
half paired with a control asserting the live side really refuses.
`enforcementBoundary` expanded 22→25 entries (3 new `.capabilityOnly` SchedContext
operations). `frozenOpCoverage_count` increased 12→15 (it is **18** at `v0.36.38`, counted over `SyscallId.all`, after `.vspaceMap`/`.vspaceUnmap` stopped being claimed on the strength of a read-only lookup).

#### 8.12.6 Invariant Composition & Cross-Subsystem
3 new cross-subsystem predicates: `schedContextStoreConsistent` (every
SchedContext in the object store satisfies `schedContextWellFormed`),
`schedContextNotDualBound` (no SchedContext simultaneously bound to two threads),
`schedContextRunQueueConsistent` (RunQueue threads have bound SchedContext with
positive budget or are legacy-unbound). `crossSubsystemInvariant` extended from
5 to 8 predicates. `proofLayerInvariantBundle` extended from 9 to 10 conjuncts
(added `schedulerInvariantBundleExtended`). `bootSafeObject` extended with
SchedContext `schedContextWellFormed` requirement (6th conjunct). Field-
disjointness: 16 pairwise witnesses for 8 predicates, 3 new frame lemmas.

#### 8.12.7 SchedContext Donation
SchedContext donation enables **passive servers** — threads that consume zero
CPU when idle by borrowing the client's SchedContext during IPC Call/Reply, **at
every call depth** since WS-OD OD4 (v0.35.2; see *The push writes it* below).

**Protocol**: (1) Client calls server via `endpointCall`. If server is passive
(`.unbound`), the client's *effective* SchedContext — the one it holds, bound or
itself donated — is donated via `donateSchedContext`, which also pushes a frame
onto that context's reply stack. (2) Server executes on the client's budget. (3)
Server replies via `endpointReply` — `returnDonatedSchedContext` pops the head
frame and returns the SC to the thread the stack names: the original owner at the
bottom, the outer caller one level up. (4) Server becomes passive (`.unbound`,
removed from RunQueue).

**The hand-off happens at the rendezvous, on whichever side reaches it** (WS-OD
OD3.6, v0.34.129). A client that Calls an endpoint with no receiver waiting
blocks `.blockedOnCall`, keeping its binding; the donation then belongs to the
*receive* that dequeues it — seL4-MCS's `receiveIPC` → `maybeDonateSchedContext`.
`.replyRecv` performed that step and `.receive` did not, so a passive server
taking its **first** request with `seL4_Recv` ran the client's work charged to no
reservation, while the same server taking its later requests with
`seL4_ReplyRecv` was charged correctly. Both receiving arms now run one shared
step, `applyReceiveRendezvousDonation`, whose guard `rendezvousDequeuedCall` is
the same predicate that discharges the donation's caller-blocked proof
obligation; `replyRecvReturnDonation` calls it rather than carrying its own copy.
The step is the identity wherever there is nothing to donate, so every result
taken before it survives on the states it held for.

**...and the hand-off carries the caller's priority, not only its budget**
(WS-OD OD3.14, v0.34.141). A donation moves the scheduling context, hence the
caller's **base** priority; `resolveEffectivePrioDeadline` is
`max basePrio pipBoost`, so the caller's inherited **boost** — what
`propagatePipChainCrossCore` installs by walking `blockingServer` — travelled by
no route at all on the `.receive` arm. A chain `D → C → S`, with `D` blocked on
`C` dequeued into `.blockedOnReply` on the passive server `S`, therefore
left `D`'s priority stopping dead at `C`: **unbounded priority inversion**, on
the arm a passive server takes its first request with, and biting even with no
donation, since `applyCallDonation` is the identity for an already-`.bound`
receiver that still gains the waiter. `applyReceiveRendezvousHandoff` is the
donation and the chain walk under **one** reading of `rendezvousDequeuedCall`,
so the two provably fire on the same states. The same defect existed at a
sibling: `.replyRecv`'s walk starts at the *recorded server*, which is the
receiver only on a non-delegated reply, so `applyReceiveLegPipHandoff` adds the
receiver's walk gated on the equality that makes the first walk be it.
`maxLockSetSize` does not move — a blocking chain is state-discovered and
unbounded, so its locks are declared through the `pipChainStart_<τ>` markers the
SM3.C walker consumes rather than through `lockSet_<τ>`, which is what keeps the
static footprint honest; the marker family grows with the *walks* rather than
the syscalls, and `.replyRecv` declares two.

**One ReplyRecv transition** (audit IPC-2, `v0.36.49`). The `.replyRecv` arm of
both dispatch tables calls `endpointReplyRecvOnCore`
(`SeLe4n/Kernel/IPC/CrossCore/EndpointReplyRecv.lean`): reply leg, donation pop,
capability-installing receive leg that re-links the same Reply object, post-receive
donation, receive-leg priority hand-off, then the two return-frame stagers. Before
`v0.36.49` that name belonged to a two-leg composite (reply then bare receive) that
no arm called, while the live body was `replyRecvBody` in `API.lean`; the composite
and its theorems were deleted and the live body took the name, so the theorems that
name it — `endpointReplyRecvOnCore_preserves_ipcInvariantFull`
(`IPC/Invariant/DispatchPayoff.lean`), `endpointReplyRecvOnCore_confinedToCores`,
`endpointReplyRecvOnCore_crossCoreNonInterference` (the `.endpointReplyRecvDispatch`
inventory entry) and `schedLockSet_endpointReplyRecvOnCore_coversWrites` — are about
the code the syscall runs. The proofs of its two donation halves and footprint are
in `IPC/CrossCore/EndpointReplyRecvInvariant.lean`.  Since `v0.36.206` the arm
calls `replyRecvTransferOnCore`, the composite at the answer the previous
caller's fault record selects (`endpointReplyRecvAnsweringOnCore`): on an
unfaulted caller it is `endpointReplyRecvOnCore`, on a faulted one the reply leg
carries the empty message and the last stage is the fault reply's restart or
abandon (see the fault-handling section).  The theorems above are stated over
every answer, so they cover both; the arm's scheduler footprint is
`schedLockSet_replyRecvTransferOnCore`, whose write set appends the abandon's
core (`replyRecvAnswerCores`), and its coverage is
`schedLockSet_replyRecvTransferOnCore_coversWrites`.

**Architecture**: Donation is implemented as post-processing around the IPC
transport legs (the cross-core dispatch wrappers and `endpointReplyRecvOnCore`),
preserving all existing IPC invariant proofs unchanged. Core
IPC functions (`endpointCall`, `endpointReply`, `endpointReplyRecv`) are not
modified. Key helpers: `donateSchedContext`, `returnDonatedSchedContext`,
`applyCallDonation`, `applyReplyDonation`, `cleanupPreReceiveDonation`.

**Error propagation** (AH2-A/B, v0.27.3): `applyCallDonation` and
`applyReplyDonation` return `Except KernelError SystemState` (not bare
`SystemState`). Errors from `donateSchedContext` are propagated to callers
instead of being silently swallowed. All 7 call sites in `API.lean` and
`Donation.lean` use match-based error handling. Preservation theorems
(`applyCallDonation_scheduler_eq`, `applyCallDonation_machine_eq`,
`applyReplyDonation_machine_eq`, `applyCallDonation_preserves_projection`)
carry an explicit `h : ... = .ok st'` success hypothesis.

**De-threading and payoff status** (WS-RR RR3.1–RR3.26, v0.34.43).  Every
`*_preserves_ipcInvariantFull` theorem now *establishes* each conjunct from its
pre-state and the step rather than assuming it of its own post-state: the Tier-0
gate `scripts/check_ipc_invariant_dethreading.py` reports **zero** conjuncts
bound on a post-state across all **210** statements in the family (the
`*_establishes_ipcInvariantFull*` composites included), with the conjunct
set, the bundle family and each bundle's pre-state all derived from the sources
rather than listed, and prints `[PASS] ipcInvariantFull is de-threaded end to
end`.  The figure quoted here is not gated: WS-RR RR7.28 held it to the
measurement, and `v0.36.42` retired that check with the other documentation
checks, so re-measure it with the script's `--report` when the family grows.  The pre-state conditions that replaced them are collected
and, where possible, *derived* in
`SeLe4n/Kernel/IPC/Invariant/Reachability.lean` (`ipcReachable`, proved
inhabited by the boot state).  The top-level dispatch payoff **exists**:
`dispatchCapabilityOnly_preserves_ipcInvariantFull` (`SeLe4n/Kernel/API.lean`,
production) covers every capability-gated arm over the per-arm bundle layer
`SeLe4n/Kernel/IPC/Invariant/DispatchArmPreservation.lean`, and
`dispatchWithCapChecked_preserves_ipcInvariantFull` /
`dispatchSyscallChecked_preserves_ipcInvariantFull` carry it over the
flow-checked tier the kernel runs (`SeLe4n/Kernel/IPC/Invariant/DispatchPayoff.lean`,
staged with the `.call` surface it composes) — each IPC arm's flow gate
discharged before its per-transition bundle, the four
live SM9 declassification/audit arms closed from their transitions' frames.
Both dispatch packs carry machine-checked inhabitation witnesses.  The
payoff holds under pre-state packs (`capabilityDispatchQuiescence`,
`syscallDispatchQuiescence`) with stated confinements — `.notificationSignal`
on the unbound-delivery path only, `.replyRecv` excluding a live donation
edge naming the woken caller, retype and suspend behind their quiescence
disciplines — so `ipcInvariantFull` across a syscall is machine-checked
*given the packs*, and the pack-hardening residue is registered as WS-DT debt
in `docs/REGISTERED_DEBT.md`.  The `.reply` arm's own confinement is
**retired** at `v0.35.195` (WS-RR RR8.16): RR4.14 held the payoff to *unfaulted*
callers because the seam is seL4's `doReplyTransfer` and the fault branch's
abandon arm needed the answered thread `passiveServerIdleAllowed` (retired at
`v0.36.136`) at the **post**-state, which the de-threading discipline forbids threading.
`endpointReplyCrossCoreDispatch_ok_target_ready` reads that off the dispatch's
own outcome, so the arm case-splits on `threadHasPendingFault` and covers both
branches — the donating one included, which
`faultReplyOnCore_preserves_ipcInvariantFull` had been excluding through a
premise the fault path itself refutes.

**Invariants** (`ipcInvariantFull` 20 conjuncts — the first 15 forming
`ipcInvariantCore` after WS-RC R4.C.7's close-out
retired the `uniqueWaiters` state-level slot; waiter uniqueness is now carried
by the intrusive notification queue's links, `notificationWaiterConsistent`):
- `donationChainAcyclic`: no circular donation chains (A→B and B→A)
- `donationOwnerValid`: donated bindings reference valid objects; the donor
  relinquished its SchedContext on donation (Finding F-3:
  `sc.boundThread = some server`, `owner.schedContextBinding = .unbound`,
  `owner.ipcState = .blockedOnReply` — the donor is recoverable through the
  reply object, not a residual `.bound` binding).  **This conjunct does not hold
  of every intermediate kernel state** (WS-RR RR3.12, v0.34.43): `endpointReply`
  wakes the answered caller `.ready` while the recorded server still holds
  `.donated _ caller`, because the server needs the donated budget *while* it
  replies and the donation is returned at the next stage (the AUD-3 ordering).
  The state between the two satisfies `donationOwnerValidExcept st caller` — the
  same predicate with the woken caller exempted from the `.blockedOnReply`
  clause, its `.unbound` clause kept, so `donationChainAcyclic` still follows —
  and `returnDonatedSchedContext` upgrades it back to the full form.  A bundle
  theorem must not assume `donationOwnerValid` of such a state: it would be
  vacuous rather than conditional.
- `passiveServerIdle` — **retired at `v0.36.136`** (WS-ZA ZA5.4 part 25).  It
  stated that an unbound thread off every run queue is ready, receiving or
  blocked on a reply, and so forbade an unbound thread blocked sending or
  calling.  seL4 has no such invariant: `schedContext_unbindTCB` unbinds a
  thread whatever it waits on and leaves its IPC alone, and the thread runs
  again only once a context is bound or donated to it.  The conjunct was also
  the bundle's one scheduler reader.  Its retirement takes with it the
  cancellation reclaim's holder abort (`abortHolderPendingIpc`, `v0.34.104`):
  the reclaim now returns the reservation and leaves the holder blocked and
  queued, as seL4 does; the final delete of a scheduling context whose holder
  is blocked sending or calling finalises it the same way; and no IPC bundle
  conjunct reads the scheduler, so every IPC-bundle proof frames scheduler
  writes for free.  Under the single `.unbound`, such a holder becomes a legacy
  time-sliced thread when its IPC later completes; the passive/legacy split
  (WS-CB CB1.11) parks it instead, under a scheduler-bundle invariant.

  **And the live `.tcbSuspend` performs that wake only since `v0.35.90`** (WS-RR
  RR8.12, second cut).  `cancelIpcBlockingOnCore` has no production caller: the
  live arm and the `suspend_thread_cross_core` seam run
  `Lifecycle.Suspend.suspendThreadOnCore`, whose G4 performs its own placement
  removal and whose G2 therefore reached for the *bare* teardown — so OD1.7's
  wake, and WS-RR RR7.22/RR8.11's replenishment migration beside it, were absent
  from the path a syscall takes, and the strand described above was reachable on
  it.  G2 now reads `cancelIpcBlockingReclaimed`, the composite's prefix, so both
  steps are on the live path and every result about the composite's teardown half
  applies to it; `suspendThreadOnCoreSchedLockSet` and `suspendThreadOnCoreWriteSet`
  each grew by the wake core they had been silent about (the holder's *placed*
  core, `holderPlaced`, since `v0.35.158`, and the step it declares for is a
  removal).

  **And the holder is *still* placed after the six pipeline stages that follow
  G2** (`suspendThreadOnCore_holder_still_placed`, WS-RR RR8.12 fourth cut,
  `v0.35.92`).  Until it, the user-visible guarantee — *a suspend does not strand
  the server its victim called* — rested on `tests/SmpCancellationSuite.lean` §3.26
  **measuring** the whole transition; the theorem is the composition of six frames:
  the chain reversion re-buckets inside the queue a thread already sits in, both
  donation arms wake and deschedule nothing, the placement removal is about the
  **victim**, the pending-state clear and the `.Inactive` write touch objects
  alone, and the scheduling point re-enqueues what it displaces.  Two of its
  ingredients are facts the pipeline had only asserted in prose.  `holder ≠ victim`
  — what licenses G4's removal to leave the holder alone — is
  `cancelAbortedHolderWake?_ne_victim`, derived from the wake's own two guards,
  which read the same TCB's `ipcState` and demand incompatible constructors of it.
  And the holder's **resolvability travels with its placement**: a scheduling point
  strands a thread whose TCB does not resolve, because `preemptCurrentOnCore`
  re-enqueues the outgoing thread only when it does, so every stage carries
  `(getTcb? holder).isSome` forward and
  `switchToThreadOnCore_preserves_threadPlacedOnSomeCore` states that side
  condition rather than hiding it.  §3.26 now exhibits the theorem's premises and
  its conclusion on a state the live operations reach.

  **And since `v0.35.158` the reclaim DESCHEDULES the holder it unbinds, so the
  payoff inverts** (the `v0.35.149` residue's reclaim half, closed).  OD1.7's
  wake rested on *an unbound thread is fully schedulable in this model*, which is
  true and is the defect: it is schedulable **at its legacy TCB band charged to no
  reservation** (`hasSufficientBudget`'s `.unbound` arm is `true`,
  `timerTickBudgetOnCore`'s refills `configDefaultTimeSlice` forever), so an
  ordinary `.tcbSuspend` of a *client* — authority over the client, none over the
  server — handed the server the CPU on nobody's budget, outside CBS admission
  entirely, and `passiveServerIdle` (retired at `v0.36.136`) could not see it
  because its antecedent was *not queued*.  Every other donation pop in the tree already took the
  MCS-passive reading (`applyReplyDonation`, `applyReplyDonationOnCore`,
  `replyRecvHolderDeschedule`; seL4-MCS's `schedContext_donate`, read at
  `13.0.0`, dequeues the previous holder), and the reclaim was the one outlier.
  The reclaim-complete teardown is now the migration followed by
  `descheduleUnboundHolder`: the trigger `cancelUnboundHolder?` reads the pop's
  two writes off the post-teardown state — the holder's binding cleared, the
  victim's installed — so it fires on a blocked holder and on a queued one alike
  (the wake's `.ready`-gated trigger was silent on exactly the queued server),
  and `holder ≠ victim` is structural (`cancelUnboundHolder?_ne_victim`: one
  thread cannot answer both conjuncts).  The step is `descheduleAtPlacement`,
  the removal every other pop performs — the identity on a holder placed nowhere,
  a scheduler-only write otherwise, so `cancelIpcBlockingOnCore_objects_eq` and
  the `CancellationNI` surface hold verbatim and the cross-core poke comes from
  the committed diff's `currentSlotChangeSgis` rule.  The holder is left
  `.ready`, `.unbound` and on no slot, with the `.ipcTimeout` frame the abort
  staged still in its register context, for its own manager to resume or to bind
  a reservation to.  The declared footprint names the holder's **placed** core
  (`cancelIpcBlockingOnCoreSchedLockSet`'s `holderPlaced`, resolved by
  `cancelUnboundHolderCore?` through the same `placedCoreOf?` the step reads;
  `…_covers_holder_deschedule` is the relation), both halves of
  `cancellation_cross_core_correct`'s locality clause exclude it, the bundle frame
  a removal owes is discharged from the abort that runs first
  (`cancelIpcBlocking_unboundHolder_binding_or_allowed`), and the
  information-flow obligation is `descheduledHolderHigh`, `abortHolderWakeHigh`'s
  successor with the same discharge.  The pipeline payoff is
  `suspendThreadOnCore_holder_unplaced`, the inverse of the theorem it retires:
  under single placement of the holder and a well-formed run queue on the
  executing core, the live suspend leaves the holder on **no** scheduler slot,
  through the same six stages — with the chain walk and the placement removal now
  preserving well-formedness (`propagatePipChainCrossCore_preserves_runQueueOnCore_wellFormed`,
  `descheduleAt_preserves_runQueueOnCore_wellFormed`) and the scheduling point
  preserving *un*placement (`switchToThreadOnCore_preserves_unplaced`), where the
  retired direction had needed resolvability carried at every stage.  §3.26
  computes the retired wake beside the live reclaim on three shapes — a blocked
  holder, a queued one and a running one — and the golden trace's `[SCO-020d]` /
  `[SCO-020e]` rows measure the first two on the harness.

  **And the single-core reference path completes the reclaim too** (WS-RR RR8.12
  fifth cut, `v0.35.93`).  `cancelIpcBlockingReclaimed` and the aborted-holder wake
  were declared in `IPC/CrossCore/Cancellation.lean`, a module that *imports*
  `Lifecycle/Suspend.lean`, so the boot-pinned `Lifecycle.Suspend.suspendThread` —
  the tree's single-core reference, with no production caller — could not reach them
  and its G2 took the bare teardown, leaving the same strand reachable there.  The
  relocation puts them beside the teardown they complete: every one reads a `TCB`, a
  run queue or a replenish queue and none reads anything cross-core, so the IPC
  cross-core layer never had a claim on them.  They keep the `SeLe4n.Kernel`
  namespace, so the move renames nothing.

  **And a whole operation's scheduler-domain footprint is one constructor** (WS-RR
  RR8.12 sixth cut, `v0.35.94`).  `(SchedLockId.object schedObjStoreLockId, .write)
  :: runSegment ++ replenishSegment` was spelled at seven definitions, four of them
  carrying a byte-identical twenty-five-line `_pairwise_le`; `schedFootprintOfCores
  (runCores replenishCores : List CoreId)`
  (`Scheduler/Operations/PerCoreChooseThread.lean`) is the shared answer, with the
  ordering, write-mode, duplicate-freedom, length bound, subset and membership
  facts proved once.  Which footprints it covers is a **criterion** — a footprint
  whose cores form a *set* — rather than a list: a footprint at a fixed single core
  of each kind stays a literal, because there is nothing to sort and nothing to
  merge.  It closes the first cut's unswept sibling:
  `cancelIpcBlockingOnCoreSchedLockSet` answered a set question with an
  `if placed = some c` deduplication branch, and with that branch gone
  `…_contains_wake_runQueue_write` (`…_contains_holder_runQueue_write` since
  `v0.35.158`, when the member became the holder's placed core) holds
  unconditionally where it used to need `placed ≠ some c`.  That the argument is a set is now a theorem
  (`Concurrency.canonicalCores_congr`, `schedFootprintOfCores_congr`,
  `canonicalCores_singleton`).  No footprint's member set moved, so the golden
  trace is byte-identical and `maxLockSetSize` is unmoved.

  **And the first three syscall arms declare a scheduler-domain footprint** (WS-RR
  RR8.12 seventh cut, `v0.35.95`).  `.notificationSignal` — through
  `notificationSignalBoundOnCore`, the transition the live dispatch routes to —
  `.notificationWait` and `.send` each get one, built as `schedFootprintOfCores` of
  the arm's own SM8.B **write set**, so the footprint and the confinement theorem
  read one core list.  Three write sets and the cross-core wake's replenish frame
  moved into production for that: they were declared in staged modules the
  production footprints cannot import.  The **empty replenish segment** each
  declares is a theorem rather than a reading of the body — a footprint that omits
  a written lock is false, and `observableSlotsConfinedToCores` constrains six
  per-core slots of which the replenish queue is not one.  `.receive` and
  `.replyRecv` stay undeclared at that cut: both donate, so their replenish cores
  come from the migration, and `.receive`'s chain leg is not pre-state computable.
  All four footprints are inert — nothing acquires them until the bracket cut.

  **And the first DONATING arm declares one** (WS-RR RR8.12 Cut 8a-ii,
  `v0.35.107`).  `schedLockSet_endpointReceiveOnCore` is the live `.receive` arm's
  footprint, and the first with a non-empty replenish segment: the object-store
  table write lock, the run-queue write lock of the one core the receive leg moves,
  and the replenish-queue write locks of the two endpoints WS-OD OD3.6's donation
  migrates between.  **Every core is derived and nothing is a parameter**: the run
  segment is the arm's SM8.B write set, as above, and the replenish segment is
  `endpointReceiveHandoffReplenishCores`, read on the **pre**-state.  That reading
  is licensed rather than assumed —
  `endpointReceiveDualWithCapsOnCore_determineTargetCore_eq_of_rendezvous` says the
  receive leg moves no thread's home core (`determineTargetCore` reads
  `cpuAffinity`, and only `.tcbSetAffinity` writes it), and
  `endpointReceiveHandoffReplenishCores_of_donating_call_rendezvous` (re-keyed at Cut
  C1, `v0.35.160`, on the donation resolver's pre-state answer) states that the
  pre-state list **equals** the pair WS-OD OD3.6's donation resolves at the
  post-receive-leg state it runs on.  So the footprint a bracket acquires before the transition and
  the migration the transition then performs cannot name different cores, which
  closes for `.receive` the footprint/transition resolution asymmetry WS-HP HP10.8
  registered for the reply arm's origin member.  On the block path the segment is
  `[]` (`…_no_replenishQueue_of_blocked`), since a receive that parks itself donates
  nothing and a footprint wider than its operation carries contention that says
  nothing about it (SM8.D's CC-5).

  **And on a plain `Send` rendezvous it is `[]` too** (PR #897 Codex review,
  `v0.35.112`).  That last sentence was written about the block path and not applied
  to its sibling: the segment keyed on `receiveRendezvousSender?` — *is there a
  queued sender at all* — while WS-OD OD3.6's donation fires only on a dequeued
  **`Call`**, so every ordinary `seL4_Send` rendezvous declared two replenish-queue
  write locks for a migration that provably does not happen.  It keys on
  `receiveRendezvousCallSender?` now, narrowed by `rendezvousSenderIsCall` — the
  **pre**-state sibling of `rendezvousDequeuedCall`, which must be spelled separately
  because a dequeued `Call` sender is `.blockedOnCall` before the leg runs and
  `.blockedOnReply` after it; asking the post-state question at the pre-state would
  answer `false` for exactly the sender that *will* donate, and a footprint that
  omits a written lock is false where one wider than its operation is merely
  expensive.  The licence is
  `endpointReceiveDualWithCapsOnCore_not_dequeuedCall_of_blockedOnSend` (the leg
  leaves the dequeued sender `.ready`, so the post-state guard is false), the payoffs
  are `applyReceiveRendezvousDonation_eq_self_of_blockedOnSend` and
  `…_no_replenishQueue_of_blockedOnSend`, and `tests/SmpIpcSuite.lean` §3.26
  measures both shapes against the retired reading.  **What remained over-declared**
  — a dequeued `Call` whose donation prerequisites fail — closed at `v0.35.160`
  (WS-RR RR8.12 Cut C1, register row 55): the segment keys on
  `receiveRendezvousDonatingSender?`, the `Call`-narrowed resolver narrowed once more
  by `callDonationSchedContext?` asked on the pre-state, and what licenses reading the
  transition's post-state resolver off the pre-state is the receive leg's binding
  frame (`endpointReceiveDualWithCapsOnCore_sameSchedContextBindings_of_rendezvous`,
  extracted from the two invariant theorems that had inlined it) composed with the
  bridge `callDonationSchedContext?_some_of_sameSchedContextBindings` — a post-state
  `some` pulls back to a pre-state `some`, which is the one direction a footprint
  needs.  Landing it moved `sameSchedContextBindings` down to
  `IPC/Operations/Endpoint.lean`, where the resolver's module can see it (the
  frames themselves were reachable from the footprint's module all along, which an
  earlier statement of this paragraph denied).  The payoffs are
  `applyReceiveRendezvousDonation_eq_self_of_no_donation`,
  `applyReceiveRendezvousHandoff_replenishQueueOnCore_of_no_donation` and
  `…_no_replenishQueue_of_no_donation`, and §3.26 measures the third shape — a
  `Call` to an active server — against the `Call`-keyed retired reading.  The
  declaration is true in both directions by
  theorem:
  `schedLockSet_endpointReceiveOnCore_covers_donation` covers the donation's own
  footprint member for member — at the donation's own resolver on its own state,
  since Cut C1 — hence the SM5.H migration's two slots, while
  `endpointReceiveDualOnCore_replenishQueueOnCore_of_rendezvous` and its WithCaps
  sibling say the receive **leg** writes no replenish queue on a rendezvous —
  and, since `v0.35.161`, `…_of_blocked` says a block writes exactly what the
  migrated pre-receive return writes, the whole-leg frame that claimed *none on
  either path* having been true only because the transition omitted the write
  (register row 57).  The arm's PIP chain walk stays
  declared *dynamically* through `pipChainSchedFootprint` and the
  `pipChainStart_endpointReceive` obligation, since a walked chain is unbounded and
  no static footprint can enumerate it.  `maxLockSetSize` is unmoved, a
  `SchedLockSet` carrying no cardinality bound.

  **And the OBJECT-domain members follow the same guard** (WS-RR RR8.16,
  `v0.35.189`; register row 56).  Cut C1 narrowed the *replenish* segment and
  registered that the two object-domain members had its gaps one lock domain over:
  `endpointCallDonatedSc?` read the caller's own effective context with no test
  that a receiver was waiting or that it was passive, and
  `receiveRendezvousDonatedSc?` read the queued sender's through it — so a plain
  `Send`, and a `Call` to a receiver that already holds a reservation, each
  declared a SchedContext **write** lock and a donation-old-head reply lock for a
  migration that provably does not happen.  Both are now the *other* party
  resolved and the transition's own guard asked of the pair:
  `endpointCallDonatedSc? st endpointId caller` is
  `(endpointCallReceiver? st endpointId).bind fun receiver =>
  callDonationSchedContext? st caller receiver`, and
  `receiveRendezvousDonatedSc? st endpointObjId receiver` is
  `(receiveRendezvousCallSender? st endpointObjId).bind fun sender =>
  callDonationSchedContext? st sender receiver`.

  The soundness half — *the transition migrates ⟹ the footprint declares*, which
  is **post `some` ⟹ pre `some`**, the footprint resolving on the state the
  bracket acquires at and the donation branching at the state its leg leaves — is
  `endpointCallDonatedSc?_some_of_post` and
  `receiveRendezvousDonatedSc?_some_of_post`, each through Cut C1's backward
  binding frame over the arm's own leg, with
  `endpointCallWithCapsOnCore_sameSchedContextBindings` the sending side's new
  whole-leg frame.  The two lock domains are then shown to ask **one** question:
  `receiveRendezvousDonatedSc?_isSome_iff_donatingSender` says the object member
  and the scheduler segment declare on exactly the same rendezvous, since both
  compose `receiveRendezvousCallSender?` with `callDonationSchedContext?` at the
  same two threads — a shared *spelling* is not that fact.  The `.call` arm has no
  such equality by design, its scheduler segment resolving at the WithCaps
  post-state and its object member on the pre-state, which is what the
  `_some_of_post` licence is for.  Landing it moved `callDonationSchedContext?` and
  its four lemmas down to `IPC/Operations/Endpoint.lean` — measured on the import
  closure, `IPC/CrossCore/EndpointCall.lean` and `IPC/Operations/Donation.lean`
  are *incomparable* and both reach it — and three binding frames out of the
  **staged** `EndpointCallInvariant.lean` into production, since the footprint and
  the licence are production and could not read a frame declared there.
  `tests/SmpIpcSuite.lean` §3.36 measures five shapes against both retired
  readings; `maxLockSetSize` is unmoved, both reachable `.replyRecv` bounds are
  unchanged (a narrowing can only lower a bound) and the golden trace is
  byte-identical.

  **And the `.replyRecv` arm declares one, by re-running its own spine** (WS-RR
  RR8.12 Cut C2, `v0.35.162`).  `schedLockSet_endpointReplyRecvOnCore` is
  `schedFootprintOfCores` of `endpointReplyRecvWriteSet` — the arm's SM8.B write set,
  which `endpointReplyRecvOnCore_confinedToCores` is stated at — and of
  `replyRecvHandoffReplenishCores`, the cores its **three** SchedContext hand-offs
  migrate between: the pop between the legs, the receive leg's block-path return
  (`v0.35.161`) and the re-donation on a dequeued `Call`.  Each is read **at the
  state it runs on, through its own arm selector** — the pop's `returned?`, the
  block path's `receivePreReturn?`, the re-donation's `callDonationSchedContext?`
  at the post-deschedule state — because the pop rewrites the receiver's binding
  between the legs, so `.receive`'s pre-state form would read a proxy for the guard
  the transition consults two legs later; the footprint's resolution and the
  transition's are one computation, and WS-HP HP10.8's registered asymmetry has no
  instance here.  The block-path pair is one definition for both receiving arms
  (`receivePreReturnReplenishCores`, with `…_eq_migration` its shared licence).
  Coverage is by theorem at the cores each migration actually resolves
  (`schedLockSet_endpointReplyRecvOnCore_covers_pop`, `…_covers_preReturnMigration`,
  `…_covers_postReceiveDonation`), and the empty segment is exact in both
  directions (`…_no_replenishQueue_of_no_donation`,
  `endpointReplyRecvOnCore_replenishQueueOnCore_of_no_donation`, over the reply leg's new
  frame `endpointReplyOnCore_replenishQueueOnCore`), now under the premise that
  the post-receive donation declines.  Since `v0.37.11` a `.replyRecv` whose pop
  returned nothing donates a dequeued `Call` caller's context exactly as `.receive`
  and seL4-MCS's `receiveIPC` → `reply_push (canDonate)` do
  (`replyRecvPostReceiveDonation`'s `none` arm runs `applyRendezvousCallDonation`
  then the priority walk), and `replyRecvPostReceiveReplenishCores`'s `none` arm
  declares that donation's pair; `tests/SmpIpcSuite.lean` §3.29 (b) measures the
  two receiving arms agreeing and the passive server bound to the caller's context
  after the `.replyRecv`, and the in-place form is
  `replyRecvOnCore_callTake_delivered`.  `maxLockSetSize` is unmoved.

  **And the `.call` and `.reply` arms declare theirs, over write sets that now live
  in production** (WS-RR RR8.12 Cut C3a, `v0.35.163`).
  `schedLockSet_endpointCallOnCore` is `schedFootprintOfCores` of
  `endpointCallDispatchWriteSet` — the arm's SM8.B write set — and of
  `endpointCallDispatchReplenishCores`, the donation's pair read the way the
  dispatch reads it: the guard `callDonationSchedContext?` at the WithCaps
  post-state, the two homes off the pre-state.  `schedLockSet_endpointReplyOnCore`
  is the same over `endpointReplyDispatchWriteSet` and
  `endpointReplyDispatchReplenishCores`, the return's pair read at the reply leg's
  post-state through the frame trigger the pop reads; and because the arm the API
  runs is `replyTransferOnCore` (seL4's `doReplyTransfer` branch),
  `schedLockSet_replyTransferOnCore` sits over the dispatch's footprint at the
  message each branch hands it and adds, on an abandon, the faulted thread's own
  home core — the member a dispatch-level footprint would miss.  The pop's pair has
  one owner (`replyDonationReturnReplenishCores`, read by `.reply` and `.replyRecv`
  alike; `replyRecvPopReplenishCores` is retired).  Coverage is by theorem at the
  cores each migration actually resolves (`…_covers_donation` and
  `…_covers_parametric` for the RR2.4 shape on the call side; `…_covers_migration`,
  `…_covers_deschedule` and `…_covers_donation` on the reply side;
  `…_covers_dispatch_of_no_fault`, `…_covers_dispatch_of_fault` and
  `…_contains_abandon_runQueue_write` on the arm), and the empty segments are exact
  in both directions over four new frames, among them the walk's
  `propagatePipChainCrossCore_replenishQueueOnCore`, which needs no object-store
  hypothesis.  The chain walks are in the run segments — each write set re-runs
  the spine to the state its walk starts from and appends `pipChainWriteSet`
  there, for `.call`, `.reply` and `.replyRecv` alike — with the
  `pipChainStart_*` obligations adding the object domain's per-member TCB lock.
  The RR2.10 parametric `.reply` footprint's executing-core member is an
  over-declaration on a false justification (the reversion re-buckets each member
  on its *home* core), which the derived form drops.  Five write sets and one
  frame moved from the staged non-interference module to production, each leaving
  a tombstone.  `tests/SmpIpcSuite.lean` §3.30 and `tests/FaultHandlingSuite.lean`
  §7c are the witnesses.  `maxLockSetSize` is unmoved.

  **And the destroy path ends a thread's reservation the way the suspend's G3
  does** (`v0.35.164`, register row 62).  `lifecyclePreRetypeCleanup`'s TCB arm
  runs `cancelDonationArmOnCore` (`Lifecycle/Operations/Cleanup.lean`), the
  suspend pipeline's three-way binding match named — `.unbound` the identity,
  `.bound` the in-place unbind with the replenish purge on the thread's home
  core (seL4's `finaliseCap` → `unbindFromSc`), `.donated` the return and the
  replenishment migration to the owner's home — where it used to run the bare
  `cleanupDonatedSchedContext` and, for a `.bound` thread, an index-only removal
  that left the SchedContext bound to a destroyed thread with its replenishment
  stranded on that thread's home core.  The two per-core arms moved beside the
  cleanup so the destroy path can reach them, `cancelDonationOnCore` is defined
  through the arm, the suspend's G3 is pinned to it by `rfl`,
  `retypeTargetDetached` gained `tcbNotBound`, and the arm carries the affinity
  theorem neither caller had
  (`cancelDonationArmOnCore_preserves_replenishQueueAffinityConsistent_smp`).
  `tests/SmpIpcSuite.lean` §3.31 is the witness.  *Since `v0.37.36`
  (WS-SX SX8):* the `.donated` arm no longer returns the context; it is the
  `.bound` arm run on the owner-cleared view of the holder, as seL4-MCS's
  `schedContext_unbindTCB` leaves the context unheld at the head of its
  stack, so the destroy never refuses (`cancelDonationArmOnCore_ok`);
  `cleanupDonatedSchedContext` and `cancelDonationOnCore` are deleted.

  **And the SchedContext-target arm releases the binding the context holds**
  (`v0.35.165`, register row 63's arm half).  That arm refused a context heading a
  reply stack and nothing else, so a context **bound** to a thread passed and the
  retype left the thread `.bound scId` naming a destroyed object, its
  `scThreadIndex` entry in place and its replenish entries queued under an id the
  slot's next occupant inherits.  `releaseSchedContextBinding` is seL4's
  `schedContext_unbindAllTCBs` per core — the binding cleared, the replenishments
  purged on the bound thread's home core (every core when the TCB is already gone,
  for the unbind's own reason), the index entry removed — composed from
  `schedContextUnbind`'s own primitives and leaving the SchedContext record alone,
  since the retype replaces it.  Its affinity theorem is unconditional because the
  release only ever *removes* entries and frames both readings the invariant makes.
  `tests/SmpIpcSuite.lean` §3.32 is the witness.

  **And the cleanup itself has its reservation theorem** (`v0.35.166`, register
  row 63's layering half).  The blocker was that a reservation theorem about
  `lifecyclePreRetypeCleanup` was *unstateable*: the `.tcb` arm's reference sweep
  runs two whole-store folds whose `getSchedContext?` and `cpuAffinity` frames were
  `private` in `IPC/Invariant/CancellationBundle.lean`, downstream of both the
  cleanup and the retype wrapper.  Each frame now sits beside the fact its proof
  rests on — the two generic accessor bridges in `Model/State.lean`, the splice's
  in `CleanupPreservation.lean`, each sweep's in its own `Cancellation*Shape.lean`
  — and `Lifecycle/Invariant/RetypeReservation.lean` (library root) proves
  `cleanupTcbReferences_preserves_replenishQueueAffinityConsistent_smp` and
  `lifecyclePreRetypeCleanup_preserves_replenishQueueAffinityConsistent_smp` over
  all six object kinds, with **no** detachment pack, so it covers exactly the
  states on which the runtime arms do the work.

  **And Z4-O crosses that cleanup too, with the SchedContext arm refuted rather
  than proved** (`v0.35.183`, register row 63's remaining half).  What the row then
  carried was an effort fact — no `preserves_schedContextBindingConsistent` theorem
  existed anywhere in the tree — and it is built: `schedContextBindingConsistent`
  reads exactly two projections, so `schedContextBindingConsistent_transfer` beside
  the predicate carries it whole given both frames, `spliceOutMidQueueNode`'s field
  frame has one owner over an arbitrary projection with the affinity and binding
  readings its instances, and eight preservation theorems run from
  `returnDonatedSchedContext` — the pop, which moves one whole reciprocal pair — up
  to `lifecyclePreRetypeCleanup_preserves_schedContextBindingConsistent`.  The
  `.schedContext` arm is excluded by `hNotSc` and **refuted**
  (`releaseSchedContextBinding_refutes_schedContextBindingConsistent`): the arm
  deliberately leaves the destroyed context's `boundThread` naming the thread it
  has just unbound, for the retype's own `storeObject` at that key to replace, so
  Z4-O's backward clause is false on the arm's post-state and repaired one step
  later — and `retypeTargetDetached`'s `notSc` makes the hypothesis free at the live
  call site.  What register row 63 still carries is the retype *composite*'s two
  theorems, and the model-level hole measuring their hypotheses found: neither
  `KernelObject.wellFormed` nor `retypeReplacementFresh` constrained a replacement
  SchedContext's `boundThread`, so the admissible replacement space contained a
  context claiming a thread that does not name it back — the class SM6.D closed for
  `Reply` one field over.

  **And that hole is closed** (`v0.35.184`).  `KernelObject.wellFormed`'s
  `.schedContext` arm is `sc.boundThread = none`, and since both retype wrappers
  answer `.illegalState` and commit nothing when `wellFormed` fails, the clause *is*
  the refusal — no call site changed.  It costs the tree nothing: nothing depended
  on the arm being `True`, and the live dispatch's builder `objectOfKernelType`
  installs `SchedContext.empty`, whose `boundThread` is at its `none` default.  That
  is what makes it structural enforcement rather than a convention — it holds of
  every future replacement builder rather than of the one that exists.
  `tests/SmpIpcSuite.lean` §3.34 is the witness, with the retired guard spelled in
  the suite alone: it stores the claiming replacement and Z4-O is **falsified**,
  against a control on the pristine replacement where it holds.

  **And the composite is stated, so register row 63 closes** (`v0.35.185`;
  the in-place retype composite it names is retired at `v0.36.125`, and the
  cleanup's own preservation theorems in `Lifecycle/Invariant/CleanupReservation.lean`
  carry the facts to the finalising delete).  The
  crossing goes through one intermediate — `schedContextBindingRetypeReady`, Z4-O
  with the retype's target carved out of **both the subject and the object** of
  both clauses — and it has to be an intermediate rather than Z4-O itself, because
  the `.schedContext` arm refutes Z4-O on its own post-state by design.  All four
  carve-outs earn their place at the store and neither pair follows from the
  other: the forward clause rules out a thread still bound to the *destroyed
  context*, the backward clause a surviving context still naming the *destroyed
  thread*, and dropping either makes
  `storeObject_establishes_schedContextBindingConsistent` false rather than
  unprovable.  The **same** predicate carries
  `storeObject_preserves_replenishQueueAffinityConsistent_smp`, which is the
  measurement that it is the destroy path's own fact rather than one proof's
  scaffolding: the backward carve-out is exactly what keeps the store from moving
  a replenish entry's home core, the replacement TCB's `cpuAffinity` being its
  own.  Both theorems are stated of the **program the live arm runs** —
  `lifecycleRetypeDirectWithCleanupShootdownPerCoreIcache`, the composite under
  the ASID shootdown rounds, the initiator's per-core TLB drain and the
  instruction-cache broadcast — lifted by one shared frame, since a theorem stated
  one wrapper down is a claim about a program no syscall reaches.  Two hypotheses
  remain and both are free at the live call site: `hNotSc`, from
  `retypeTargetDetached`'s `notSc`, and `hIdentity` — a TCB is stored under its
  own thread id — which holds of every reachable state by four measurements and
  is stated by no invariant, so the model-level gap behind it carried a register
  row of its own — and **the improvement was taken** (`v0.35.187`, below) rather
  than the claim weakened.

  **And a retyped object carries the slot's identity** (`v0.35.187`).  A TCB, a
  SchedContext and a Reply each carry their own id in a field while the object
  store is keyed by `ObjId`, so the two can disagree;
  `PlatformConfig.wellFormed`'s `embeddedIdentitiesMatchSlots` has refused that
  at **boot** since PR #889 review round 8, and **nothing refused it at the
  runtime** while `objectOfKernelType` — the one builder the live retype
  installs through — stamped the reserved *sentinel* into all three, so a
  successful retype broke at the runtime exactly the agreement the boot
  enforces.  `KernelObject.embeddedIdentityMatches` is the question (no
  wildcard: a kernel object that starts carrying its own id must be classified),
  `KernelObject.withIdentity` the answer a caller can give (the identity field
  and nothing else, so the payoff pack and the `wellFormed` clauses are
  untouched), and both retype wrappers read **one** named predicate,
  `retypeReplacementAdmissible`, rather than a second guard beside the first.
  `embeddedIdentitiesMatchSlots_iff` says the boot's check and the runtime's
  guard are the same question, by theorem rather than by a shared spelling.
  What is **not** closed is `hIdentity`, which is about the object being
  *destroyed*: retiring it needs the store-level invariant *every stored
  object's embedded id is its key*, which the boot, the idle enqueue and now the
  retype all establish and which no transition falsifies, proved inductively —
  registered rather than implied.

  **And the three TCB-control arms declare theirs**
  (WS-RR RR8.12 Cut C3b-i, `v0.35.167`).  `schedLockSet_resumeThreadOnCore`,
  `schedLockSet_priorityControlOnCore` and
  `schedLockSet_setThreadCpuAffinityOnCore` sat in
  `SeLe4n/Kernel/SyscallSchedFootprint.lean` until WS-LS LS2.5 (`v0.36.69`), a
  fact about the import graph rather than a convention abandoned: the lock
  identifier and the constructor `schedFootprintOfCores` were declared in
  `Scheduler/Operations/PerCoreChooseThread.lean`, above the lifecycle,
  priority, affinity, SchedContext and retype transition modules, so none of
  them could build a scheduler footprint.  LS1.2 moved the identifier
  (`LockKey`, `Concurrency/Locks/LockKey.lean`) and LS2.5 the constructor
  (`Scheduler/SchedFootprint.lean`) below every transition module, and each
  footprint now sits beside its transition: `Lifecycle/ResumeFootprint.lean`,
  `SchedContext/PriorityControlFootprint.lean`,
  `Scheduler/Operations/AffinityFootprint.lean`,
  `SchedContext/SchedContextFootprint.lean`,
  `Lifecycle/Operations/RetypeFootprint.lean` and
  `IPC/CrossCore/SuspendFootprint.lean`; `SyscallSchedFootprint.lean` keeps the
  per-syscall resolver and the ABI entry's declarations.  Each is
  `schedFootprintOfCores` of the arm's own SM8.B write set (Cut 7's rule), which
  is what moved `resumeThreadOnCoreWriteSet`, `priorityControlWriteSet` and
  `setThreadCpuAffinityWriteSet` out of the staged non-interference module; the
  priority pair shares one footprint because SM8.B gives the two arms one write
  set.  The affinity arm's replenish segment follows the thread's **binding** —
  both cores on a reservation, none on the `.unbound` path — and every empty
  segment is a theorem
  (`resumeThreadOnCore_replenishQueueOnCore`,
  `setPriorityOnCore_replenishQueueOnCore`,
  `setMCPriorityOnCore_replenishQueueOnCore`,
  `setThreadCpuAffinityWithMigration_replenishQueueOnCore_of_no_context`) against
  the declaration's own half, so each narrowing is exact in both directions.
  Coverage against the transition is its own statement
  (`schedLockSet_setThreadCpuAffinityOnCore_covers_migration`): the transition
  resolves its destination at the post-affinity-write state and the footprint
  from the argument, one value only through
  `setThreadCpuAffinity_determineTargetCore_eq`.
  Stating `schedLockSet_setThreadCpuAffinityOnCore_covers_parametric` is what
  found the SM5.H.4 parametric family still in the staged `PerCoreCbs.lean`
  twenty lines below the tombstone WS-RR RR2.4 left when it relocated
  `migrateSchedContextReplenishmentLockSet` out of that same file for that same
  reason; `setThreadCpuAffinityWithMigrationLockSet` and
  `migrateRunQueueOnAffinityChangeLockSet` are production now, and four frames
  moved beside the definitions they frame.  `tests/SmpCbsSuite.lean` §4.5 is the
  decisive witness — one state, a thread on a reservation and a thread on none,
  the same migration, opposite segments, with the parametric footprint computed
  beside the resolved one so the assertions discriminate — and
  `tests/SuspendResumeSuite.lean` SR-035 and
  `tests/PriorityManagementSuite.lean` PM-FP-01 drive the other two arms.
  `maxLockSetSize` is unmoved.

  **And the three SchedContext arms declare theirs** (WS-RR RR8.12 Cut C3b-ii,
  `v0.35.168`).  `schedLockSet_schedContextConfigureOnCore`,
  `schedLockSet_schedContextBindOnCore` and
  `schedLockSet_schedContextUnbindOnCore` sit in the same module for the same
  reason, each `schedFootprintOfCores` of its arm's own SM8.B write set — four
  more moved out of the staged non-interference module — and of a replenish
  segment read from the arm's own purge.  Three things the cut decided.  The
  configure's segment keys on the **SchedContext resolving** rather than on its
  being bound, because an unbound SC has no home, the purge falls back to the boot
  core, and a stale entry from an earlier binding is what it drops; when the SC is
  bound the purge and the re-bucket land on one core, so a single lock covers an
  operation with two scheduling effects.  The unbind's segment is the first in
  this family that is **every** core: its sweep arm, reached when the bound TCB is
  already gone from the store, runs `purgeReplenishmentFromAllCores` because there
  is no `cpuAffinity` left to read, and both arms are decided on the pre-state, so
  the declaration is exact rather than conservative — a footprint naming only the
  home core would be *false* there.  And the bind declares no replenish lock at
  all.  Every narrowing has its theorem in both directions
  (`schedContextBind_replenishQueueOnCore`,
  `schedContextConfigure_replenishQueueOnCore_ne`,
  `schedContextUnbind_replenishQueueOnCore_ne_of_tcb` and its per-core lift),
  except the sweep arm, which needs none and can have none.  (WS-ZA ZA6.3,
  `v0.36.166`, retired the sweep arm: a context sits on at most one core's
  release queue and its own link names that core, so every purge removes it
  there and every segment above is the purge's own resolver,
  `purgeReplenishCores`.)

  Declaring them found a duplicate:
  `SchedContextOps.schedContextBoundThread?`'s docstring has said since SM8.B
  that it is *"single-sourced here in production because two consumers need it
  and a second copy would drift"*, and the staged non-interference module carried
  `schedContextSubject?`, clause for clause the same function, which the write
  set that docstring names read instead.  The copy is deleted and refused
  tree-wide.  `tests/SmpCbsSuite.lean` §4.6 is the witness, computing the retired
  home-only reading beside the live segment on the sweep fixture.
  `maxLockSetSize` is unmoved.

  **And the destroy path declares its own** (WS-RR RR8.12 Cut C3b-iii,
  `v0.35.169`; the `.lifecycleRetype` arm and its footprint are retired at
  `v0.36.125`, and the cleanup's replenish-core resolvers remain in
  `Lifecycle/Operations/CleanupFootprint.lean` for the finalising delete).  `schedLockSet_lifecycleRetypeOnCore` is the live
  `.lifecycleRetype` arm's footprint, and declaring it is what made visible that
  SM8.B's `lifecycleRetypeWriteSet` is a **run-queue** write set:
  `observableSlotsConfinedToCores` covers six per-core slots and the replenish
  queue is not one of them, so that set says nothing about the two reservation
  steps `v0.35.164` and `v0.35.165` put on the destroy path, and a footprint built
  from it alone would be false of the operation.  The replenish segment is keyed
  on the object kind — a `.tcb` target's is the donation arm's cores (nothing for
  `.unbound`, the thread's home for `.bound`, the return's two migration endpoints
  for `.donated`), a `.schedContext` target's is the release's (the bound thread's
  home, or **every** core where that thread is already gone from the store), and
  every other kind's is empty, with the declaration's own half stated so a kind
  that acquires a scheduling effect has to move a definition rather than a proof.
  Both resolvers read the pre-state, which is a fact rather than a convenience:
  for a SchedContext target every earlier step of the cleanup is the identity, and
  for a TCB target the donation arm is the first step.  Exactness is composed over
  all six kinds (`lifecyclePreRetypeCleanup_replenishQueueOnCore_ne`, over two
  step frames and two arm frames), `tests/SmpIpcSuite.lean` §3.33 is the witness —
  computing the run-only reading beside the live footprint on both target shapes —
  and `maxLockSetSize` is unmoved.

  **And the last arm declares its own — and the two parametric footprints it
  replaces were false** (WS-RR RR8.12 Cut C3b-iv, `v0.35.170`).
  `schedLockSet_suspendThreadOnCore` is the sixteenth and last of the arms Cut 7's
  sequence enumerated, so every arm it identified as writing a scheduler slot now
  has a footprint resolved from the state rather than handed to it; which of the
  remaining nineteen write one is the next cut's question.  Declaring it found that
  **neither** parametric footprint over the suspend's G2 named the replenish queues
  that step writes.  Since WS-RR RR8.11 (`v0.35.86`) the teardown is
  `cancelIpcBlockingMigrated`, and since RR8.12's second cut (`v0.35.90`) the live
  pipeline runs it: it moves the reclaimed reservation from the **holder's** home
  core to the home the context is bound to at the torn state, writing both.
  `cancelIpcBlockingOnCoreSchedLockSet`'s replenish segment was `[]` and
  `suspendThreadOnCoreSchedLockSet`'s was G3's migration read off the *victim's*
  binding, so neither endpoint was named — RR8.12's second cut widened the *run*
  segment by the holder's placed core and did not ask the same question of the
  replenish segment.  Latent rather than live (the syscall seam does not yet
  bracket the scheduler domain), so it is a verification defect of RR8.11's and
  OD3.9's own posture: everything stated over those footprints was silent about
  the two queues rather than conservative.  Both are fixed, each taking a
  `reclaimReplenish : List CoreId` whose resolver
  (`cancelIpcBlockingReplenishCores`) lives beside `cancelIpcBlockingMigrated`,
  because both footprints must name it and neither can see the resolved-footprint
  module.  Neither half of the arm's own replenish segment is pre-state
  computable — G3's resolver is read at the post-revert state, the reclaim having
  rebound the victim (WS-OD OD5.3) — so the segment re-runs the spine as
  `endpointReplyRecvWriteSet` does.  Exactness is over the whole arm
  (`suspendThreadOnCore_replenishQueueOnCore_ne`, seven stages, two of which move
  a reservation), the donation-arm frame gained one owner at an explicit purge
  core (`donationArmAt_replenishQueueOnCore_ne`, of which the destroy path's is
  now an instance), coverage against the parametric form is stated over the
  run-queue half alone, `tests/SmpCancellationSuite.lean` §3.27 is the witness —
  computing both retired readings beside the live ones, with core 3 as the control
  — and `maxLockSetSize` is unmoved.

  **And the sixteen declared arms have one resolver** (WS-RR RR8.12 Cut C4,
  `v0.35.171`).  `schedLockSetForSyscall` is the scheduler domain's
  `lockSetForSyscall`: a `match` over `SyscallId` dispatching to the arm's own
  resolved footprint, `declaredSchedFootprintSyscall` as the inventory of which
  arms declare, and `schedLockSetForSyscall_undeclared_none` over that inventory
  — the load-bearing direction, since a caller reading `some S` treats `S` as the
  complete set of cores the transition writes.  The other drift direction is
  closed by the per-arm `_isSome_iff` family.  `SyscallLockOperands` gains the
  scheduler domain's five fields rather than acquiring a record of its own,
  because the two domains ask different questions of one syscall's operands; the
  affinity operand is doubly optional, the inner `Option` being the unpin request.
  `.notificationSignal` routes to the bound arm's footprint and `.reply` to the
  arm's rather than the dispatch's, both pinned as relations with the wrong
  resolver refused.  `tests/SmpCbsSuite.lean` §4.7 is the witness; nothing
  consumes the resolver until the bracket cut.

  **And the ABI seam resolves one decode for both domains** (WS-RR RR8.12 Cut
  C4b, `v0.35.172`).  `declaredSchedLockSetForAbiEntry` is
  `declaredLockSetForAbiEntry`'s twin — `abiEntryPlan`, then
  `abiEntryLockOperands` on that plan's answer, then the domain's own resolver —
  and Cut C4 could not have it, because that builder supplied none of the five
  scheduler operands, so `.call`, `.reply`, `.replyRecv` and `.tcbSetAffinity`
  would each have answered `none`: sound, an undeclared arm establishing no
  exclusion, and four arms silently outside the coverage this workstream is
  building.  C4b extends **that** builder rather than adding a second, because a
  second is what lets one domain's footprint be acquired around the other
  domain's transition; `declaredSchedLockSetForAbiEntry_shares_decode` states
  that both footprints are functions of one `(tid, decoded, stFilled)` and one
  operand record, and a negative refuses the resolver re-deriving the gate or the
  capability lookup.  What one record costs is a congruence the object domain
  must satisfy, and `lockSetForSyscall_ignores_sched_operands` is it — stated
  over all five fields at once, so a sixth added without extending it is a field
  nothing has checked.  Four arms grew the operands their scheduler footprint
  refuses without, each naming what its own live dispatch arm names (the
  `.replyRecv` payload is MR0-stripped and badged with the **reply** capability's
  badge, SM6.D's own distinction, refused in the wrong spelling by a negative);
  eight more are there because the scheduler domain declares for them, with
  `.schedContextBind` naming the thread its TCB-capability operand resolves to
  (`resolveSchedContextBindThread`, `v0.35.204`; the decoded raw `threadId`
  argument until then) rather than the capability's object.  `abiEntryGate_cspaceRoot` and
  `abiEntrySchedReceiverCspaceRoot` make the `.replyRecv` footprint's CSpace root
  and the gate's one lookup.  `tests/SmpCrossCoreCallSuite.lean` is the witness,
  state-dependent by construction: an `.Inactive` victim declares the
  object-store lock alone and an active one, one field apart, additionally
  declares the executing core's run queue.

  **And the family that resolver dispatches to is derived and reconciled** (WS-RR
  RR8.12 Cut C5, `v0.35.173`).  `SeLe4n/Testing/SchedFootprintCensus.lean` (Tier
  1) is `LockFootprintBoundCensus`'s counterpart for the scheduler domain, and it
  exists for the measurement Cut 8a-ii recorded: thirty-three of the family's
  forty-seven theorems had neither a consumer nor an anchor, every one silently
  deletable.  It asks two questions and reports seventeen footprints, all
  canonical, fifteen consumed and two registered as superseded.  **Every
  footprint is `schedFootprintOfCores` applied to two core lists at its full
  arity** — the premise every generic lemma is consumed under, since
  `_write_only`, `_pairwise_le`, `_keys_nodup`, `_subset` and `mem_…_iff` are
  stated once of that function and inherited by shape, so a footprint written any
  other way loses all five silently and `SchedLockSet.ofList?` may then refuse it
  and leave the arm undeclared.  The question goes to the elaborator, reducing
  *towards* the constant (`Meta.whnfUntil`) rather than to weak head normal form,
  which would run past it into the `List.cons` the body builds.  **And every
  footprint is NAMED by `schedLockSetForSyscall` or registered with a reason** —
  named rather than reached, since a transitive closure would count a footprint
  as consumed because a reachable helper mentions it; the register holds the bare
  notification signal and the dispatch-level reply footprint, both superseded by
  the arm the live dispatch takes, reconciled in both directions.  Neither
  failing branch can fire on the live tree, so the module carries plants on the
  far side of each decision plus a wiring case drawn from the tree itself — a
  write-set helper named by a footprint and by no arm.

  **And the first eight arms' footprints are proved not to be false** (WS-RR
  RR8.12 Cut C6a, `v0.35.174`).  A footprint that omits a slot the transition
  writes is false, and the 2PL serialisation results, `boundedWait_under_2pl` and
  the CC-5 bound are then *silent* about that slot rather than conservative;
  `UncoveredLockDomain.syscallSeamSchedulerDomain` was the register entry saying
  the scheduler domain had not met that standard at the syscall seam (retired at
  Cut C6h, `v0.35.181`, once it had), and the
  coverage lands **before** the bracket because a bracket acquiring a footprint
  nobody proved covers the writes hands out exclusion the runtime never
  established.  `SeLe4n/Kernel/SyscallSchedContainment.lean` (production since
  WS-LS LS2.3, when the SM8.B confinement predicate and theorems it consumes
  moved into `SeLe4n/Kernel/SlotConfinement/`; the timer tick's chain since
  LS2.2) holds one bridge and one
  application per arm: the **object** clause is
  structural, a canonical footprint always naming the object-store table write
  lock; the **run-queue** clause is the arm's own `observableSlotsConfinedToCores`
  result; and the **replenish** clause is the arm's own frame, which confinement
  cannot supply because the replenish queue is not one of its six per-core slots.
  The split from Cut C6b is semantic — an empty replenish segment makes the clause
  a whole-state frame and a core-naming one makes it an exactness claim, two
  different propositions with two different frames — so the seven empty-segment
  arms are here plus `.tcbSuspend`, whose `_ne` frame RR8.12's fourth cut already
  built.  Eight proved theorems cannot be wrong and could be vacuous, so the
  module carries a refutation per clause, and a Tier 3 negative refuses
  `footprintCoversWrites_refl` inside it: discharging an arm with the no-op
  lemma is the token-preserving weakening this family admits.

  **And the first three core-naming segments are covered** (WS-RR RR8.12 Cut C6b,
  `v0.35.175`).  `.schedContextConfigure`, `.schedContextUnbind` and
  `.tcbSetAffinity` are the first arms whose replenish segment names cores, so
  their clause is an exactness claim; each coverage proof is one application of
  the bridge because each arm's `_ne` frame is keyed on the **footprint's own**
  segment rather than on a resolution — a resolution-keyed frame answers a
  different question that every consumer would then case-split to reach, so the
  footprint-keyed form carries the plain `_ne` name, the resolution-keyed one is
  `_ne_of_sc` / `_ne_of_tcb`, and a Tier 3 negative refuses the plain name
  re-acquiring the narrower hypothesis.  Two readings the proofs make explicit: an
  unresolved segment is a **refusal** rather than a gap, since both SchedContext
  arms' transitions fail there; and `allCores` is a legitimate segment, on which
  the clause is vacuous because there is no core outside it.

  **And the two IPC spines get their exactness frames, with `.call` covered**
  (WS-RR RR8.12 Cut C6c, `v0.35.176`).  The IPC arms' replenish segments are
  computed by running the transition, so their frames are the one place a
  footprint and its operation could describe different migrations; each is one
  case split because the segment's branch structure and the transition's are the
  same structure by construction (Cut C3a).  Each donation step gained an `_ne`
  beside its `_of_no_donation` — the existing frames say the hand-off moves
  nothing when the resolver declines, the new ones say where it moves when it
  answers — and the `.reply` arm's frame is stated per branch rather than through
  the hypothesis-parameterised form, because the segment is message-dependent (the
  fault branch composes the dispatch at `IpcMessage.empty`, the ordinary branch at
  `msg`).  `.call`'s coverage is stated of the unchecked dispatch, which is what
  its write set and confinement result are stated at and what the checked arm
  equals wherever its flow gate admits; `.reply`'s waits on a confinement theorem
  at `replyTransferWriteSet` that does not exist yet.

  **And a coverage claim names the ARM, not the dispatch beneath it** (WS-RR
  RR8.12 Cut C6d, `v0.35.177`).  `replyTransferOnCore` — seL4's `doReplyTransfer`
  branch, and what `API.dispatchWithCapChecked`'s `.reply` arm actually runs — has a
  post-state the dispatch does not: the delivered-message staging on an unfaulted
  caller, the decoded outcome on a faulted one, the latter either installing a
  restart frame or *descheduling* the faulted thread.  Five confinement theorems
  (`applyFaultRestart_confinedToCores` at `[]`,
  `faultAbandonOnCore_confinedToCores` at `[cc]`,
  `faultReplyApplyOnCore_confinedToCores`, `faultReplyOnCore_confinedToCores`,
  `replyTransferOnCore_confinedToCores`), each at the write set its own definition
  derives, plus two machine frames the `regs` conjunct needs
  (`applyFaultRestart_machine_eq`, `faultAbandonOnCore_machine_eq`), make
  `schedLockSet_replyTransferOnCore_coversWrites` one application of
  `footprintCoversWrites_of_confined`.  The abandon's appended core is a
  *duplicate* of one the dispatch already names — measured in
  `tests/FaultHandlingSuite.lean` §7c since Cut C3a, and asserted since this cut —
  so the arm's declaration is derived from the arm rather than tightened to that
  coincidence.

  **And the live `.replyRecv` arm is covered whole** (WS-RR RR8.12 Cut C6e,
  `v0.35.178`).  It is the one declared arm whose footprint bounds its **entire**
  body: `endpointReplyRecvWriteSet` carries both chain walks in its run segment, so
  `schedLockSet_endpointReplyRecvOnCore_coversWrites` is a complete claim rather
  than one about a prefix (`.receive` is the arm whose walk sits outside).  The
  replenish half is five exactness frames, one per stage of the four-stage
  composition — the pop's, the block-path return's over
  `cleanupPreReceiveDonationMigrated_…_ne`, the re-donation's over
  `applyRendezvousCallDonation_…_ne` — each keyed on the *sub-segment* the
  definition appends at that stage and composed through
  `replyRecvHandoffReplenishCores_eq_of_legs`.  `tests/SmpIpcSuite.lean` §3.29
  measures the direction the segment assertions cannot see: the arm writes no
  replenish queue on a core the segment does not name, with the empty-segment shape
  as the decisive case.

  **And `.receive`'s coverage names a sub-composition** (WS-RR RR8.12 Cut C6f,
  `v0.35.179`).  It is the one declared arm whose priority-inheritance walk sits
  outside its run segment — declared dynamically through `pipChainSchedFootprint`
  — so `schedLockSet_endpointReceiveOnCore_coversWrites` is stated at the receive
  leg composed with WS-OD OD3.6's donation, which is what that footprint bounded; a
  claim at the whole hand-off was false of it, and a Tier 3 negative refused that
  spelling.  Since WS-LS LS2.3 (`v0.36.67`) the footprint carries the walk's own
  write set by simulation (`endpointReceiveHandoffChainWriteSet`), the theorem is
  stated of `applyReceiveRendezvousHandoff`, the whole hand-off the arm runs, and
  the negative refuses the leg-only spelling instead.  What made the leg statable is
  `endpointReceiveDualWithCapsOnCore_ok_dequeued_eq_head` and its block-path
  sibling: the thread the leg reports is decided by the *pre-state* send queue, so
  a footprint resolved before the transition and a donation resolved after it name
  the same two threads.  The block path needs no post-state guard at all
  (`callDonationSchedContext?_self`), and `queueHeadBlockedConsistent` is taken for
  exactly one corner — a rendezvous whose sender is not a `Call` yet whose donation
  resolver answers `some`.

  **And the seams themselves are covered** (WS-LS LS2.3, `v0.36.67`).
  `SeLe4n/Kernel/SyscallSeamCoverage.lean` composes the sixteen per-arm theorems
  into two seam-level ones.  `syscallDispatchCrossCoreStep_coversWrites` says the
  unified footprint `declaredUnifiedLockSetForAbiEntry` resolves at the entry
  state covers every object-store and scheduler write of
  `syscallDispatchCrossCoreStep`: the register spill, the IPC-buffer TLB fill, the
  checked dispatch (`dispatchWithCapChecked_coversWrites`, one `case` per declared
  arm; the cap-fault arm is excluded by re-running the gate's resolution at the
  spilled state, `syscallResolveCap_congr_objects`) and the wrapper's own writes
  (`stageCallerReturnFor`, `scheduleLocalSuccessorFrom`, `settleResidencyOnCore`,
  framed on the executing core, whose run-queue write the unified footprint always
  names — `mem_unifiedLockSetForSyscall_executingCore`), under
  `st.objects.invExt ∧ queueHeadBlockedConsistent st`.
  `suspendSeamAction_coversWrites` says the unified `.tcbSuspend` footprint covers
  the suspend seam's action.  Neither takes coverage as a hypothesis:
  `unifiedLockSetForSyscall_coversWrites`'s `hCover` is discharged at the seam.
  The wrapper's tail lemmas need no `invExt` — confinement to the executing core
  plus the replenish frames suffice — which is what let the SM8.B confinement
  family be promoted without the staged reschedule-pending lemmas.  LS2.4 makes
  the two theorems the seams' `BracketSpec.covers`.
- `donationBudgetTransfer`: at most one thread per SchedContext — now satisfiable
  for donated states (the donor is `.unbound`; only the server's `.donated`
  references the SchedContext)
- `uniqueWaiters` (RETIRED at WS-RC R4.C.7): no notification has duplicate
  waiters.  Since `v0.36.82` the waiters are an intrusive queue through the
  TCBs' `ntfnPrev` / `ntfnNext` links, one pair per TCB, whose consistency is
  `notificationWaiterConsistent` (part of `ipcReachable`): each end is a TCB
  blocked on the notification, and each blocked TCB is the head or has a
  predecessor linking back, and is the tail or has a successor blocked on the
  same notification that names it back; and each blocked TCB is reached from
  its notification's head along the successor links (`notificationQueueReaches`),
  so every queue is acyclic (`notificationQueue_acyclic`).  A queue's head has
  no predecessor link, and a TCB blocked on no notification holds no
  notification link: a signal's pop clears the woken thread's links and the
  new head's predecessor, and a cancellation clears the victim's, as seL4's
  `tcbEPDequeue` does (PR #932 review); boot refuses a TCB carrying one.

**Production receive cleanup** (AI4-A, v0.27.11): `cleanupPreReceiveDonation` is
wired into the `endpointReceiveDual` no-sender branch (Transport.lean). When a
server blocks on `.receive` without having replied to a prior `.call`, the stale
donated SchedContext is returned to the original owner before blocking. This
prevents SchedContext leaks on the abnormal receive-without-reply path. The
function is defined in Endpoint.lean (co-located with `returnDonatedSchedContext`)
and called before `endpointQueueEnqueue`. On the common path (no stale donation),
it returns `st` unchanged — zero overhead.

**Lifecycle**: `lifecyclePreRetypeCleanup`'s TCB arm runs
`cancelDonationArmOnCore`, which unbinds the context a dying thread holds, by
binding or by donation, as seL4-MCS's `schedContext_unbindTCB` does: a donated
context is left unheld at the head of its reply stack, and its lender gets it
back only through reply_pop. The arm never refuses
(`cancelDonationArmOnCore_ok`), so no SchedContext is left naming a destroyed
thread and no lender can block the server's destroy (`v0.37.36`, WS-SX SX8;
it replaced `cleanupDonatedSchedContext`'s return to the recorded owner).

**Defense-in-depth**: `donateSchedContext` validates `sc.boundThread = some
clientTid` before transferring ownership.

**The MCS reply stack** (WS-OD OD2, v0.34.125).  This is the structure that
makes donation *transitive*; it landed with **no behavioural change**, before the
push that writes it (WS-OD OD4, below).  At OD2 the invariant was vacuously true
of every state the tree reached: the one transition that wrote the fields below
was the donation pop, whose writing arm needs a context that already heads a
stack, and nothing constructed one until OD4's push.  That is the point: the
invariant and its frames exist *before* the transitions that must preserve them,
so no live transition is ever ahead of its own proofs.

- **`SchedContext.scReply : Option ReplyId`** — the head of the context's reply
  stack (seL4-MCS's `sc->scReply`), the field `Reply.wellFormed`'s docstring has
  named since SM6.D and the structure did not have.  Erased by
  `projectKernelObject` in the same class as `boundThread`
  (`projectKernelObject_schedContext_scReply_invariant`), refused by
  `bootSafeObjectCheck` on a boot SchedContext (every admissible boot Reply is
  inert, so a config-supplied head could only dangle), and read by the
  reserved-idle-slot check, because it holds an object id.  Building it is also
  what keeps the eventual push inside `maxLockSetSize`: the push reads the
  previous head off an object the call footprint already write-locks.
- **The stack is doubly linked** (`v0.35.4`).  `Reply.prev` names the frame
  below, and `Reply.next : ReplyStackLink` names the frame **above** — or, on the
  head frame alone, the scheduling context whose stack this is (`.head sc`).  A
  sum type rather than two fields, so "heads a context", "has a frame above" and
  "off every stack" are three states of one value and no object can claim two at
  once.  The context is therefore recorded at the head only, which is what makes
  taking a frame out of the **middle** of a stack an `O(1)` repair of its two
  neighbours (seL4's `reply_remove_tcb`) rather than a walk clearing a per-frame
  context field below the cut.  A single-linked encoding cannot do that, and a
  frame it could not remove stayed on its stack with its caller gone: the Reply
  object and the scheduling context could then never be retyped, and the Reply
  could never be linked to a new caller.
- **`Reply.wellFormed` is no longer `True`** — seL4's `reply_unlink` invariant, a
  stack link in **either** direction only on a Reply whose caller is still
  blocked on it (`caller = none → prev = none ∧ next = none`).  `Reply.isFree` is
  its decidable form and the one spelling of "this Reply may be linked to a new
  caller or retyped", shared by the link guard, the stash admission, the retype
  guard and the boot check.
- **`donationChainWellFormed`** (`SeLe4n/Kernel/IPC/Invariant/Defs.lean`) — six
  clauses: every stored Reply is locally well formed; a context's head resolves
  to a Reply heading that context and conversely; every `prev` link is answered
  by the frame it names (`prevLinkReciprocal`); each context's stack, walked
  from its head, **terminates** (`donationChainFrom`, a fuel-bounded walk); and
  every upward `.frame` link is answered by the frame it names
  (`nextLinkReciprocal`, since `v0.36.140`).  Each
  link is validated by the target's own **upward** link and never by its
  `caller`: Reply objects are re-linked to new callers, so a stale link over a
  reused Reply would otherwise let a donation return read the *new* caller and
  hand the original thread's scheduling context to an unrelated thread, in
  another domain, driven by object reuse.  Relinking clears both links, so a
  reused Reply carries no answer back and the walk stops at it.  The relation is
  stated **both ways** since `v0.36.140` (seL4's `sym_refs` over `replyNext` /
  `replyPrev`): an upward `.frame` link whose target does not point back is
  excluded on every reachable state, because the removal clears the cut frame's
  `next` in the same step that clears the frame above's `prev` (§8.12.11).  That
  is what lets a reply's own links answer that no frame names it.  The readers
  still validate each link they follow, as fail-closed checks.
- **A conjunct of `ipcReachable`, not of `ipcInvariantFull`**, which keeps its
  twenty — and *preserved* rather than assumed.  `donationChainFrame` is the
  reusable frame, stated over the two projections the walk actually reads
  (`replyStackLinks?`, `schedContextStackHead?`) so it is the read set rather
  than an over-approximation of it, with an objects-equality instance, a
  no-chain-object-write instance, the walk's own congruence (the no-Reply-write
  frame) and single-`storeObject` instances for the TCB, SchedContext and Reply
  kinds; `donationChainWellFormed_of_frame` is the payoff.  Its third clause
  (`callerKept`, `v0.35.4`) is what keeps the frame honest about the one step
  that is not one: a transition may not consume a linked frame's caller while
  framing its links, because `Reply.wellFormed` reads both.

`donationChainAcyclic` is unrelated and stays as it is: it constrains the
**binding** graph (`.donated scId owner` edges), which onward donation leaves
chain-free because the binding's `owner` is always the *immediate* donor.  The
transitive structure is the reply stack.

**The pop reads it** (WS-OD OD3.1–OD3.3, v0.34.126), still with **no behavioural
change**.  `returnDonatedSchedContext` takes `newOwner? : Option ThreadId` and
performs four object writes: the context's rebind **and** stack pop as one store
(`boundThread := some originalOwner`, `scReply := head?.bind (·.2.prev)` — one
write, so a frame over either half alone would be false of the operation), the
pop itself (`storeDonationHeadPop`: the consumed head's links cleared, then the
frame below **re-headed** to this context, which is what keeps the new head's
upward link reciprocal), the target's `donationReturnBinding scId newOwner?`, and
the server's `.unbound`.
`returnDonatedSchedContext_eq_legacy_of_none` proves that at `newOwner? = none`
over a context heading no stack the new definition **is** the old one, and every
call site in the tree passes `none`, so OD4's push remains the only phase that
changes behaviour.

- **The head is validated, not assumed.**  `donationHeadOf?` refuses a head that
  resolves to no Reply, or to one donating a different context — the fail-closed
  posture of the `boundThread` guard beside it.  Reading such a head as an empty
  stack would leave a Reply naming a context that no longer names it, which is
  the stale-link shape the chain design exists to refuse.  What rules that arm
  out is named (`donationHeadResolves`) and has two discharges: the chain
  invariant itself, and any step writing no chain object.
- **One derivation, not sixteen copies.**  The fourth store made every remaining
  hand-rolled copy of the operation's case analysis stop compiling, which is what
  `returnDonatedSchedContext_ok_storeChain` was built for; the copies are gone,
  replaced by shared frames (the object-kind transports, the TCB binding rewrite
  in both directions, the binding trichotomy, the Reply frame and the SchedContext
  post-state).  `returnDonatedSchedContext_walk` — the same question with a
  weaker second answer — is retired.
- **Three statements changed, because three claims stopped being true.**  The
  return writes a Reply, so exact Reply preservation became a Reply **frame**
  (`replyStackRewrite`: at most the stack links reset, `caller` exactly
  preserved); the binding trichotomy widened at the target; and
  `replyLinkageFrame` / `donationReadAgreement` dropped from whole-object Reply
  identity to the `caller` projection the conjunct they serve
  (`replyCallerLinkageReciprocal`) actually reads.
- **The depth-≥ 2 obligation is stated now**, in the row that widens the binding
  rather than the row that first produces a `some`: `donationReturnOuterValid`
  says the outer caller is a TCB that gave up its binding and waits on its reply
  and is neither the rebound thread nor the server, and the `donationOwnerValid`,
  `donationOwnerUnique` and `donationBudgetTransfer` preservations are general
  under it.  The `ipcInvariantFull` **composite** is the one exception and says
  so, taking `newOwner? = none` until OD4.3.
- **The return is invisible to every observer, not merely a high one.**  Every
  field it writes is stripped by `projectKernelObject`, so the projection result
  no longer carries an observability hypothesis on the server.

**The pop preserves it** (WS-OD OD3.8, v0.34.132).  Almost every transition in
the tree discharges `donationChainWellFormed` through `donationChainFrame` — it
writes no `Reply.prev`, no `Reply.next` and no `SchedContext.scReply`, so the two
projections the walk reads are fixed.  The pop is the exception the frame family
was designed against, and
`returnDonatedSchedContext_preserves_donationChainWellFormed`
(`SeLe4n/Kernel/IPC/Invariant/DonationPreservation.lean`) is what closes it.  With
it, the predicate is preserved by **every** kernel transition rather than by every
transition but one, and `ipcReachable` carries it as a fact rather than as an
aspiration.

- **The argument is acyclicity, and acyclicity is derived rather than assumed.**
  Clearing the popped head's links is sound for the rest of that context's stack
  only if no frame below links back to it, and for every other context's stack
  only if the head is on none of them.  The second is
  `not_mem_donationChainFrom_of_unlinked` (a Reply carrying no upward link is on
  no chain at all).  The first is
  `donationChainFrom_head_not_mem_tail`, which reads acyclicity off the invariant's
  own **termination** clause: the walk is a function of its starting point
  (`donationChainFrom_deterministic`, over `donationChainFrom_mono_le`), so a head
  appearing again below itself would make the walk from that occurrence return the
  whole chain, which is strictly longer than the suffix it must equal.  No conjunct
  was added to `donationChainWellFormed` to obtain it — a `NoDup` field would have
  been an enumeration standing in for a derivation.
- **The congruence is chain-scoped, not whole-store.**  `donationChainFrom_congr`
  asks agreement at *every* key and is therefore useless here: the pop changes one
  key's links.  `donationChainFrom_congr_on_chain` asks agreement only at the
  chain's own members, which is exactly what the walk reads, and is what carries
  every context's stack across the write.
- **Unconditional in `newOwner?`.**  The pop's third and fourth stores rewrite two
  TCBs' `schedContextBinding`, which is not chain data at any depth, so the
  argument is the same at `none` and at a resolved outer caller.  Unlike the
  `ipcInvariantFull` composite, nothing here is `hBottom`-conditioned.
- **Exercised on the `some` arm, not only on the arm the tree reaches.**  A
  theorem discharged only where the context heads no stack would be
  indistinguishable from one whose writing arm is wrong.  So the depth-2 witness
  of OD2.4 is popped (`donationChainWitness_pop_wellFormed`), and the state the pop
  leaves is shown to satisfy the predicate whole and to head **exactly the tail**
  of the stack it started with (`donationChainWitness_pop_chain`).

**The push writes it, and the chain becomes transitive** (WS-OD OD4, v0.35.2).
This is the row the workstream exists for, and the first one that **changes
behaviour**.  Two edits make donation transitive, and they land in the same cut
because each is false without the other.

- **`applyCallDonation` reads the caller's *effective* context.**
  `callDonationSchedContext?` answers `SchedContextBinding.scId?`, which is
  `some scId` for a `.bound` caller and for a `.donated` one alike — seL4-MCS's
  `maybeDonateSchedContext`, which reads `sender->tcbSchedContext` without asking
  how the sender came by it.  A footprint narrower than its transition is *false*,
  so the resolver and the guard widened in one cut and neither can move without
  the other — and since `v0.35.189` there is nothing left to keep in step, the
  footprint's `endpointCallDonatedSc?` **being** that resolver at the endpoint's
  waiting receiver rather than a second reading beside it.
- **`donateSchedContext` pushes a reply-stack frame.**  Five object writes since
  `v0.35.4`: the context's rebind **and** new stack head as one store
  (`boundThread := some serverTid`, `scReply := some pushRid`), the pushed
  Reply's `prev := sc.scReply` (the old head, read off the same object the first
  store rewrites) and `next := some (.head clientScId)`, the **old head's**
  `next := some (.frame pushRid)` — the store that makes the new frame reachable
  from below, and without which a middle frame could never be removed in `O(1)` —
  the donor's `.unbound` and the server's `.donated clientScId clientTid`.  A
  frame cannot be pushed onto itself, which is refused rather than assumed.  The
  frame is the donor's **own**
  `replyObject` — the Reply the `Call` rendezvous linked to it — so the push
  declares nothing the `.call` footprint had not
  (`lockSet_endpointCallOnCore_covers_donationPush`), and `maxLockSetSize` does
  not move.
- **The push is fail-closed on its frame** (`donationPushFrame?`).  A donor with
  no reply object, one whose reply id resolves to nothing, and one whose reply
  already donates are three distinguishable refusals.  A donation with no stack
  frame is the defect the whole chain design exists to refuse: the next pop would
  then clear an *outer* caller's frame and settle a scheduling context on the
  wrong thread, across a domain boundary.
  None of the three fires on a live path
  (`donationPushFrame?_ok_of_linked`, WS-SX SX37, D67): the donor's reply is
  linked to it by `linkCallerReply` in the same operation, and `linkReply`
  admits only a free Reply (no caller, no `prev`, no `next`), so the frame
  resolves, names the donor and carries no stack link.  The proof is freshness,
  not a whole-store invariant: linked frames no context heads are reachable, as
  in seL4 (`schedContext_unbindReply`, the suspend's head cut and a reply to an
  unheaded top leave them), and none of them is free.
- **The push preserves the chain** (`donateSchedContext_preserves_donationChainWellFormed`,
  WS-OD OD4.5).  The dual of OD3.8, and with both the predicate is preserved by
  every transition rather than by every transition but one.  Freshness is what
  makes the new frame safe and is *checked* rather than assumed: the refusal
  above puts the pushed Reply on **no** context's chain
  (`not_mem_donationChainFrom_of_unlinked`), so prepending it cannot revisit
  a member and the old walk transports verbatim.
- **The migration's source is the intermediate donor's home**
  (WS-OD OD4.6).  `replenishQueueAffinityConsistentOnCore` puts a context's CBS
  replenishments on its **bound thread's** home core; at depth `n` that thread is
  the intermediate server making this call, which is what the dispatch already
  passes.  Proved rather than inherited from the depth-1 reading: a successful
  depth-≥ 2 donation exhibits the pre-state context with
  `boundThread = some caller`.
- **Every pop resolves its new owner** (WS-OD OD4.4).  All six call sites now run
  `returnDonatedSchedContextResolved`, which reads `replyStackOuterCaller?` on its
  own pre-state and hands the answer to the pop; at depth 1 the answer is `none`
  and the site is the pre-OD4 behaviour
  (`returnDonatedSchedContextResolved_eq_legacy_of_no_stack`).  The obligation the
  resolution carries is `replyStackOuterCallerValid`, with two call-shaped
  siblings (`cleanupDonationStackValid` for the pre-receive cleanup,
  `cancelDonationStackValid` for the cancellation reclaim), and it is vacuous on
  every store where no context heads a stack.

**The teardown paths are chain-aware** (WS-OD OD5, v0.35.2).

- **A Reply that still carries a stack link cannot be freshened** (OD5.1, plan
  §3.4's confused deputy).  `linkReply` refuses anything but a **free** Reply
  (`Reply.isFree`: no caller, no link in either direction) — a linked Reply is a
  live frame of some context's stack, and re-linking it to a new caller would make
  the pop that later reaches it hand the original thread's context to an unrelated
  thread, driven by object reuse.  **Refused rather than cleared**: clearing would
  take the frame off a stack the context still heads, so the walk would stop
  mid-chain and the store would satisfy no chain at all.  A head's links are
  cleared by the pop that follows the reply leg in the same transition, which is
  why `Reply.consumed` leaves them in place on a head and clears them everywhere
  else.
- **A cancelled *middle* caller is spliced out of the stack** (OD5.2, re-decided
  by WS-HP HP6.8 at `v0.35.45`).  All three candidate answers are named
  (`CancelledMiddleCallerPolicy`), one is chosen
  (`cancelledMiddleCallerPolicy = .spliceOutTheCut`) and the choice is proved:
  `cancelledMiddleCaller_splices_at_cut` binds the innermost live caller
  `.donated scId outer` — still owed outward — and leaves **every other thread's
  TCB unchanged**, which is exactly what `reclaimToCancelledThread` would not do.
  `spliceThreadReplyFrameOut` takes the cancelled frame off the middle of the stack
  in `O(1)` before its caller link is consumed, so no frame is left on a stack with
  its caller gone, and since HP6.3 it *repairs* the pair either side of the cut
  rather than breaking it: the frame above takes the cut frame's own downward link,
  the frame below links back up at the frame above, and the cut frame's own `prev`
  is cleared (seL4's `reply_unlink` downward half).  **Up to `v0.35.44` it severed**
  — `.severAtCut`, which is upstream's own non-head branch (§8.12.8's correction at
  `v0.35.40`) — and the cost was stated rather than hidden: the original owner's
  reservation ended up with the innermost live caller and no later pop carried it
  below the cut.  The splice is therefore an **improvement on** seL4-MCS rather than
  parity with it; the `severAtCut` constructor is kept because it names the
  behaviour upstream still has.  From the cancellation end the same policy is two
  theorems — the reclaim fires for the holder of the context the victim's own frame
  heads, and declines below the cut.
- **The suspend pipeline pops twice at depth ≥ 2** (OD5.3).  The G2 teardown's
  reply arm can rebind the victim `.donated scId outer`, and the arm selector
  below it re-reads the binding from the **post-teardown** TCB — so the `.donated`
  arm fires on a victim that entered `.unbound`, and its migration's destination
  is the *outer caller's* home core.  That core is not resolvable from the
  victim's pre-state binding, because at the pre-state the victim has none, so
  `suspendThreadOnCoreSchedLockSet`'s replenish segment carries a **triple** for
  G3 — beside which `v0.35.170` appends G2's own migration pair, read off the
  holder's affinity and the torn state rather than off the victim's binding.
- **Retype refuses both halves of a live stack** (OD5.4).  A Reply that is not
  `Reply.isFree` is a frame; a SchedContext with `scReply ≠ none` is a head,
  and by the chain's own completeness clause that is exactly "some frame names
  this context".  Both are `.revocationRequired`, `O(1)`, and fail-closed.
- **Every teardown path either frames the chain or preserves it** (OD5.6).
  `linkReply`, `linkCallerReply` and the TCB-side reply-link clear reach
  `donationChainWellFormed_of_frame`, because they write no chain data.  The push,
  the pop, the splice and the cancellation's reply-link consume carry their own
  preservation theorem, because they do.

**The payoff** (WS-OD OD6.1, v0.35.2).
`passiveServerHoldsDonatedContext_atCallDepthTwo` states what the workstream was
opened to make true: a passive server reached at call depth ≥ 2 holds a
scheduling context **and** that context's `boundThread` names it back — the first
so `resolveEffectivePrioDeadline` reads a real reservation rather than falling
back to the legacy TCB priority, the second so the CBS engine charges it.  The
`onCore` instance adds the replenishment migration, so the reservation's refills
land on the core that now runs the server.

**The stack is doubly linked, and no frame is left on it with its caller gone**
(`v0.35.4`).  WS-OD's closure audit found that `severAtCut` was implemented by
*leaving a frame behind*: a cancelled middle caller's frame stayed on its stack
with its `caller` consumed, the later pop read it as the bottom of the stack and
bound the context outright, and the frame then **headed** that context forever.
Nothing could clear it — the Reply object and the SchedContext could never be
retyped, and the Reply could never be linked to a new caller — so an ordinary
`.tcbSuspend` on a client at call depth ≥ 3 pinned two kernel objects
permanently.  Reachable with no more authority than a TCB write right over a
thread in one's own call chain.

The remedy is seL4's own structure rather than a weakening.  `Reply.donatedSc`
is replaced by `Reply.next : ReplyStackLink`, the policy was unchanged at this cut
(it flipped to the splice at WS-HP HP6.8, §8.12.11), and the removal is carried
out by what is now the **splice**:

- **`spliceReplyFrameOut`** — then a sever — cleared the `prev` of the frame above
  the one being removed, so that frame became the bottom of the stack it heads and
  the removed frame left the structure when its caller link was consumed
  (`Reply.consumed`); since §8.12.11 it re-points that `prev` at the frame below
  the cut instead, and clears it only at a bottom frame.
  It validates the back-link before it writes — a frame whose `prev` does not name
  the frame being cut out is a stale upward link, which the downward-stated
  relation permits and which is therefore read as "nothing above me", never
  repaired.
- **The cancellation path runs it** (`spliceThreadReplyFrameOut`), after the
  reclaim and before `consumeReplyLink`, with both orders pinned.
- **A validated frame below the head whose caller was consumed is now an
  `.error`**, not the bottom of the stack: with the removal in place a linked frame
  always has a blocked caller, so that shape is an invariant violation and
  settling a context on it would hand a reservation to a thread the stack does
  not name.
- **`maxLockSetSize` moved to 16**, because the pop now *writes* the frame below
  the head (it re-heads it) and the suspend pipeline's second pop reads and
  writes one frame further down.  The per-lock cost and envelope that implies are
  stated once, in this document's canonical ceiling sentence.  A footprint that omits an object the
  transition writes is false, which this project rates worse than a wide one.

#### 8.12.8 The reply path runs `reply_remove` too — WS-RM (`v0.35.6`)

`v0.35.4` wired the removal (then a sever; the splice since §8.12.11) into the
**cancellation** path and left the **reply**
path relying on the answered frame being the head: every reply of the nested
Call pattern satisfies that, and a *delegated* reply capability answering its
caller out of order does not.  WS-RM closes it.  Seven things new code must
respect.

1. **One removal step, and both spines call it.**
   `removeCallerReplyFrame caller rid` is seL4's `reply_remove`: the splice
   (folded to the identity when nothing links down to the answered frame, as at
   the bottom of a stack), then the
   consume.  `endpointReplyOnCore`, `endpointReply` and `endpointReplyRecv` all
   run it; a Tier 3 negative refuses a bare `SystemState.consumeCallerReply` in
   any of the three.  The order inside it is the content — the splice reads the
   link the consume clears — and a second negative refuses the swap.
2. **`.reply` and `.replyRecv` declare the frame above the cut, which the splice
   writes.**
   `answeredReplyFrameAbove?` resolves it from the same
   `(st.getTcb? target).bind (·.replyObject)` expression the arm's existing
   reply member comes from, so the footprint and the transition cannot disagree
   about which frame is answered.  **`maxLockSetSize` is 22**, and the per-lock
   cost and envelope that implies are stated once, in this document's canonical
   ceiling sentence.  No *reachable* footprint grew: the new member and the
   donation-return members are mutually exclusive.  And declaring a member is
   not proving the transition writes it — the Tier 3 anchor over each
   footprint's definition asks only that the resolver *occur* there, which is a
   presence check.  `lockSet_endpointReply_frameAbove_write_mem` and
   `lockSet_replyRecv_frameAbove_write_mem` at full arity, with
   `lockSet_endpointReplyOnCore_covers_splicedFrameAbove` and its `.replyRecv`
   twin resolved, are the relation: the reply-path siblings of the coverage the
   cancellation path has carried since `v0.35.4`.  Running that sweep over every
   resolved footprint closed one more — `lockSet_cancelDonationOnCore` had
   `_correct` and `_size_le` and no coverage layer, so nothing tied a member to
   the resolver the footprint reads it from; the six `…_covers_` theorems do,
   with the pop's outer caller a declared *key* rather than a write because the
   pop reads that TCB to validate it.  `lockSet_notificationWaitOnCore` resolves
   nothing, so its parametric lemmas are already the statement at full arity.
3. **The head case is stated, not hidden.**  A frame that heads a scheduling
   context keeps its links when its caller is consumed (`Reply.consumed`,
   deliberately — the pop validates the head by them), so the reply leg's
   post-state satisfies `donationChainWellFormedExcept … rid` and nothing
   stronger.  `endpointReplyCrossCoreDispatch_preserves_donationChainWellFormed`
   is the composite: the donation pop that follows in the same transition
   discharges the transient, exactly as `returnDonatedSchedContext` discharges
   the relaxed donation-owner conjunct.  The fault reply and the reply
   *transfer* (seL4's `doReplyTransfer`) compose it.  It carries **one**
   condition beyond the chain invariant, and it is a **pre-state** fact.  Until
   `v0.35.38` that was `answeredHeadContextIsServerDonation` — that the context
   the answered frame heads is the one the recorded reply server holds, the
   third local coherence fact about a single reply, beside
   `replyDonationOwnerIsAnsweredCaller` and `replyStackHeadIsAnsweredReply`,
   stated rather than derived for the reason those are and exhibited on a
   live-operation state by `tests/SmpIpcSuite.lean` §3.21.  All three were
   **deleted** at WS-HP HP7 (`v0.35.46`) once nothing consumed them and the
   splice had made the third false on reachable states (§8.12.12); the paragraph
   below is why this composite stopped needing the third.  **WS-HP HP4**
   (§8.12.9) retired it from this composite: with the pop keyed on the very
   frame the relaxation sits at, the two name one context by construction.  What
   the composite carried instead was `replyFrameHeadIsBound` — strictly weaker,
   vacuous wherever the answered frame heads nothing — and WS-ZA ZA6.34
   retired that too: the pop handles a head no thread holds
   (`popUnheldReplyHead`), so the composite carries the chain alone.  The remaining bundle composite's
   `hDonationReturned` is still at the pre-state, which is what lets the reply
   *transfer* carry it once rather than once per branch.
4. **`.replyRecv`'s donation pop runs *between* the legs.**  seL4-MCS's own
   order is `doReplyTransfer` → `reply_remove` → `receiveIPC`, and it has to be:
   the receive leg re-links the very Reply the reply leg just answered, and
   `Reply.isFree` reads *both* stack links, so a frame still heading a context
   is not linkable.  With the pop last, `linkCallerReply` and the server-first
   stash both refused `.replyCapInvalid` and no passive server whose client had
   donated could complete a `seL4_ReplyRecv`.  The fused resolution is split
   into `replyRecvPopDonation` and `replyRecvPostReceiveDonation`, each with its
   own bundle theorem stated at the state its own step runs on.
5. **The receive-leg hypotheses are stated at the post-pop state.**
   `replyRecvReceiveLegState` (`replyRecvPostPopState` until `v0.37.6`, when
   the reply leg's capability transfer joined the pop before the receive leg)
   is a total accessor over the pop and the transfer, so the staged
   dispatch payoff's pack stays flat and pre-state-computable; stating them at
   the reply leg's own state is a claim about a state the receive leg no longer
   runs on.
6. **Every reply-stack write names a chain result.**
   `SeLe4n/Testing/ReplyStackWriteCensus.lean` (Tier 1) derives the write-site
   set from the elaborated environment and reconciles it against a registry in
   both directions: a site either states what it does to the chain, or is
   recorded as a half-step of the composite that does.  A new definition that
   consumes a caller's Reply bare is a build failure on the day it is written.
   The primitive list the derivation starts from is itself held to the code by a
   second, independent derivation (`primitiveCoverageViolations`): a definition
   that builds a `Reply` or `SchedContext` record and stores it must be a
   primitive, a registered site, or carry a stated reason for being
   chain-neutral, because `storeObject` takes a whole object and a record update
   can rewrite a stack link without naming any helper.
7. **The removal did not preserve the donation accounting, and that cost was
   the `severAtCut` policy's — closed at depth ≥ 3 by WS-HP HP6 (`v0.35.45`).**
   Taking a caller out of the *middle* of a chain was destructive to which thread
   ends up owning the scheduling context: the removal moved no context, and the
   later pop donated to whatever the remaining stack said was outermost.  On
   `owner → middle → server`, a delegate answering `owner` out of order left
   `owner` `.unbound` permanently and the server's in-order reply then settled the
   context `.bound` on `middle` — where the in-order unwind would have left it
   `.donated … owner`, still owed outward.  A callee that delegates its caller's
   reply capability to a confederate could therefore capture that caller's
   reservation; the authority required is already the authority to unblock the
   victim.

   **The splice closes it, and the payoff is stated.**  Since HP6.8 the removal
   writes the cut frame's own downward link into the frame above and links the frame
   below back up at it (`removeCallerReplyFrame_splices_reciprocally`), so the
   frames below a cut stay on the stack.
   `donationAccountingPreserved_atCallDepthThree` is the statement: at depth ≥ 3 a
   middle removal leaves the reservation **owed outward** and the pop that answers
   the bottom frame delivers it home.  Depth **2** was the residue the splice
   provably could not reach.  From `v0.35.53` to `v0.37.40` a recorded origin
   closed it; WS-SX SX12 deleted that redirect to match seL4-MCS (§8.12.15), so a
   successful pop at depth 2 gives the context to the answered caller, not to the
   owner.

   **It was the policy's, not the chain's, and depth two cannot show that.**  A
   two-frame stack's lower frame is its bottom, so `severAtCut` and
   `spliceOutTheCut` write the same value into the frame above and the two are
   indistinguishable there.  `tests/SmpIpcSuite.lean` §3.22 is the depth-three
   witness where they differ; up to `v0.35.44` it measured the sever's cost and
   since `v0.35.45` it measures the splice's payoff, with two negatives spelling the
   retired values so the assertions are known to discriminate.  §3.20 pins the
   depth-two halves, and that they pass **byte-identically** across the policy flip
   is the measurement that the change is confined to depth ≥ 3.

   **It is what seL4-MCS does too** — re-verified at `v0.35.40` against upstream
   source at master, 13.0.0, 12.1.0, 12.0.0 and 11.0.0: `reply_remove`'s non-head
   branch writes `REPLY_PTR(next_ptr)->replyPrev = call_stack_new(0, false)` under
   the comment *"not the head, remove from middle - break the chain"*.  It writes
   **zero**, not the cut frame's own `replyPrev`.  `v0.35.14` claimed the reverse
   and cited a line that is in no release, and nine prose sites carried that claim
   until `v0.35.40` withdrew it.  So the cost above is upstream's cost too, and
   moving to `spliceOutTheCut` is an **improvement on** seL4-MCS rather than parity
   with it.  It requires moving the reply path's pop trigger from the recorded
   server's binding to the answered frame's head-ness first; that is **WS-HP**,
   registered in `docs/REGISTERED_DEBT.md` with closure target before v1.0.0, and
   until it closes v1.0.0 must not claim — of either kernel — that completing a call
   chain returns a client's reservation at depth ≥ 3.  The trigger flip landed
   for the reply path at `v0.35.38` (§8.12.9) and for the cancellation path at
   `v0.35.39` (§8.12.10); the splice is HP6.

   **And the splice does not close depth two** (re-scoped at `v0.35.42`; the depth-2
   half is seL4-MCS's outcome since `v0.37.41`, §8.12.15).  The
   paragraph above says why: a bottom frame's removal writes the same `none` under
   either policy, so a client answered out of order at depth 2 still lost its
   reservation to the intermediate caller after HP6, and §3.20 — which exercises
   that shape — asserted only the structural outcome until HP10.9 inverted its
   accounting halves.  The defect is therefore
   *reachability-based ownership* rather than the removal policy, which is why
   upstream has it too (`reply_pop` donates to the answered frame's own
   `replyTCB`).  WS-HP HP10 closed it at `v0.35.53` with a recorded origin the pop
   redirected to; WS-SX SX12 deleted that redirect at `v0.37.41` to match seL4-MCS
   (§8.12.15), so at depth 2 the pop gives the context to the answered caller.

#### 8.12.9 The donation pop is head-driven — WS-HP HP4 (`v0.35.38`)

Both reply spines and `.replyRecv`'s pop decide whether to return a donated
scheduling context from **whether the answered reply frame heads one**
(`replyFrameHeadHolder?`), not from whether the recorded reply server holds a
`.donated` binding.  The two triggers agreed on every state the sever could
produce — HP2.1 proved it under the coherence facts, and HP2.3's
`severAtCut_pop_leaves_no_head` ruled out the state where they differ — so the flip
preserved behaviour and the golden trace was byte-identical.  Its purpose was HP6:
the orphan head a splice can leave is exactly what a binding-driven trigger cannot
see, and since HP6.8 (`v0.35.45`) that state is **reachable**.  Both scaffolding
theorems are now gone: HP2.3's pin was deleted with the policy flip, because its
first conjunct was the policy constant at the old value (a tombstone comment beside
the `WS-HP HP2.3` banner in `IPC/Invariant/Defs.lean` records what replaced it), and
HP2.1's equivalence was deleted at HP7 (`v0.35.46`) with the binding-driven resolver
it related.  What carries the evidence instead is an *executed* witness —
`tests/SmpCrossCoreReplySuite.lean` computes the retired reading beside the live one
on the agreeing shape and at an orphan head (§8.12.12).

Seven properties of the surface this leaves.

1. **The answered frame is an argument, and has to be.**  The reply leg's
   `consumeCallerReply` clears the answered caller's `replyObject`, so
   `answeredFrameHeadContext?` answers `none` at every state the pop runs on.
   The frame is resolved on the **pre**-state through `answeredReplyObject?`, the
   one expression the arm's footprint members also come from;
   `answeredFrameHeadContext?` is that resolution composed with the frame-keyed
   `replyFrameHeadHolder?` rather than a second spelling.  Everything the pop
   *decides* is read at its own state, which is what keeps
   `returnDonatedSchedContext`'s `boundThread` guard vacuous rather than
   load-bearing.  `.replyRecv` needs no resolution at all: `rid` is the reply
   capability the arm was invoked with.

2. **The trigger's second component is the thread that LOSES the context**,
   where the retired resolver's was the one that gains it — same type, opposite
   role, and under the flip the pair also moves from
   `returnDonatedSchedContext`'s `originalOwner` position to its `serverTid` one.
   `answeredFrameHeadContext?_boundThread` is the theorem that the component *is*
   `sc.boundThread`.

3. **The pop validates the thread it rewrites.**  The head-driven recipient is
   the answered caller, which no binding the operation reads constrains, so
   `donationRecipientAcceptable` refuses one that is not `.unbound` — O(1),
   fail-closed, inert on every reachable state, and what stops a reply from
   overwriting a reservation the caller had acquired for itself while blocked.

4. **`replyDonationReturn?` is not the trigger.**  It answers "does this thread
   hold a donated context", which the two pre-receive cleanups and the
   cancellation reclaim still ask; its argument is the holder while the
   trigger's is the answered caller.

5. **The priority-inheritance reversion is unmoved**, because it keys on waiters
   rather than on donations — a walk from the context's `boundThread` would
   start at the wrong thread on exactly a delegated reply.

6. **The two reply footprints still resolve their donation members through the
   binding**, and `lockSet_endpointReplyOnCore_covers_headDrivenPop` is what says
   they cover what the head-driven pop writes.  Repointing them is HP6.2, the
   cut that makes the divergence reachable.

7. **The frozen mirror is head-driven too** (HP4.7).
   `frozenEndpointReplyWithDonationReturn` reads
   `frozenReplyFrameHeadHolder? st replyId` — no resolution needed there, because
   `replyId` *is* the presented capability and `frozenEndpointReply` refuses it
   unless the target's own `replyObject` names it — and hands the context to the
   answered caller rather than to a binding's recorded owner.
   `frozenEndpointReplyServerDonation?` is deleted rather than left beside the
   new reading.  The mirror's **removal** followed at HP8 (§8.12.13), which is the
   cut that makes it splice.  The flip belongs to this cut because
   `frozenBranchOperationChecked .endpointReplyToBlockedCaller = true` is a
   machine-checked claim that the frozen composite is run beside this operation,
   so a binding-driven mirror of a head-driven operation would be one question
   answered in two places.  `FO-042` is what makes that claim a measurement: it
   fires the pop on both surfaces, which no half of `FO-041` had ever done, and
   its second half is the state where the two candidate triggers disagree.
   Asking that question also closed two live guards the mirror lacked: HP4.6's
   **recipient guard** (item 3), which is head-driven-specific and so could not
   have been absent before this flip, in the live order and before every write;
   and the live step's **ID promotion** — `applyReplyDonation` refuses a holder
   `ThreadId.toValid?` will not promote — spelled `holder.isReserved`, because
   that surface asks "is this id usable" through `frozenLookupTcb`, whose
   predicate *is* `isReserved` and is exactly `= sentinel`, so it gains no second
   convention.  `FO-042`'s third and fourth halves are their witnesses.

#### 8.12.10 The cancellation reclaim is head-driven too — WS-HP HP5 (`v0.35.39`)

`cancelIpcBlocking`'s reply arm hands a cancelled caller's donated scheduling
context back (WS-RR RR7.22's remediation, seL4-MCS's `reply_remove`), and since
HP5.1 it finds that donation the same way the reply path does: through the
victim's **own reply frame's `.head` link**, not through the victim's recorded
reply target.  `cancelledCallerDonation? st _tid tcb` is `replyFrameHeadHolder?
st rid` at `tcb.replyObject`, under the `.blockedOnReply` arm gate that every
exclusivity lemma in the cancellation family reads.

It is **forced** by HP6 rather than merely symmetric with HP4: after the splice a
frame becomes the head whose recorded reply target is gone and `.unbound`, so a
binding-driven reclaim declines there and leaves `.donated scId victim` live
across a cancellation that has made the victim `.ready` — which is exactly the
`donationOwnerValid` break RR7.22 was written to close, reappearing at the one
state that reading cannot see.

Six properties of the surface this leaves.

1. **The frame must record the victim as its caller** (WS-SX SX14.1, D41,
   "Match seL4": seL4's `reply_pop` donates to `reply->replyTCB`).  The binding
   reading's `owner == tid` check is gone, and the head reading reads the frame
   the victim holds only where that frame records the victim as its caller
   (`replyRecordsCaller`, a word compare); a frame recording another thread
   declines.  On every state where the reply linkage holds the guard never
   declines (`cancelledCallerDonation?_eq_unguarded_of_linkage`), so it changes no
   reachable behaviour; it makes the recipient of the pop the frame's recorded
   caller as a fact of the pop's own state, which the labelled pop's owner
   obligation reads.  `cancelledCallerDonation?_independent_of_victim` is retired.
   What keeps the *write* safe besides is HP4.6's `donationRecipientAcceptable`,
   which refuses a recipient already holding a binding.

2. **`donationHolderIsReplyTarget` is retired**, not kept beside the new reading:
   it stated a fact about a recorded reply target nothing now reads.  Its
   successor is `donatedContextIsOwnerFrameHead` — the donation the victim owns is
   the one its own frame heads, and the trigger finds it at the same
   `(context, holder)` pair.  It runs **binding → head**, the opposite direction
   from the reply path's `answeredHeadContextIsServerDonation` (§8.12.9) — a
   predicate HP7 (`v0.35.46`) then deleted, since on the reply side the trigger
   witnesses what it asserted (§8.12.12) — because here the consumers quantify over
   bindings while the trigger reads frames.  `donatedContextIsOwnerFrameHead`
   survives for exactly that reason: its direction is the one no trigger supplies.
   `…_of_donationOwnerValid` is the builder and measures the cost: all but two
   clauses come out of `donationOwnerValid`, leaving the frame-head link and the
   holder's promotability as what no invariant entails.

3. **A resolved holder may resolve to no TCB.**  `SchedContext.boundThread` is
   tied to no stored TCB by any invariant, unlike a thread read out of a stored
   binding.  What rules the case out is the pop **declining**
   (`returnDonatedSchedContext_ok_server_not_reserved`); since `v0.36.136` the
   reclaim runs no holder abort, so nothing further acts on the holder.

4. **`returnDonatedSchedContext_ok_under_invariants` became an instance.**  The
   general form `_ok_of_boundAndRecipient` takes the context, its bound thread and
   the recipient's `.unbound` as arguments — the head reading supplies the first
   two off the trigger and has no binding to read the third from — with the
   binding-keyed form derived from it.  One success argument, two keyings.

5. **Two footprint claims became theorems.**  `cancelReclaimHead?_eq_replyObject`
   (the head the pop clears **is** the victim's own reply object — what the
   reply path stated as `replyStackHeadIsAnsweredReply`, seen from the cancellation
   end and *proved* rather than assumed, which is why HP7 could delete that
   predicate) and
   `cancelSplicedFrameAbove?_of_donation` / `cancelSplicedFrameBelow?_of_donation`
   (a reclaim excludes both removal members).  Both were sentences about every
   reachable state in footprint docstrings, and the binding reading could not have
   stated either.  The wake and both below-head members needed **no**
   re-resolution, because they are derived from the trigger.

6. **Below the cut the reclaim declines on the stack.**
   `cancelledCallerDonation?_none_below_the_cut` and
   `cancelledCallerDonation?_some_of_frame_head` are stated over `replyFrameAbove?`
   and `replyFrameHeadContext?` with no binding hypothesis: a frame with a frame
   above it heads nothing, so the pop's trigger and the splice's are exclusive by
   construction.  That is the removal policy seen from the cancellation end, and the
   fact HP6.8 consumed to make the splice live.

The reclaim is exercised for the first time at HP5.5
(`tests/SmpCancellationSuite.lean` §3.20): before it, every `.blockedOnReply`
fixture in the tree held a Reply whose `next` was unset, so the arm declined under
both readings and the flip would have landed untested.  The witness fires it on the
agreeing seL4-MCS shape and on the **orphan head** where the two readings differ,
computing both answers side by side so the assertions are known to discriminate.

Two fixtures that *claimed* to exercise it were corrected in the same cut rather than
re-blessed, and both were found by the flip rather than by the sweep the plan
prescribed: the golden trace's `SCO-020b/c/d` built a `.donated` binding with no Reply
object at all, and `tests/SmpIpcSuite.lean`'s OD5.2 pair handed the resolver a TCB with
no `replyObject`, so its "fires" and "declines below the cut" halves declined for the
same reason.  `main_trace_smoke.expected` is byte-identical afterwards — the correction
is to the state, not to the expectation.

#### 8.12.11 The removal splices rather than severs — WS-HP HP6 (`v0.35.45`)

`cancelledMiddleCallerPolicy = .spliceOutTheCut`.  Taking a caller out of the
*middle* of a reply stack now repairs the two frames either side of the cut
instead of breaking the chain there, so the frames below a cut stay on the
context's stack and the reservation goes on travelling outward to the caller that
owns it.

**The removal is three stores.**  `spliceReplyFrameStores` writes
`above.prev := some below`, `below.next := some (.frame above)`, and the cut
frame's own links cleared (`prev := none, next := none`, seL4's `reply_remove`;
the `next` too since `v0.36.140`).  The third is not optional: without it the cut
frame keeps a `prev` that nothing below names back, which falsifies
`donationChainWellFormed.prevLinkReciprocal` at the cut frame, and a `next`
whose target no longer answers it, which falsifies `nextLinkReciprocal`, so the bare splice would owe a relaxed predicate and
`SeLe4n/Testing/ReplyStackWriteCensus.lean` would have had to accept a half-step
where the sever stated its result outright.  With it the invariant is preserved
**outright** across the removal
(`spliceReplyFrameOut_preserves_donationChainWellFormed`,
`removeCallerReplyFrame_preserves_donationChainWellFormed`), and it costs nothing:
the cut frame's lock is already a declared write member on both removal paths, so
`maxLockSetSize` was unmoved by it, at HP3.5's twenty-three (HP10.6 has since
taken it to twenty-four, for a member of its own — the TCB a bottom-of-stack pop
redirects the reservation to).

**The below side degenerates rather than refusing.**  `spliceFrameBelow?` answers
`Option`: a `prev` that does not resolve, one naming the frame above, and a frame
below whose own `next` does not link back are all *not followed*, and the removal
then clears the frame above's `prev` (and its `next` too where it names the cut
frame back, `Reply.unlinkedFrom`) and the cut frame's links, which is the sever.  So this operation's refusal
set is **exactly** the pre-WS-HP one — every refusal theorem carries verbatim,
`spliceReplyFrameOutOrSelf`'s fold soundness included, and
`spliceReplyFrameOut_eq_sever_of_no_frame_below` is the definitional equality that
makes every repair a case split whose `none` branch is the pre-HP proof.  A stale
upward link is excluded on every reachable state (`nextLinkReciprocal`); the
reciprocity checks (`donationChainFrom`, `replyFrameOnLiveStack`) stay as
fail-closed checks on states the invariant does not vouch for.

**The two facts the sever could not state.**
`removeCallerReplyFrame_splices_reciprocally` — after a middle removal the frame
above names the frame below and the frame below names the frame above — and
`donationAccountingPreserved_atCallDepthThree`, which is the workstream's payoff:
at reply-stack depth ≥ 3 a middle removal leaves the reservation **owed outward**
and the pop that answers the bottom frame delivers it home.  Both are stated with
no key-distinctness hypothesis, derived instead from the store's contents, because
`ReplyId.toObjId` and `ThreadId.toObjId` are two wrappers over one `ObjId` and a
numerical collision is representable.  The first is stated at the *removal* rather
than at the splice, because the consume that follows clears the cut frame's
remaining link and a claim about the splice alone would say nothing about whether
that clear disturbs the pair it just built.

**The ordering that was enforced.**  The splice re-heads a frame whose recorded
reply server is by then gone and `.unbound`, so under a binding-driven pop trigger
answering it would run no pop and leave a consumed frame heading a context — the
object pinning `v0.35.4` closed.  The trigger therefore moved first, for the reply
path at `v0.35.38` (§8.12.9) and for the cancellation path at `v0.35.39`
(§8.12.10), and only then the policy.  `severAtCut_pop_leaves_no_head` was the pin
on that ordering and is **deleted** with the flip, because its first conjunct was
the policy constant at the old value.  Its negative twin
`answeredHeadContextIsServerDonation_false_of_orphan_head` was kept in this cut,
having changed from a prohibition into a fact about reachable states — which is the
warrant HP7 (`v0.35.46`) then spent, deleting the coherence predicate and this
refutation with it, a refutation having no subject once the thing it refutes is
gone (§8.12.12).

**Improvement on upstream, not parity.**  `reply_remove`'s non-head branch writes
zero into the frame above — re-verified at `v0.35.40` against upstream source at
master, 13.0.0, 12.1.0, 12.0.0 and 11.0.0 — so seL4-MCS strands the reservation at
depth ≥ 3 too.  The `CancelledMiddleCallerPolicy.severAtCut` constructor is kept
for that reason: it names the behaviour this kernel diverged from and that upstream
still has.

**What is not closed, and the measurement that says so.**  At depth **two** the
frame below the cut is the stack's bottom, so both policies write `none` into the
frame above and the splice provably cannot reach the loss: a delegate answers the
client out of order, the client's frame leaves the stack, and the later in-order
pop binds the reservation to the *intermediate* caller.  `tests/SmpIpcSuite.lean`
§3.20's depth-two halves passed **byte-identically** across this flip, and the
golden trace is byte-identical, which was exactly that measurement (HP10.9 then
inverted those halves, and WS-SX SX12 restated them to seL4-MCS's outcome —
§8.12.15).  §3.22 inverted from a COST witness to a
PAYOFF witness in the same cut, keeping the in-order half — restated as an
**agreement**, since the two now coincide — and gaining two negatives that spell
the retired sever's values so the assertions are known to discriminate.

#### 8.12.12 The stated coherence facts retire — WS-HP HP7 (`v0.35.46`)

A donation pop keyed on a *binding* had to be told things about the reply stack
that no invariant in this kernel entails.  Three such facts were **stated** on the
reply path — that the returned donation's owner is the thread the reply answers
(`replyDonationOwnerIsAnsweredCaller`), that the returned context's stack is headed
by that caller's own reply object (`replyStackHeadIsAnsweredReply`), and that the
context the answered frame heads is the one the recorded reply server holds
(`answeredHeadContextIsServerDonation`) — because `donationOwnerValid` relates a
caller's recorded reply target to no donation and `donationChainWellFormed` carries
no binding clause at all.

Under the head-driven trigger (§8.12.9) they are not weaker obligations; they have
no subject.  The resolver reads the context off the answered frame's own `.head`
link and validates that context's `scReply` against the *same* frame, so what a
caller used to supply is a consequence of the trigger firing:
`answeredFrameHeadContext?_head_is_answered_reply`, `…_donationHeadOf` and
`…_boundThread` are the derivations, and they take no hypothesis.  All three stated
facts, both vacuity discharges of the third, the scaffolding that consumed them,
HP2's equivalence and refutation, and the binding-driven resolver
`endpointReplyServerDonation?` itself are **deleted** — nine declarations.

Four things this section fixes for a reader.

1. **The third fact is not merely unused; it is false.**  Since the splice went
   live (§8.12.11) a removal re-heads a frame whose recorded reply server is gone
   and `.unbound` — the *orphan head* — and
   `answeredHeadContextIsServerDonation` fails there outright.  A proof asking for
   it would be asking for a premise this kernel refutes.

2. **A fourth stated fact survives, and is the one to reach for.**
   `replyFrameHeadHolderDonation` says the holder's binding *is* a donation of the
   context its frame heads, which the trigger does **not** witness, and it has
   twelve-plus consumers including both reply-stage fields of the dispatch
   quiescence packs.  Its own docstring claimed this phase retires it; the claim
   was corrected rather than acted on.  Of the three facts, two are *eliminated*
   and one is *migrated*.

3. **`recordedReplyServer?` is not retired with the resolver built over it.**  The
   priority-inheritance chain walk reads it, because that walk keys on waiters
   rather than on donations, and on a delegated reply the recorded server is not
   the holder.

4. **The evidence HP2 produced is kept as an executed witness rather than as a
   theorem.**  `tests/SmpCrossCoreReplySuite.lean` computes the retired
   binding-driven reading beside the live one on the agreeing shape and on the
   orphan head, with the retired spelling private to that suite — so "the two
   triggers agree here and disagree there" is *measured* rather than asserted
   under hypotheses nothing reachable satisfies.  That is the pattern
   `tests/SmpCancellationSuite.lean` §3.20 set for the cancellation side and
   `FrozenOpsSuite`'s `FO-042` for the frozen surface.

The dispatch quiescence packs shed no field here: HP4 re-keyed their reply-stage
conjuncts onto the head-driven reading in the cut that flipped the trigger, which
is where a pack field belongs — one stated at a state its own step no longer runs
on is a claim about a different state.

#### 8.12.13 The frozen mirror splices too — WS-HP HP8 (`v0.35.47`)

`FrozenOps` was reached by neither library root and was in no staged allowlist,
so its divergences were the ones nothing else caught — it is in `SeLe4n.lean`
since `v0.35.60` (§8.12.16) — and it holds the **live**
`SeLe4n.Kernel.Reply`, links and all, because `Model.freeze` copies a live state's
Reply objects verbatim.  A frozen state taken mid-call-chain therefore carries a
doubly linked reply stack exactly as the live one does, and a removal that severs
there loses the frames below a cut exactly as the live sever did.

The trigger half of this mirror flipped at HP4.7 (§8.12.9); this is the removal.
`frozenSpliceReplyFrameOut` replaces `frozenDetachReplyFrameAbove`, clause for
clause with the live `spliceReplyFrameOut`: the same three stores, the same
declining below side, the same refusal set.  The sever's names are **deleted**
rather than kept beside a spliced body — HP6.1 had kept them deliberately, because
a `frozenDetach…` beside a live `splice…` read as the *schedule*, and this is the
cut in which that schedule is discharged.

Four things this section fixes for a reader.

1. **The splice's third store is not observable through the composite.**
   `rid.prev := none` is seL4's `reply_unlink` downward half, and the
   `Reply.consumed` that follows the removal on the reply path clears the same
   field on a frame heading nothing — so the whole frozen suite still passes with
   that store deleted.  Measured, not assumed.  An assertion about the cut frame's
   own links taken from the composite's post-state therefore tests `consumed`
   rather than the splice, which is an inert witness reading as coverage; the
   store is load-bearing regardless, and becomes observable the moment `consumed`
   changes.  `FO-043`'s last half drives the primitive directly for that reason.

2. **Depth ≤ 2 structurally cannot measure this flip.**  A two-frame stack's lower
   frame is its *bottom*, so both removal policies write the same value into the
   frame above — the same sentence that explains why §3.20 cannot measure the live
   depth-≥ 3 defect.  Every scenario this surface carried before HP8 sits at depth
   ≤ 2 and passed **byte-identically** when the splice landed, which is the finding
   rather than the reassurance: the phase would have landed on evidence about its
   fixtures.  `FO-043` is a three-frame stack with the answered caller holding the
   **middle** frame, mutation-verified in both directions — the pre-HP8 sever fails
   it while every control still passes.

3. **No pop fires on a middle frame, and that is correct.**  The cut frame heads
   nothing; the frame above it does.  So a middle reply removes a frame and moves
   no reservation, and the removal's connectivity is the whole content of the
   scenario.

4. **The write census carries three frozen splice entries where the sever had
   two.**  The store step is registered on its own, as the live
   `spliceReplyFrameStores` is, because it performs the writes with none of the
   removal's resolution or validation — so a transition reaching for it directly is
   a site.  Each is a `mirrors` entry naming the live counterpart of the *same
   shape*, which makes the store step's chain terminate in a stating entry two hops
   out rather than one, through the live half-step.

#### 8.12.14 The splice composes — WS-HP HP9 (`v0.35.48`)

The splice writes `above.prev := some below`, where `below` is the cut frame's own
downward link — and `below`'s own downward link is **not touched**.  At reply-stack
depth 3 the frame below a cut *is* the bottom, so "the stack reconnects" and "the
frame beneath the reconnection survives" are one statement and §3.22 cannot
separate them.  Four frames is the shallowest stack with **two** below a cut, which
is what makes the splice's transitivity a proposition: `tests/SmpIpcSuite.lean`
§3.23 cuts the third frame of a four-frame stack, shows the untouched bottom frame,
and drives **three** successive pops — holder → second frame's caller → bottom
frame's caller → `.bound` on its owner — where §3.22 needs two.  Each pop is taken
at the thread the **previous** pop's `replyStackOuterCaller?` resolved, so the chain
follows the kernel's own answer rather than supplying it; a chain whose recipients
the fixture chooses would measure the fixture.

Two things that scenario establishes about its own reach, recorded because a reader
would otherwise infer the wrong one.  A code mutation of the splice's *stores*
never reaches it: `spliceReplyFrameStores_cases` states the three stores exactly,
so the full sever and a reconnection that clobbers the frame below's own downward
link both fail to **elaborate**.  The store shape is therefore pinned by a theorem,
and the witness's subject is the composition, which no theorem states.  And it is
non-vacuous by construction, since every pop assertion reads a refusal as `false`.

**The upstream facts this workstream rests on are recorded beside the code they
justify** — `donationRecipientAcceptable`'s docstring — rather than only in a plan,
each naming the revisions read.  `reply_pop` donates only under
`if (tcb->tcbSchedContext == NULL)`; the pop's trigger is
`call_stack_get_isHead(reply->replyNext)`; and `reply_remove`'s non-head branch
writes **zero** into the frame above, so upstream severs and this kernel's splice
is an improvement on it rather than parity with it.  Naming the tag rather than the
repository is the remedy for `v0.35.14`, which asserted the opposite, quoted a line
that exists in no release, and propagated it to nine prose sites and three
docstrings that had been right.

**What HP9 does not close.**  At depth 2 the removal takes the client's frame off
the *bottom* of its stack, both removal policies write `none` into the frame above a
bottom frame, and the splice therefore provably cannot reach that loss.  What HP9
earned is the depth-≥ 3 half.  The depth-2 half was closed at `v0.35.53` by a
recorded origin and reopened, to match seL4-MCS, when WS-SX SX12 deleted it at
`v0.37.41` (§8.12.15).

#### 8.12.15 The pop gives the context to the caller it answers — WS-SX SX12 (`v0.37.41`)

seL4-MCS's `reply_pop` gives the context to the caller of the frame it answers
(`schedContext_donate(sc, tcb)`), and so does this kernel, on every arm and on
both surfaces.  From `v0.35.53` (WS-HP HP10.9) to `v0.37.40` the pop instead
redirected a bottom-of-stack return to a donor the context recorded
(`SchedContext.donationOrigin`, validated through a TCB back-link), so that a
client answered out of order kept its reservation at depth two.  WS-SX SX12
(decision D31, "Match seL4") deleted that redirect, the resolver and guards that
fed it, the two fields, every write, clear, projection clause and frozen mirror of
them, the footprint member and lock-set bound that counted the redirected
recipient, and the depth-two theorem that stated the payoff.

What stays is seL4's outcome, measured on the live surfaces:

- the dispatch's replenishment migration goes to the answered caller's home core
  (`replyDonationReturnReplenishCores` names `determineTargetCore st target`);
- the frozen composite reads the same caller (`FO-044`,
  `differentialEndpointReplyGivesAnsweredCaller`);
- `tests/SmpIpcSuite.lean` §3.20 settles the reservation on the answered caller on
  the live reply spine, and `runMiddleFrameRecipientChecks` drives the middle-frame
  shape (O → M → N under a server holding the context; a live suspend of M, then a
  live reply to N) and asserts that N is given the context and O stays unbound.
  That shape is where the redirect gave the context to O, a thread whose frame had
  left the stack (the middle-frame recipient bug, Low, reported 2026-11-23).

A client answered out of order at depth two therefore loses its reservation to
the caller its frame's answerer called, as it does upstream.  The depth-≥ 3
splice (§8.12.14) is unchanged.

#### 8.12.16 The teardown's bundle statement is honest about its own state — WS-RR RR8.7 (`v0.35.80`)

Two production theorems about the reply-link teardown asked for `ipcInvariantFull`
of the state they run on **together with** that state's answered caller not being
`.blockedOnReply`.  Those two premises are **contradictory**.  `replyCallerLinkage`'s
second direction says that a stored Reply naming a caller obliges that caller to be
reply-blocked, so a state satisfying the bundle has no woken thread whose Reply still
names it — which is exactly what the second premise asserts.  The premises therefore
held on **no state**, both theorems asserted nothing, and their names
(`consumeCallerReply_preserves_ipcInvariantFull`,
`removeCallerReplyFrame_preserves_ipcInvariantFull`) read in a bundle search exactly
like coverage.

`replyCallerLinkage_refutes_woken_linked_caller` is the machine-checked form of that
reading: from the bundle's own reciprocity and a woken caller whose Reply still names
it, `False`.  It is a **permanent pin**, not a step in a proof — nothing consumes it,
and a Tier 3 anchor keeps it, because a refutation nothing states is a refutation the
next cut re-discovers by shipping the defect again.

The honest pre-state is the bundle with reciprocity relaxed **at one thread**, and the
relaxation is the narrowest one that admits the state.  `replyCallerLinkageExcept st
woken` still requires the reciprocal pair to *exist* at the woken thread — the Reply
resolves and the thread names it back — and drops only the blocking clause, written as
a **disjunct** (`tid = woken ∨ ∃ ep rt, tcb.ipcState = .blockedOnReply ep rt`) rather
than by excusing the thread from the clause.  Excusing it would also drop the pair, and
the pair is what the teardown reads.  `ipcInvariantFullExceptReplyLinkage st woken` is
the twenty conjuncts with that one substitution; it stands to `replyCallerLinkage` as
`ipcInvariantFullExceptDonationOwner` (§8.12.x) stands to `donationOwnerValid`, and it
is registered with the de-threading gate's pre-state predicates so the gate reads it as
a pre-state rather than as a threaded post-state conjunct.

**The unit is the pair, not either half.**  The restore alone
(`restoreToReadyStaging`) wakes the victim and so *breaks* reciprocity's second
direction, leaving the relaxed bundle and nothing stronger
(`restoreToReadyStaging_establishes_ipcInvariantFullExceptReplyLinkage`).  The teardown
alone would break the third clause, since it clears `replyObject` without unblocking.
Each is the other's repair: the teardown consumes the link the restore's wake left
dangling, so `consumeReplyLink_closes_exceptReplyLinkage` turns the relaxed bundle back
into the full one, and `restoredAndConsumed` — the composition the cancellation reply
arm actually performs — is what carries `ipcInvariantFull` end to end
(`restoredAndConsumed_preserves_ipcInvariantFull`).  A claim taken at either half is a
claim about a state the arm does not rest at.

**The removal's own statement landed at `v0.35.188` (WS-RR RR8.16), and what it needed
was a unit rather than an argument.**  Deleting the retired composite left
`removeCallerReplyFrame` — the splice then the consume — with no `ipcInvariantFull`
result at all, and the honest one is the relaxed form.  The obstacle was that
`replyCallerLinkageExcept` was written **flat**: a `replyLinkageFrame` transports the
reciprocal *pair*, and with no name for the relaxed pair there was nothing for it to
carry, so the splice's relaxed carriage would have had to re-run the full store's case
analysis.  It is now split exactly as `replyCallerLinkage` is —
`replyCallerLinkageReciprocalExcept st woken ∧ blockedOnReplyHasReplyObject st` — and
`replyCallerLinkageReciprocalExcept_of_frame` is `replyCallerLinkageReciprocal_of_frame`
one strength down, differing only where the relaxation is spent.  The frame the two
share is the family member the tree lacked:
`storeObject_reply_caller_replyLinkageFrame`, a `.reply` store that keeps the stored
Reply's `caller`, which its neighbour `storeObject_nonTcbNonReply_replyLinkageFrame`
excludes on purpose because a store that *overwrote* a Reply would destroy a back-link.

Three things that cut fixed the shape of, and each is one question given one owner.
**Everything but the reciprocal pair is proved once**
(`storeObject_reply_stackLinks_preserves_nonReciprocal`, over the six pre-state facts a
stack-link store actually reads) and assembled twice, because the full bundle and the
relaxed one differ in the pair and nowhere else.  **The splice's store chain has one
owner** — `spliceReplyFrameOut_transport`, stated over *any* predicate a
caller-preserving Reply store carries — since which stores run, in what order, with
which lookups surviving between them, is a fact about the operation and not about a
bundle; both carriages are one application of it, and
`spliceReplyFrameOutOrSelf_replyLinkageFrame` is that same transport at
`P := replyLinkageFrame st`.  And **the composite states every hypothesis on the state
the removal runs on**: the answered Reply survives the splice with its `caller`
(`replyCallerAgree`) and the woken caller's TCB survives it verbatim
(`spliceReplyFrameOutOrSelf_tcb_backward`), both discharged inside
`removeCallerReplyFrame_establishes_ipcInvariantFull_of_exceptReplyLinkage` rather than
pushed onto a caller who would have to reason about a state the operation does not rest
at.

The premises are **jointly satisfiable, and that is exhibited rather than argued**:
`restoredAndConsumed_preserves_ipcInvariantFull` already supplies the relaxed bundle and
the woken caller's non-`.blockedOnReply`-ness *at one state*, which is exactly the
pairing the deleted theorem could not have — so the vacuity this section is about is
refuted by a live production composite rather than by a fixture.  Nothing consumes the
new composite today (the reply spine proves the same result per conjunct over the whole
`endpointReply`, and collapsing those two routes is a cut of its own), so it is
**anchored** for the reason `replyCallerLinkage_refutes_woken_linked_caller` is.

One de-duplication rode along.  "Does this victim bound an endpoint queue?" was asked by
the notification arm and, in this cut, by the reply arm — of victims in *different*
blocking states, so the discriminating fact is a parameter:
`notQueueBlocked_bounds_no_endpoint_queue` takes the three not-blocked-on-this-endpoint
facts and both boundary conjuncts, and `purgedAndRestored_victim_off_endpoint_boundaries`
is now one application of it.  Writing a second copy under the reply arm would have been
one question with two answers, in the cut whose whole subject is a statement that read as
coverage.

#### 8.12.17 All three cancellation arms carry the bundle — WS-RR RR8.7 (`v0.35.82`)

With the reply arm's keystone, every arm of `cancelIpcBlocking` preserves
`ipcInvariantFull`: the blocked-on-endpoint arm since `v0.34.95`, the notification arm
since `v0.34.96`, and the **reply** arm at `v0.35.82`
(`cancelIpcBlocking_replyArm_preserves_ipcInvariantFull`).  What is still owed is the
*composite* over all five arms lifted to `cancelIpcBlockingOnCore`.

**The reply arm is a four-step composition, which is why it needed a different shape from
its siblings.**  The other two are one whole-store sweep followed by the restore; this one
is the reclaim, the reply-frame splice, the restore and the teardown, and
`cancelIpcBlocking_reply_arm_eq` pins it to exactly that by `rfl`, so a step inserted,
dropped or reordered fails to elaborate rather than quietly escaping the keystone.  No two
steps carry the bundle for the same reason.  The reclaim
(`returnDonationToCancelledCaller_preserves_ipcInvariantFull`) composes the holder abort
with `returnDonatedSchedContext`'s carriage at the *relaxed* donation-owner bundle, the
relaxation point being the victim the pop rebinds.  The splice is three `.reply`
stack-link stores (`spliceThreadReplyFrameOut_preserves_ipcInvariantFull`).  And the
restore and the teardown carry it only **as a pair**, which is §8.12.16.

**Two stated coherence facts, both needed, and neither derivable.**  The keystone takes
`replyFrameHeadHolderDonation` at the victim's reply object — head → binding, which the
pop's own carriage is stated over — and `donatedContextIsOwnerFrameHead` — binding → head,
which the no-donation payoff quantifies over.  A frame head whose context is `.bound` to
its holder satisfies the second and refutes the first; a binding with no frame satisfies
the first vacuously; and `ipcInvariantFull` entails neither, since `donationOwnerValid`
relates a donation to no reply object and `donationChainWellFormed` carries no binding
clause at all.  That the head-driven trigger does not witness the binding is WS-HP HP7's
own reason for keeping `replyFrameHeadHolderDonation` stated when it retired the other
three coherence facts.

**Two things the arm does not take as hypotheses.**  The abort's "not blocked on reply"
premise is *false* of a general holder — a passive server that called onward is waiting on
its own reply — so it is derived inside each of the two arms that abort, from the branch
condition itself; hoisting it would be an unsatisfiable hypothesis rather than a redundant
one, and a Tier 3 negative refuses that shape.  And the reclaim resolves its own holder
from the victim's reply frame, so its queue-coherence obligation
(`abortHolderQueueCoherent`, the endpoint arm's three clauses for that holder) is stated
*under* the resolver rather than of a thread a caller names.

`sweptThreadOffQueueChains` does double duty on this arm.  It is the restore's
queue-coherence fact, as on the notification arm; it is also what rules the victim out as
a queue neighbour of the abort's holder, which is what carries the victim's own TCB across
the reclaim with **only** its binding rewritten
(`returnDonationToCancelledCaller_victim_tcb_rewrite`) — and that one `tcbBindingRewrite`
supplies the blocking state, the reply-object agreement and the queue links the three later
steps each need separately.

### 8.13 Priority Inheritance Protocol
Priority inversion via Call/Reply IPC is mitigated by a deterministic Priority
Inheritance Protocol (PIP). When a client blocks on a server via `Call`, the
server's effective scheduling priority is transiently elevated to match the
highest-priority client transitively waiting on it.

**TCB field**: `pipBoost : Option Priority := none`. When `some p`, the
thread's effective priority is `max(SchedContext.priority, p)`.

**Blocking graph**: `waitersOf` (all direct waiters, read from the
reply-waiter queue), `blockingChain` (transitive upward walk).
Acyclicity is a system-level invariant (`blockingAcyclic`); chain depth is
bounded by `objects.size` (the object count; WS-UC UC2).

**Reply-waiter queues** (since `v0.36.84`, WS-ZA ZA4.6): the threads blocked on
a reply from a server form a queue linked through their TCBs, as seL4 links
endpoint queues.  Each TCB carries four codes (reply-waiter predecessor and
successor, and, as a server, its queue's head and count); call and the receive
of a call link the caller under the server last in the operation, and reply,
the cancellation of a reply wait and timeout unlink it.  `waitersOf` reads the
queue off these links, and the compiled maximum waiter priority walks the codes
with no object scan and no list.  The invariant `replyWaitersConsistent`
(`SeLe4n/Kernel/Scheduler/ReplyWaiters.lean`) states that every server's queue
is a list of distinct threads linked both ways from its head, as long as its
count, whose members are exactly the threads reply-blocked on that server; that
a reply-blocked thread's server is a live thread and not itself; and that a
thread blocked on no server holds no reply-waiter links; it is a conjunct of `ipcReachable`, preserved by every IPC arm the
dispatcher runs.  A thread that still has reply waiters cannot be destroyed
(`revocationRequired`), so a TCB retyped at its id inherits no waiter.
Since `v0.37.0` (WS-ZA ZA6.37) the single-core reference operations link and
unlink waiters as the per-core ones do (`endpointCall` and the receive of a
call link the caller, `endpointReply` and `endpointReplyRecv`'s reply leg
unlink it; the frozen operations do not yet), and the invariant is a conjunct
of `SystemState.kernelRecordsSound` (`SeLe4n/Kernel/KernelRecords/Frame.lean`,
with `teardownWellFormed`, `faultRecordParked` and the physical-address width
bound), which the started boot establishes
(`bootFromPlatformCheckedStartedFor_kernelRecordsSound`) and every committing
entry keeps (`RecordsStage`; `KernelRecords/Entry.lean` and
`syscallDispatchEntryState_recordsStage` in `KernelRecords/SyscallEntry.lean`,
each entry closed on the records as `*_preserves_kernelRecordsSound`), from
`ipcReachable` and the caller's readiness at the dispatch state.  The
dispatcher's traversal covers every arm: the reply-receive keeps the records
over the in-place fault answer and the ordinary reply alike
(`RecordsStage.replyRecvTransferOnCore`).

**Operations**:
- `computeMaxWaiterPriority`: maximum effective priority among direct waiters
- `updatePipBoostOnCore`: single-thread pipBoost recompute + conditional run queue migration on the holder's home core; `updatePipBoost` is its boot-core instance (one body since `v0.35.66`, the TCB write an in-place rewrite under the witnessed lookup)
- `propagatePriorityInheritance`: chain walk applying updatePipBoost at each step
- `revertPriorityInheritance`: structurally identical to propagation (same updatePipBoost)

**Integration points**:
- `endpointCallCrossCoreDispatch`: propagates PIP after Call completes (D4-L;
  the single-core `endpointCallWithDonation` held this integration point until
  `v0.35.192` deleted it as superseded)
- `endpointReplyWithDonation`: reverts PIP after Reply unblocks client (D4-M)
- `endpointReplyRecvOnCore`: reverts PIP from the recorded server for ReplyRecv,
  and hands the receive leg's priority off on a delegated reply (D4-M, WS-OD
  OD3.14; the single-core `endpointReplyRecvWithDonation` held this integration
  point until `v0.36.49` deleted it as an orphan)
- `suspendThread`: reverts PIP before cleanup pipeline (D4-N)
- `timeoutThread`: reverts PIP when timed-out client was in `blockedOnReply` (D4-N)
- `setPriorityOnCore`, `setMCPriorityOnCore` and `schedContextConfigure`'s bound
  priority write: when the thread whose priority changes is reply-blocked, the
  server it waits on holds a boost computed from the old priority, so each ends
  by re-walking the chain from that server (`repropagateFromWaiter`,
  `PriorityInheritance/Propagate.lean`, since `v0.36.58`).  Their lock
  footprints and cross-core write sets name the chain's home cores
  (`waiterChainWriteSet`, read from the pre-state: the priority write moves no
  home core and no blocking edge).  The single-core `setPriorityOp` /
  `setMCPriorityOp` and the frozen twins do not re-walk yet; the CBS plan's
  CB1.9 (`inheritanceConsistent`) closes them.
- API dispatch (Call/Reply/ReplyRecv): PIP propagation/reversion applied inline
  for both enforced (`dispatchWithCapChecked`) and non-enforced (`dispatchWithCap`)
  paths, ensuring consistent behavior regardless of information-flow enforcement

**Composition with SchedContext donation (Z7)**: `effectiveSchedParams`
computes `max(basePrio, pipBoost)`, where `basePrio` is
`SystemState.threadBasePriority` — since `v0.35.133` the thread's **own**
`TCB.priority` at every binding, that being the base's one home.  So PIP provides
the boost whenever the transitive client priority exceeds the server's own band.

Since `v0.35.3` a thread's scheduling parameters split in two, and the split is
`SchedContextBinding`'s own: **reservation-owned** parameters (budget, period,
deadline) come from the SchedContext a thread *runs on* (`scId?` — `.bound` or
`.donated`), while **thread-owned** parameters (base priority, domain) come from
the thread's own TCB fields, mirrored onto the SchedContext it *owns*
(`ownScId?` — `.bound` alone) by the AK2-B propagation convention.

Since `v0.35.133` for the band and `v0.35.136` for the domain, that mirror is
**write-only**: a reservation still configures its bound thread's band and
partition, but no scheduling decision reads either of its fields — every band
read is `tcb.priority` (`resolveEffectivePrioDeadline_fst_eq_boostedPriority`)
and every domain read is `tcb.domain` (`effectiveSchedParams_domain_eq`), both
unconditional — so each parameter has one reading home and no reader can see a
stale mirror.  That closes the `v0.35.98` divergence structurally rather than by
adding a writer: a `seL4_TCB_SetPriority` demotion of a bound thread used to
re-bucket it at the new band while every later wake re-inserted it at the old
one, permanently, because the run queue is keyed by `TCB.boostedPriority` and the
resolver read the reservation's field.

**What that does *not* buy is the invariant, and PR #897's review is where the
distinction gets printed** (`v0.35.136`).  The *writes* are still two, so
`boundThreadPriorityConsistent` and `boundThreadDomainConsistent` are facts about
their writers — `schedContextBind`, `schedContextConfigureBoundPropagate` and
`updatePrioritySource` — and not invariants of the system.
`returnDonatedSchedContext`'s bottom arm installs a `.bound` binding and writes
neither home, so a reservation whose band or domain moved while it was on loan
comes back disagreeing: a `.tcbSetPriority` on the **unbound** donor writes its
TCB alone, and a `schedContextConfigure` of the **donated** reservation writes
`sc.priority` and `sc.domain` alone (its propagation being gated on the donee's
`ownScId?`, which is `none`).  Neither reconciliation is available to the pop —
`tcb.* := sc.*` would undo a demotion or migrate a partition on an IPC reply, and
`sc.* := tcb.*` would retune what a SchedContext capability's holder had just set
and is projection-visible besides — so the closure is to stop storing either
parameter twice, which is WS-CB's (`docs/REGISTERED_DEBT.md` table C).  Nothing
is mis-scheduled by the residue, and the refutation is executed rather than
asserted: `tests/PriorityManagementSuite.lean`'s `pm_od_09`/`pm_od_10`.

A donation
therefore moves budget, period and deadline and **not** priority or domain: a
passive server runs its client's work on the client's reservation, at the
server's own band and in the server's own partition, and rises to the client's
band only through priority inheritance.  That is seL4-MCS's split, where both
parameters are TCB fields (`tcb->tcbPriority`, `tcb->tcbDomain`) and the
scheduling context carries budget and period.

The chain walk (`propagatePipChainCrossCore`, completed on the `.receive` arm at
`v0.34.141`) is therefore the only priority route between a client and the
server it calls.  Before that cut the donated reservation supplied both
thread-owned parameters for the donee, which crossed authority in both
directions: `.tcbSetPriority` on the donee wrote the **client's** reservation,
and `schedContextConfigure` on the client's reservation rewrote the **server's**
own priority and domain — the latter migrating a thread between partitions on a
capability that says nothing about it.  Every reader and writer of a thread-owned
parameter now classifies through `ownScId?`, and each reader is pinned to
`SystemState.threadBasePriority` by theorem.

**Bounded inversion**: Priority inversion is bounded by
`objects.size × WCRT(effectiveSchedParams)` ticks (parametric in WCRT).

### 8.14 Bounded Latency Theorem
The kernel's first machine-checked liveness property: a conditional worst-case
response time (WCRT) bound for the CBS-aware, PIP-enhanced scheduler. This is a
proof-only phase with zero kernel code changes.

**Trace model** (`Kernel/Scheduler/Liveness/TraceModel.lean`): `SchedulerStep`
inductive (9 constructors covering all scheduler transitions), `SchedulerTrace`
(list of step-state pairs), `validTrace` predicate (each step's precondition
holds and postcondition feeds into the next step). Query predicates:
`selectedAt`, `runnableAt`. Counting functions:
`countHigherOrEqualEffectivePriority`, `maxBudgetInBand`, `maxPeriodInBand`.

**Per-mechanism bounds**:
- Timer-tick budget: `timerTickBudget_bound_succeeds` / `timerTickBudget_donated_succeeds` characterize Z4-F2/F3 budget decrement and exhaustion-preemption branches
- Replenishment: `replenishment_within_period` bounds the dead time between budget exhaustion and replenishment by `sc.period`
- Yield/FIFO: the `fifoProgressBound` family (`Liveness/Yield.lean`) proves a thread at position `k` in its priority bucket is selected within `k * max_preemption_interval` ticks
- Domain rotation: `domainRotationTotal_le_bound` proves every domain receives CPU within `D * L_max` ticks

**WCRT theorem** (`Kernel/Scheduler/Liveness/WCRT.lean`): `WCRTHypotheses`
structure encodes the preconditions (thread runnable with budget, domain
membership, higher-priority thread count N, budget bound B, period bound P).
The main theorem `wcrtBound_unfold` / `bounded_scheduling_latency_exists` proves:

> WCRT = D * L_max + N * (B + P)

where D is the domain schedule length, L_max is the maximum domain entry length,
N is the count of higher-or-equal effective priority threads, B is the maximum
budget, and P is the maximum period in the priority band.

**PIP enhancement**: `countHigherOrEqual_mono_threshold` proves that PIP-boosted
threads have fewer higher-priority competitors (monotonicity in threshold).
`pip_enhanced_wcrt_le_base` proves the PIP-enhanced WCRT bound is tighter than
the base bound. This closes the previously parametric WCRT in D4's bounded
inversion theorem.

**Evidence**: 58 surface anchor tests in `tests/LivenessSuite.lean`. Zero
sorry/axiom.

### 8.14.1 WCRT Externalized Hypotheses (AI6 / M-24, M-25)

The WCRT theorem `bounded_scheduling_latency_exists` requires two externalized
hypotheses that encode runtime properties not mechanically derivable from
kernel invariants:

1. **`hDomainActiveRunnable`** (M-25): The domain scheduler eventually
   activates the target domain with the thread still runnable. This depends on
   domain schedule configuration (all domains receiving non-zero time) and
   thread behavior (not entering a permanent block before domain activation).

2. **`hBandProgress`** (M-25): Once the domain is active and the thread is
   runnable, higher-priority thread preemption completes within the CBS budget
   bound `N × (B + P)`. This depends on CBS admission control and the
   `eventuallyExits` hypothesis (below).

**Sub-dependency — `eventuallyExits`** (M-24): `hBandProgress` internally
relies on `eventuallyExits`, which asserts that every higher-priority thread
eventually leaves the run queue. For CBS-bound threads, this should follow
from budget finiteness (`consumeBudget` monotonic decrease). For unbound
threads, this is NOT satisfiable without an external progress assumption
(e.g., all threads eventually block, yield, or complete). Deriving this
from CBS budget finiteness for bound threads is future work.

**Deployment obligation**: These hypotheses are deployment-time validation
requirements. Deployers must verify them for their specific workload and
domain schedule configuration. The kernel provides the mechanism; the
deployment provides the guarantee.

**Source**: WCRT.lean, BandExhaustion.lean.

### 8.14.1.1 RPi5 Canonical Deployment Specialisation
AN5-E discharges the `eventuallyExits` hypothesis substantively for the
canonical Raspberry Pi 5 deployment configuration. The closure is
formalised in `SeLe4n/Kernel/Scheduler/Liveness/RPi5CanonicalConfig.lean`.

**Two-tier WCRT semantics**:

1. **General theorem** (`bounded_scheduling_latency_exists` in
   `Liveness/WCRT.lean`): the WCRT bound `D × L_max + N × (B + P)` is
   proven modulo the externalised `hDomainActiveRunnable` and
   `hBandProgress` hypotheses described in §8.14.1. Applies to any
   deployment platform.

2. **RPi5-canonical specialisation** (`wcrt_bound_rpi5` in
   `Liveness/RPi5CanonicalConfig.lean`): for deployments matching
   `rpi5CanonicalConfig` (54 MHz timer, 10 000-tick CBS period, 256
   priority bands, 16 domains, 1000-tick default time-slice, 750 ‰
   admission utilisation), the `eventuallyExits` sub-hypothesis is
   discharged by `rpi5_canonicalConfig_eventuallyExits`. The theorem
   consumes a `CanonicalDeploymentProgress` witness — a deployment
   obligation that the trace contains an exit event for the thread — and
   composes `eventuallyExits_of_exit_index` to produce the substantive
   `eventuallyExits` conclusion.

**DeploymentSchedulingConfig schema** (`RPi5CanonicalConfig.lean`):

* `timerFrequencyHz : Nat` — hardware timer tick rate (must be positive).
* `cbsPeriodTicks : Nat` — CBS replenishment period in timer ticks (must
  be positive).
* `maxPriorityBands : Nat` — priority-band count (256 on RPi5 per seL4
  MCS).
* `maxDomains : Nat` — domain scheduler capacity (16 on RPi5 per
  `numDomainsVal`).
* `configDefaultTimeSlice : Nat` — default time-slice quantum (must be
  positive).
* `admissibleUtilisation : Nat` — aggregate CBS admission ceiling in
  per-mille. A well-formed config has `admissibleUtilisation ≤ 1000`;
  canonical deployments typically set ≤ 750 to leave headroom for
  kernel / interrupt overhead.

**Runtime canonical check**: `isRPi5CanonicalConfig c` is a decidable
predicate that deployments can invoke at boot time to classify the
deployment into (a) canonical-specialisation mode (uses
`wcrt_bound_rpi5` — the `eventuallyExits` discharge applies
automatically from a progress witness) or (b) general parameterised
mode (uses `bounded_scheduling_latency_exists` — deployer supplies both
externalised hypotheses as before).

**DEF-AK2-K.4 status**: RESOLVED in AN5-E. The general theorem retains
the parameterised `eventuallyExits` form for future non-RPi5 platforms.
The RPi5 canonical deployment (v1.0.0 release target) ships with the
hypothesis discharged via the `CanonicalDeploymentProgress` witness.

**CBS bandwidth witness** (AN5-D / SC-M01): alongside the WCRT closure,
`rpi5_cbs_window_budget_bounded` (and `_concrete`, with the period written as
`10 000`) instantiates `refill_window_bound` for any SchedContext whose period
matches `rpi5CanonicalConfig.cbsPeriodTicks = 10 000`: such a context runs at
most its budget in any window of `10 000` ticks, with no scheduling-discipline
hypothesis left.

**Source**: `Scheduler/Liveness/RPi5CanonicalConfig.lean`; 13 surface
anchors + 5 runtime witnesses in `tests/LivenessSuite.lean`.

### 8.14.2 Boot Invariant Bridge Scope (AI6 / M-07)

`bootToRuntime_invariantBridge_empty` (Boot.lean) proves that the full
`proofLayerInvariantBundle` (every conjunct, `Architecture/Invariant.lean`) holds after booting with an empty
`PlatformConfig`. For non-empty configs (real hardware with IRQ tables,
pre-allocated objects) **the production boot's bundle is unconditional**:
`bootFromPlatformCheckedStartedFor_proofLayerInvariantBundle` proves the
bundle of the state the started boot installs (checked, idle threads stored,
initial threads started, capabilities linked), for every configuration the
checked boot accepts and every duplicate-free core list, and
`bootToRuntime_invariantBridge_installed` carries it to the state the boot
entry installs — the owed writes performed and the ledger drained (WS-SX SX5,
`drainBootPhysicalWrites`) — and adds its freeze.  Since WS-ZA ZA5.4
part 16 the bundle requires every capability-holding slot to be in the
derivation tree (`CapTreeShape`), so only the linked boot carries it: the
idle-boot and unchecked-boot bundle theorems are retired, and the unchecked
boot with them (`bootFromPlatform` is the checked boot's fold stage).  The
linked boot is the instance of one argument, `proofLayerInvariantBundle_of_bootShape`, over a
*boot-shaped* state: every object satisfies `bootObjectShapeOffLinks` (a
boot-safe configured object, the binding's VSpace root read per mapping, or an
enqueued idle TCB, read off its derivation links), the quiescent fields are
their defaults (`bootQuiescentFieldsOffCdt`), the derivation tree is sound
(`bootDerivationTreeSound`: the linked tree, every capability's target of its
kind (`capTargetKindBacked`), every capability-holding slot in
it — the linking walks every configured slot, and every slot holding a
capability is one, `bootFromPlatformCheckedWithIdleThreadsFor_bootSlotsListed`),
the ASID table is consistent with the roots — each install registers its
root's ASID at a key nothing else holds, which `wellFormed`,
`bootVSpaceRootObjIdDistinct` and `bootVSpaceAsidsDistinct` decide — and the
scheduler supplies its run-queue facts (the boot core's queue holds its idle
thread at priority `0`, or nothing).  The RPi5 deployment's instance is
`rpi5DeploymentBootStateAt_invariantBridge v` for every `v ∈ rpi5Variants`,
stated of the state `bootAndInitialiseRPi5OrHalt (rpi5BoundPlatformConfigAt v)`
installs (BP4.4 generalised the single-board
`rpi5DeploymentBootState_invariantBridge`).

Proving it found a gap in the checked boot itself: the runtime CNode check
did not look at slot contents, so a configuration whose CNode held a reply
capability — which can only dangle at boot — or an out-of-range badge was
accepted, and the state it installed violated `replyCapPointsToValidReply`
(now the reply half of `capTargetKindBacked`) and `capabilityBadgesWellFormed`.  `bootSafeCapCheck` now refuses both.

The checked boot path `bootFromPlatformChecked` validates per-object
well-formedness (uniqueness via `wellFormed`) AND structural boot safety
(via `bootSafeObjectCheck`, added in AJ3-C). The `bootSafeObjectCheck`
Bool-valued function verifies empty endpoint queues, idle notifications,
CNode bounds and — since WS-BP BP3.5 — the capabilities a CNode holds
(a valid badge, no reply capability: `bootSafeCapCheck`), clean TCB state,
**boot-safe VSpaceRoot admission** (WS-RC R3 / DEEP-BOOT-01), and
SchedContext well-formedness. The soundness bridge theorem
`bootSafeObjectCheck_sound` proves the Bool check implies **every** conjunct
of `bootSafeObject`; it was `bootSafeObjectCheck_sound_structural` and
partial until BP3.5, which found the CNode arm skipping the two clauses about
slot contents while the invariant bundle read both.

**WS-RC R3 (DEEP-BOOT-01) — Boot VSpaceRoot threading.**  Pre-R3 the
`.vspaceRoot _ => false` arm of `bootSafeObjectCheck` rendered the
proven-W^X-compliant `rpi5BootVSpaceRoot` data structure inert at boot
time.  R3 (with post-landing audit fixes) closes the gap by:

1. Adding `bootSafeVSpaceRootCheck : VSpaceRoot → Bool` (in
   `Platform/RPi5/VSpaceBoot.lean`) and the equivalence theorem
   `bootSafeVSpaceRootCheck_iff` so the four `VSpaceRootWellFormed`
   conjuncts (asid bounded, every mapping W^X compliant, non-empty
   mappings, paddr bounded) are simultaneously available in Bool
   form (for the runtime check) and Prop form (for the structural
   invariant).
2. Rewriting the `.vspaceRoot` arm of `bootSafeObjectCheck` and
   `bootSafeObject` to admit roots passing the boot-safety
   predicate.
3. Adding the `installBootVSpaceRoot` builder operation to
   `Platform/Boot.lean` that composes `Builder.createObject` with an
   `asidTable` insertion so the boot VSpace is resolvable by ASID
   after boot, mirroring the runtime `storeObject` semantics.
4. Adding the `bootVSpaceRoot : Option BootVSpaceRootEntry := none`
   field to `PlatformConfig`, plus four runtime gates
   (`noVSpaceRootsInInitialObjects` — forbade VSpaceRoots in
   `initialObjects` since `Builder.createObject` didn't update
   `asidTable`; retired at WS-BP BP3.2 for `bootVSpaceAsidsDistinct`,
   when every boot install began registering its ASID, §6.2.8; `bootVSpaceRootObjIdDistinct` — forbids ObjId
   collision with `initialObjects`; `bootVSpaceRootObjIdNonSentinel` —
   forbids the `ObjId.sentinel` value (`⟨0⟩` per Prelude.lean
   H-06/WS-E3); `bootVSpaceRootSafe` — requires the boot root passes
   `bootSafeVSpaceRootCheck`) wired into `bootFromPlatformChecked`.
   When the `bootVSpaceRoot` field is `some entry`, the gated boot
   path installs the entry via `installBootVSpaceRoot` between the
   `initialObjects` fold and the interrupts-enable step.
5. Threading `bootVSpaceRoot := some rpi5BootVSpaceRootEntry` into
   the RPi5 `PlatformBinding` instance (and a parallel
   `simBootVSpaceRoot` into the Sim platform instances), so the
   platform binding now carries the canonical boot VSpace from the
   typeclass.

The correctness theorem
`bootFromPlatformChecked_eq_bootFromPlatform` retains its existing
shape with an additional `bootVSpaceRoot = none` precondition; the
sibling `bootFromPlatformChecked_admits_bootVSpace` covers the
`some entry` case.

**Source**: `Platform/Boot.lean`, `Platform/Contract.lean`,
`Platform/RPi5/VSpaceBoot.lean`, `Platform/RPi5/Contract.lean`,
`Platform/Sim/Contract.lean`.

### 8.14.3 MMIO Model Limitations (AI6 / M-10)

The `mmioReadByte` function (RPi5/MmioAdapter.lean) returns `st.machine.memory addr`
(RAM semantics) for device addresses. The sequential model does not capture
volatile register behavior:

- **Status registers**: May change between reads (interrupt pending bits, DMA
  completion flags).
- **FIFO registers**: Return different data on each read (UART RX data).
- **Write-one-to-clear registers**: Side effects not modeled in abstract store.

Proofs must use `MmioSafe` or restrict to non-device addresses to avoid
unsound reasoning. A future hardware-binding workstream (tracked per-ID in
[`docs/dev_history/audits/AUDIT_v0.29.0_DEFERRED.md`](../dev_history/audits/AUDIT_v0.29.0_DEFERRED.md))
must substitute actual MMIO reads via the FFI bridge to Rust HAL
(`mmio.rs`).

**Source**: RPi5/MmioAdapter.lean.

### 8.15 Hardware Integration Roadmap
The v0.28.0 comprehensive audit identified three HIGH findings concerning
orphaned architecture modules, inactive budget-aware scheduling, and an
unwired FFI bridge, deferred at the time to WS-V (since completed). Their
current state: H-03 is closed, H-02 is superseded on the live path, and
H-01 is partially closed (three of seven modules integrated). This section
documents the original activation plans with per-item status.

#### 8.15.1 Architecture Module Integration
Seven architecture modules were implemented and proven but not yet imported
into the main kernel execution path at audit time. Three of the seven have
since been integrated:

1. `ExceptionModel.lean` — ARM64 exception classification and dispatch.
   **Partially integrated at WS-RR RR4 (v0.34.44)**: the syndrome layer this
   module owned — `SynchronousExceptionClass`, `ExceptionContext`,
   `extractExceptionClass`,
   `classifySynchronousException` — moved *down* into the production
   `Architecture/Fault.lean`, which does not import `Kernel/API.lean` and so
   is not in the cycle.  The live hardware path is now
   `@[export lean_classify_synchronous_exception]` +
   `@[export lean_handle_fault]` (`Kernel/FaultEntry.lean`, production).
   The `dispatchException` / `dispatchSynchronousException` *wrappers* remain
   staged, because they still import `Kernel/API.lean` for the SVC arm's
   `syscallEntryChecked`
2. `InterruptDispatch.lean` — GIC-400 acknowledge→handle→EOI sequence
   (still staged)
3. `TimerModel.lean` — Hardware timer binding (54 MHz RPi5) (still staged)
4. `VSpaceARMv8.lean` — ARMv8 page table shadow with refinement proofs
   (test-anchored, not production-imported)
5. `AsidManager.lean` — **retired at v0.37.111**: ASIDs come from seL4's
   two-level pools (`Model/AsidPoolTable.lean`, WS-SX SX53.2)
6. `CacheModel.lean` — D-cache/I-cache coherency model.  **Integrated at
   WS-SM SM7.D (v0.32.94)**: promoted staged → production, with the SMP layer
   `PerCoreCacheModel.lean` above it mounting `SystemState.perCoreICache` and
   contributing `icacheCoherent_perCore` as the 14th
   `proofLayerInvariantBundle` conjunct
7. `PageTable.lean` — ARMv8 4-level page table walk with W^X bridge.
   **Integrated**: imported by the production `Architecture/IpcBufferRead.lean`
   on the live 5-argument syscall decode path

**Activation steps:**
1. Create `Architecture/HardwareIntegration.lean` hub module importing all 7.
2. Wire `ExceptionModel.dispatchException` into the syscall entry path
   (requires resolving the ExceptionModel→API.lean→ExceptionModel import
   cycle via an interface abstraction or mutual import refactoring).
   **Non-SVC half done** at WS-RR RR4 (v0.34.44): the cycle was resolved for
   the classification and fault-delivery half by extraction rather than
   abstraction — `Architecture/Fault.lean` and `IPC/CrossCore/Fault.lean` are
   below `API.lean` in the import order, so `Kernel/FaultEntry.lean` reaches
   the hardware without the wrapper.  What remains is the SVC arm, which is
   already live through `lean_syscall_dispatch_cross_core` (§6.5.5) and would
   only gain uniformity, not reachability, from routing through
   `dispatchException`.
3. Connect `VSpaceARMv8` as RPi5-specific `VSpaceBackend` instance via
   conditional platform selection.
4. ~~Import `AsidManager` into VSpace subsystem for ASID allocation.~~
   **Superseded**: the manager is retired (v0.37.111); ASIDs come from the
   pools of `Model/AsidPoolTable.lean`.
5. Import `TimerModel` into scheduler timer tick path.
6. ~~Import `CacheModel` into Architecture invariant bundle.~~ **DONE** at
   WS-SM SM7.D (v0.32.94): the SMP cache layer `PerCoreCacheModel.lean`
   contributes `icacheCoherent_perCore` as the 14th
   `proofLayerInvariantBundle` conjunct, and `CacheModel` is production.
7. Add `ArchitectureHardwareSuite.lean` test suite for all 7 modules.

**Dependency:** Resolving the import cycle between ExceptionModel and
API.lean is the gating prerequisite before integration of the *wrappers* is
possible.  It is no longer a prerequisite for reaching hardware: WS-RR RR4
demonstrated that the load-bearing content (classification, fault
construction, fault delivery) can be — and now is — production code below
`API.lean`, leaving only the dispatch wrappers above it.

#### 8.15.2 Budget-Aware Scheduler Activation
The CBS budget engine (`SchedContext/Budget.lean`), replenishment queue
(`SchedContext/ReplenishQueue.lean`), and budget-aware scheduler operations
are active on the path hardware calls: the live tick seam is
`@[export lean_per_core_timer_tick]` → `perCoreTimerTickStep` →
`timerTickOnCore` (`Kernel/PerCoreTimerEntry.lean`,
`Scheduler/Operations/PerCoreTimerTick.lean`), which composes the per-core
CBS budget tick `timerTickBudgetOnCore`.  The single-core checked wrappers
that still called the plain variants were deleted at v0.36.197, as was the
single-core `timerTickWithBudget`: nothing called them.

#### 8.15.3 FFI Bridge Wiring
At audit time `FFI.lean` declared 17 `@[extern]` Lean functions mapping to
the Rust HAL (`sele4n-hal/src/ffi.rs`) that no production module imported.
**This finding is closed**: `FFI.lean` now carries 66 `@[extern]`
declarations and is imported by production modules — among them
`Kernel/SyscallDispatchEntry.lean` (the live SVC bridge, `@[export
lean_syscall_dispatch_cross_core]`), `Kernel/Concurrency/Runtime.lean` and
`Kernel/PerCoreTimerEntry.lean`. §6.5.5 documents the live bridge in
detail.

**Original activation steps (both delivered):**
1. ~~Import `FFI.lean` from hardware-specific Architecture modules.~~
   **DONE** — imported by the production dispatch/timer/runtime entry
   modules listed above.
2. ~~Create typeclass-based dispatch that selects FFI-backed
   implementations vs pure-function models based on platform
   configuration.~~ **DONE** — the `PlatformBinding` typeclass +
   platform-selected adapters (§6.5.5).
3. Verify all 17 FFI function signatures still match `sele4n-hal/src/ffi.rs`.

**Dependency:** Requires H-01 (orphaned modules integrated first).

---

## 9. Non-Negotiable Baseline Contracts

Unless a PR explicitly proposes spec-level change control, preserve:

1. deterministic transition semantics (explicit success/failure branches),
2. M3.5 IPC-scheduler handshake coherence semantics and trace anchors,
3. domain-aware scheduling semantics (`schedule` is active-domain-only; no cross-domain fallback),
4. local + composed invariant layering (including `currentThreadInActiveDomain` in the canonical scheduler bundle),
5. theorem discoverability through stable naming,
   - canonical IPC/lifecycle composition surfaces: `coreIpcInvariantBundle`, `ipcSchedulerCouplingInvariantBundle`,
   - canonical trace helper surfaces: `runCapabilityIpcTrace`, `runSchedulerTimingDomainTrace`,
6. fixture-backed executable evidence (`Main.lean` + trace fixture),
7. tiered validation command behavior (`test_fast`/`smoke`/`full`/`nightly`),
8. top-level import hygiene: `SeLe4n/Kernel/API.lean` is the canonical aggregate API surface.
9. syscall capability-checking: `SyscallGate` + `syscallLookupCap` model the seL4 CSpace-lookup + rights-check pattern; production path `syscallEntryChecked` -> `dispatchSyscallChecked` -> `syscallInvokeTyped` -> `dispatchWithCapChecked` (S5-A: deprecated `api*` wrappers removed; the unchecked `syscallEntry` -> `dispatchSyscall` route retired at `v0.37.22`); 3 soundness theorems prove capability requirements; 34 `SyscallId` variants (V2 added `notificationSignal`=14, `notificationWait`=15, `replyRecv`=16; growth through WS-SM SM9's `declassifySignal`=33); `MessageInfo` label is seL4's 52-bit field (bits 12-63).
10. Hash-store equality for `VSpaceRoot` is order-independent (size + fold containment), `CNode` equality compares geometry and slot arrays (since `v0.36.102`), and the migrated state stores (`services`, `irqHandlers`, the derivation tree's child and parent maps until the slot links replaced them at `v0.36.106`; `cdtSlotNode` and `cdtNodeSlot` until the slot became the node at `v0.36.103`, `capabilityRefs` was among them until its retirement at `v0.35.78`) are backed by the verified Robin Hood table (`RHTable`, WS-Q2 — `CNode.slots` via `UniqueSlotMap` since WS-RC R4.A; no closure-chain metadata stores).

---

## 10. Audit Baselines

### 10.1 Active Baselines

| Artifact | Path |
|----------|------|
| Comprehensive audit (v0.30.11) | [`docs/audits/AUDIT_v0.30.11_COMPREHENSIVE.md`](../audits/AUDIT_v0.30.11_COMPREHENSIVE.md) |
| Deep verification (v0.30.11) | [`docs/audits/AUDIT_v0.30.11_DEEP_VERIFICATION.md`](../audits/AUDIT_v0.30.11_DEEP_VERIFICATION.md) |
| Execution baseline (WS-RC) | [`docs/audits/AUDIT_v0.30.11_WORKSTREAM_PLAN.md`](../audits/AUDIT_v0.30.11_WORKSTREAM_PLAN.md) — historical since WS-RC closed at v0.31.2; R6..R14 continue in the WS-SM phase plans |
| Discharge index | [`docs/audits/AUDIT_v0.30.11_DISCHARGE_INDEX.md`](../audits/AUDIT_v0.30.11_DISCHARGE_INDEX.md) |

### 10.2 Prior Baselines (completed)

| Artifact | Path |
|----------|------|
| Codebase audit v1 (v0.12.2) | [`docs/dev_history/audits/AUDIT_CODEBASE_v0.12.2_v1.md`](../dev_history/audits/AUDIT_CODEBASE_v0.12.2_v1.md) |
| Codebase audit v2 (v0.12.2) | [`docs/dev_history/audits/AUDIT_CODEBASE_v0.12.2_v2.md`](../dev_history/audits/AUDIT_CODEBASE_v0.12.2_v2.md) |
| Execution baseline (WS-F) | [`docs/dev_history/audits/AUDIT_v0.12.2_WORKSTREAM_PLAN.md`](../dev_history/audits/AUDIT_v0.12.2_WORKSTREAM_PLAN.md) |
| Findings baseline (v0.11.6) | [`docs/dev_history/audits/AUDIT_CODEBASE_v0.11.6.md`](../dev_history/audits/AUDIT_CODEBASE_v0.11.6.md) |
| Execution baseline (WS-E) | [`docs/dev_history/audits/AUDIT_v0.11.6_WORKSTREAM_PLAN.md`](../dev_history/audits/AUDIT_v0.11.6_WORKSTREAM_PLAN.md) |
| Findings baseline (v0.11.0) | [`docs/dev_history/audits/AUDIT_v0.11.0.md`](../dev_history/audits/AUDIT_v0.11.0.md) |
| Execution baseline (WS-D) | [`docs/dev_history/audits/AUDIT_v0.11.0_WORKSTREAM_PLAN.md`](../dev_history/audits/AUDIT_v0.11.0_WORKSTREAM_PLAN.md) |

### 10.3 Historical Baselines

Prior audits and workstream plans are archived in [`docs/dev_history/audits/`](../dev_history/audits).

---

## 11. Security and Threat Model

Security assumptions and trust boundaries are documented in
[`docs/THREAT_MODEL.md`](../THREAT_MODEL.md).

The hardware-boundary contract policy governing test-only fixture separation and
architecture-assumption interfaces is documented in
[`docs/HARDWARE_BOUNDARY_CONTRACT_POLICY.md`](../HARDWARE_BOUNDARY_CONTRACT_POLICY.md).

### 11.1 Trust Boundaries
The following trust boundaries are documented as part of WS-S Phase S1:

**`ThreadId.toObjId` identity mapping** (`SeLe4n/Prelude.lean`): The conversion
from `ThreadId` to `ObjId` is an unchecked identity mapping. Callers must verify
the returned `ObjId` references a TCB by pattern-matching on `.tcb tcb` after
object store lookup. The checked variant `toObjIdChecked` additionally rejects
the sentinel value (ID 0). See `ThreadId.toObjId_injective` for the injectivity
proof.

**Badge forging via Mint** (`SeLe4n/Kernel/Capability/Operations.lean`): Any
holder of a capability with Mint authority on an endpoint can mint a derived
capability with an arbitrary badge value. This matches seL4 semantics — badge
values are opaque sender identifiers, not cryptographic authenticators.
Authentication relies on the CDT tracking which entity performed the mint.

**`MemoryRegion.wellFormed`** (`SeLe4n/Machine.lean`): Converted from a runtime
`Bool` check to a `Prop` proof obligation in WS-S/S1-B. Callers must provide
evidence that `size > 0 ∧ endAddr ≤ 2^physAddrWidth`. A `Decidable` instance
enables `decide`/`native_decide` and `if`-expressions.

**`AccessRightSet.valid`** (`SeLe4n/Model/Object/Types.lean`): Added in
WS-S/S1-G. The well-formedness predicate `bits < 2^5` ensures no spurious
upper bits exist. `AccessRightSet.ofNat` masks inputs to the valid 5-bit range.

### 11.2 Information Flow and Non-Interference Boundary
The kernel's non-interference (NI) guarantees cover all kernel-primitive
transitions via 35 `NonInterferenceStep` constructors in
`SeLe4n/Kernel/InformationFlow/Invariant/Composition.lean`. These include IPC
(with SchedContext donation and priority inheritance protocol propagation),
scheduling (including domain rotation via `ComposedNonInterferenceStep`),
capability operations, lifecycle, and decode/dispatch paths. The
`dispatchSyscallChecked_preserves_projection` theorem (`API.lean`) bridges
per-operation NI proofs to the full 25-arm syscall dispatch path.

**The service registry is inside the kernel NI projection** (since
`v0.36.146`).  The kernel holds no service orchestration state (no lifecycle,
restart, heartbeat or dependency graph; the graph was removed at `v0.36.145`).
A registration is labelled by the endpoint that serves it: since `v0.36.159`
(WS-ZA ZA5.9) it is that endpoint's record, projected with the endpoint, so the
registry an observer sees is exactly the registrations of the endpoints it may
see (`serviceRegistry_of_projectObjects`, `serviceObservable`), and
`ObservableState` carries no second copy (its `serviceRegistry` component,
`projectServiceRegistry`, `v0.36.146`–`v0.36.158`, is deleted; two low-equivalent
states read one registry, `serviceRegistry_eq_of_projectObjects_eq`).  The three service arms are gated on
the endpoint's label, never on a separate service label.  Since WS-SX SX6.7
each is an invocation of the service-registry capability
(`CapTarget.serviceRegistry`, `Capability.serviceRegistry`, which the boot hands
the root task), and the endpoint is the call's extra capability 0, resolved
with the syscall's own right (`resolveServiceEndpoint`), so no message label
ever selects a registry operation on an endpoint, whose Send and Call are IPC:


* **register** (`registerServiceChecked`): the caller's label must flow to the
  endpoint's (`registrationWriteAdmitted`), otherwise `flowDenied`;
* **revoke** (`revokeServiceChecked`): the same write gate, and the arm removes
  the registration the named endpoint records
  (`revokeServiceByRecordedRegistration`); it reads no message register, so a
  capability to one endpoint cannot revoke another's registration
  (`dispatchWithCapChecked_serviceRevoke_removes_recorded_registration`,
  `dispatchWithCapChecked_serviceRevoke_objectNotFound_of_unrecorded`);
* **query** (`lookupServiceChecked`, staged by `serviceQueryStaged`): the
  endpoint's label must flow to the caller's before the lookup, otherwise
  `flowDenied` (`dispatchWithCapChecked_serviceQuery_refuses_unreadable_endpoint`).

Each arm is proven to preserve the projection and to be non-interfering
(`registerServiceChecked_NI`, `revokeServiceChecked_NI`,
`serviceQueryStaged_NI`), and the query's answer — the `ServiceId` it writes
into the caller's `x0` — is the same refusal or the same word in two
low-equivalent states (`serviceQueryStaged_answer_lowEquivalent`).  The
three are `NonInterferenceStep` constructors, with per-core forms
(`nonInterference_perCore_registerServiceChecked`,
`nonInterference_perCore_revokeServiceChecked`,
`nonInterference_perCore_serviceQueryChecked`).

#### 11.2.1 Service-layer covert channels
Cross-service channels through the registry are closed by the kernel NI
property: an observer sees a registration only when it may see the endpoint
that serves it, a query on an endpoint it may not read is refused before the
lookup, and registering or revoking on an endpoint is refused unless the
caller may write it.  Channels a service opens through its own IPC traffic,
or through the contents of messages it sends, are outside the kernel's model
and are the deployment's to analyse.

The scheduler's observable channels are a separate, accepted gap.  Four
regression tests in `tests/InformationFlowSuite.lean` (`NI-L3/1..4`)
guard the four known observable scheduler channels (current thread,
active domain, time-remaining, schedule index) against silent closure
that would invalidate the NI-L3 acceptance documentation.

See `docs/dev_history/audits/AUDIT_v0.30.6_COMPREHENSIVE.md` §2.5 IF-M01 for the
audit-level classification.

#### 11.2.2 Architecture assumption consumer index
WS-AN Phase AN6-B adds a machine-searchable index
(`archAssumptionConsumer` in `Kernel/Architecture/Assumptions.lean`)
mapping each of the 6 `ArchAssumption` enumeration values (the 6th,
`singleCoreOperation`, added at WS-SM SM0.A) to the fully
qualified `Lean.Name` of its consuming theorem. The mapping is:

| `ArchAssumption` constructor      | Consuming theorem |
|-----------------------------------|-------------------|
| `.deterministicTimerProgress`     | `deterministicTimerProgress_consumed_by_advanceTimer` |
| `.deterministicRegisterContext`   | `deterministicRegisterContext_consumed_by_writeRegister` |
| `.memoryAccessSafety`             | `memoryAccessSafety_consumed_by_readMemory` |
| `.bootObjectTyping`               | `emptyBoot_proofLayerInvariantBundle` |
| `.irqRoutingTotality`             | `SeLe4n.Kernel.Architecture.irqBinding?_notification` |
| `.singleCoreOperation`            | `SeLe4n.Platform.Boot.bootFromPlatform_smp_witness` |

Three complementary guards enforce the index cannot silently drift:

1. `architecture_assumptions_index : ∀ a, ∃ n, archAssumptionConsumer a = n`
   — totality witness (adding a constructor without a mapping entry
   fails elaboration via `cases a`).
2. `archAssumptionConsumer_distinct_6` — the 6 names are pairwise
   distinct (catches the "all map to the same name" shortcut; the
   legacy 5-way `archAssumptionConsumer_distinct` is retained).
3. Compile-time `example` blocks in
   `Kernel/Architecture/Invariant.lean` that resolve consumer theorems
   by Lean-level identifier (not by `Name` literal),
   plus `@` references in `tests/ModelIntegritySuite.lean`.
   If any consumer theorem is renamed or deleted, one of these
   references fails elaboration.

#### 11.2.3 Single-core kernel model witness
WS-AN Phase AN6-F added `bootFromPlatform_singleCore_witness` in
`Kernel/CrossSubsystem.lean`. As anticipated below, the WS-SM SMP
bring-up workstream took **path (a)**: at **SM4.B** (v0.31.12) the
`SchedulerState.current` field flipped from a single `Option ThreadId`
to `Vector (Option ThreadId) Concurrency.numCores` indexed by `CoreId`
(the path-a per-core `Vector` replacement). **WS-SM SM4.E (v0.31.35)**
then **retired** the boot-core-only witness — once `current` was a
per-core `Vector`, the boot-core-only form was structurally too weak to
characterise the per-core map — and replaced it with the per-core
SMP-shape witness `SeLe4n.Platform.Boot.bootFromPlatform_smp_witness`
(`∀ c : CoreId, currentOnCore c = none ∨ = some (idleThreadId c)`), the
new structural anchor for the `singleCoreOperation` `ArchAssumption`
(see §6.8). **WS-SM SM4.G (v0.31.36)** then installed the per-core idle
threads, so the witness's `some` branch is live on the
`bootFromPlatformWithIdleThreads` boot path
(`bootFromPlatformWithIdleThreads_all_cores_have_idle`). The Rust HAL
still enforces the hardware-level boot assumption via
`MPIDR_CORE_ID_MASK = 0x00FFFFFF` and the core-0 wake gate in
`rust/sele4n-hal/src/boot.S` (secondary-core wake-up is staged in the
SM1 HAL but not yet driven from the verified kernel).

The original AN6-F note anticipated exactly this: "any future SMP
extension that adds per-core scheduler state will either (a) change the
`current` field's type (breaking this theorem statement) or (b)
introduce a separate per-core-map field." SM4.B took option (a); SM4.E
retired the now-too-weak witness and SM4.G replaced it with the
substantive per-core form — so the SMP assumption was carried
continuously across the migration (restated, not deleted, at SM4.B; then
retired-with-replacement at SM4.E/SM4.G), never silently dropped.

#### 11.2.4 Per-core observers under SMP
The NI boundary above is stated for a single observer at a security
clearance. Under SMP an observer is a **pair** `(c, L)` of a core and a
clearance (WS-SM SM8.A, `PerCoreObserver` in
`Kernel/InformationFlow/ObservableStatePerCore.lean`): an attacker thread
is bound to a core by `cpuAffinity`, and every cross-core leakage path the
SMP kernel opens — scheduling decisions, cross-core IPC, lock contention —
is a per-core operation. The state such an observer sees is
`ObservableState.onCore ctx c L s`, which at `bootCoreId` is
*definitionally* the single-core `projectState`, so every guarantee above
is the boot-core member of the per-core family.

Three properties bound what the per-core observer can learn.

1. **The observable state's components partition into shared and
   per-core.** Six components (`objects`, `irqSignalLines`,
   `objectIndex`, `domainSchedule`, `memory`, `freeIds`) are
   filtered by the observer's *label* only and are identical from every
   core; six (`runnable`, `current`, `activeDomain`,
   `domainTimeRemaining`, `domainScheduleIndex`, `machineRegs`) are
   restricted to the observer's core. The partition is a **bijection**:
   `ObservableState.ofFragments` reassembles a state from the pair and
   `ofFragments_eta` proves the round trip, so a component added to
   `ObservableState` and registered in neither fragment leaves
   `ofFragments` unable to supply it — the "fails to compile" property is
   a checked fact, not a review convention. `onCore_isProjection_of_globalProjection`
   states the consequence as an exact `iff`: the observer learns the
   global projection's shared fragment paired with its own core's
   per-core fragment, all of it and nothing beyond.

2. **The read set is bounded, and excludes every other core.**
   `onCore_perCore_independence` proves the per-core observable state is a
   function of the six shared state components plus the observer core's
   five scheduler slots and its register bank — nothing else. A write to
   another core's scheduler slot or register bank is therefore invisible,
   as are components outside the read set on *any* core: the CBS
   replenishment queue, the diagnostic timeout log, the SchedContext
   thread index, the machine timer (the deliberate `ObservableState`
   exclusion of §11.2, now restated per core), and the SM7.C per-core TLB
   view.

3. **Visibility is monotone in clearance.** `onCore_label_monotone`
   (and its ∀-core aggregate `onCore_label_monotone_smp`) proves that
   raising the observer's clearance can only widen what it sees, over the
   `ObservableState.visibilityLe` preorder. The two list components are
   compared by `List.Sublist` rather than membership — both filter the
   *same* underlying list, so order is preserved, and a run queue's order
   is its dispatch order. Only `objects` is compared by visibility, because
   a wider clearance may reveal more of an object it can already see: CNode
   slot redaction is the only observer-dependent part of object projection
   (`projectKernelObject_observer_independent_off_cnode`), it is monotone
   (`projectCNode_lookup_monotone`, lifted to the observable-state layer by
   `onCore_objects_cnode_slot_monotone`), and elsewhere the projected value
   is identical (`onCore_objects_label_invariant_off_cnode`).

**Accepted covert channel CC-1 is per core.** The four scheduling
components pass through unfiltered — `onCore_schedulingTransparency`
states them against core `c`'s *raw* scheduler state, so it says what the
observer gets rather than merely that two clearances agree. Under SMP each
core carries its own `activeDomain` / `domainTimeRemaining` /
`domainScheduleIndex`, so the channel documented in §11.2 exists once per
core rather than once per system. The system-wide `domainSchedule` is
shared.

**Two channels registered at SM8.A: CC-6 and CC-7.** The SM7.C per-core
TLB view (`SystemState.perCoreTlb`) and the SM7.D per-core
instruction-cache view (`SystemState.perCoreICache`) are proven outside
the per-core observable read set (`onCore_perCoreTlb`,
`onCore_perCoreICache`; also `onCore_tlbShootdown`,
`onCore_pendingIcacheMaintenance`, `onCore_tlb`), so no model-level flow
exists through them. That is exactly the CC-2 machine-timer situation, and
it gets the same treatment: the exclusion is a statement about the
*model*, while a real observer measures TLB and instruction-cache
residency by timing its own accesses, which a kernel-level projection
cannot deny it. Both are therefore **accepted** channels — one instance
per core, like CC-1 — registered in
[`docs/dev_history/planning/SMP_INFORMATION_FLOW_PLAN.md`](../dev_history/planning/SMP_INFORMATION_FLOW_PLAN.md)
§3.5, with the formal `CovertChannel` treatment scoped to WS-SM SM8.B.8
alongside the lock-contention channel CC-5, and mitigation in the same
class as CC-2's (hardware partitioning; WS-W).

**Decidability is partial, deliberately.** Equality of `ObservableState`
values is not decidable: five components are functions over unbounded
domains; `machineRegs` carries a `RegisterFile`, which since WS-CV CV1.1 is
thirty-five machine words with decidable equality. The `onCore_decidable`
instance therefore decides a strictly weaker *slice* relation, with
`lowEquivalentSliceOnCoreCheckWithRegs` a finer companion that compares the
register banks exactly (`machineRegs_beq_iff`) while the shared components
stay absent. The strictness of both is proved rather than asserted
(`perCoreSlice_erases_register_content`,
`perCoreSlice_erases_shared_content`), so a decided equality can never be
read as observable equality.

#### 11.2.5 Per-core non-interference under SMP
> **v0.33.5 follow-up.**  As first landed, `crossCoreNonInterference` had no
> instantiation at a transition that actually writes a remote core — every
> application had `c' = bootCoreId`, because all thirty-five per-operation lifts
> are single-core.  The companion module `NonInterferenceCrossCore` closes that:
> confinement generalised from one core to a **set** (an endpoint call writes the
> receiver's home core *and* the caller's own), six transitions instantiated over
> write sets computed from the pre-state, on a reusable home-core frame layer.
> The guarantee is strictly stronger than the SM6 per-core results on the
> per-core half: those need the woken thread to be non-observable, this holds for
> a **fully visible** one, because the observing core's slots did not move.
> Labels govern the shared half; core identity governs the per-core half.

> **v0.33.5 review round 4.**  Three live arms were still unaudited — the
> bound-delivery `.signal`, `.receive` rendezvousing with a blocked sender, and
> the composed `.replyRecv` — each of which wakes a thread on a remote home core.
> All three now have a write set, a confinement lemma and a non-interference
> instantiation, taking the cross-core inventory to twenty-one (fourteen live arms) — later rounds
> have taken it to thirty-one transitions and twenty-three live arms, per the current
> `crossCoreNiTheorem_count` / `crossCoreTransitionIsLiveArm_count` (§2's
> machine-checked inventory supersedes narrative figures); the live `.call` arm
> is bounded in its own right; the accepted-covert-channel classification is tied
> to projection theorems through a total, compile-time-validated table; CC-1's
> capacity claim is replaced by the component that is provably bounded together
> with the statement of what is not; and the per-core enforcement boundary now
> audits the cross-core wrappers the live dispatch reaches rather than the
> single-core name table.

SM8.A said what a per-core observer can see; SM8.B proves that transitions
leave it alone.

**`crossCoreNonInterference` (plan Theorem 3.3.1)** — a transition whose
per-core writes stay on core `c'` is invisible to an observer on core
`c ≠ c'` unless it moves the shared, label-filtered half of the view.  The
proof is the SM8.A partition applied twice: the per-core fragment is frozen
by the frame premise `observableSlotsConfinedToCore st st' c'` (every
per-core slot outside core `c'` unchanged, register banks included — under
SM5.I a real obligation, not a structural fact), and the shared fragment by
`sharedViewUnchanged`, which is the plan's "does not mutate any object with
`labelOf o ⊑ L`" together with its "does not signal an observable
notification" (signalling writes the notification's object).

The plan discharges Theorem 3.3.1 from serializability.  That argument is
**not available on the live path**: SM3.C.9 still defers wrapping the
`@[export]` bodies in `withLockSet`, and v0.32.142 serialises kernel entry
with one global ticket lock rather than the per-object fine locks.  The
theorem is therefore proven from the frame premises directly — strictly
weaker assumption, strictly stronger result — and
`crossCoreNonInterference_of_disjoint_lockSet` supplies the plan's argument
as a bridge, so once SM3.C.9 lands it becomes a corollary.

**`nonInterference_perCore`** follows: at `bootCoreId` the per-core view *is*
`projectState`, so the existing single-core `step_preserves_projection`
applies verbatim; elsewhere it is Theorem 3.3.1 at `c' = bootCoreId`.  All
thirty-five `KernelOperation` variants get a lift, and **thirty-one derive
the confinement premise from the operation's own semantics** rather than
assuming it — which discharges, for those operations, the obligation the
SM4.C / SM4.D per-core preservation theorems carry as an `hOtherIdle`
hypothesis.  The four catch-all constructors (`syscallDispatchHigh`,
`endpointCallWithDonationHigh`, `endpointReplyWithReversionHigh`,
`handleInterrupt`) carry no operational hypothesis and genuinely range over
remote-core writes, so they take the premise explicitly;
`perCoreConfinementDerived_count` pins the 31/4 split.

**The per-object `lock` is no longer projected.**  `RwLockState` carries
`writerHeld : Option CoreId`, `readers : List CoreId` and
`waiters : List (CoreId × AccessMode)` — every field a core identity — and
`projectKernelObject` previously passed it through.  An observer able to see
an object would therefore read off which cores were operating on it: the
per-thread *placement* channel WS-SM SM5.B closed by stripping
`TCB.cpuAffinity`, re-opened through a different field and on every object
kind.  The field is now erased structurally on every projected arm, per the
same discipline SM5.B states — not justified by "no live operation sets it
yet".  With the erasure, the SM3 two-phase-locking bracket is
non-interference transparent **unconditionally**
(`withLockSet_preserves_projection`: no hypothesis on the lock set, none on
contention), which is what leaves the lock-contention channel CC-5 a
hardware *timing* channel and nothing more.

**The accepted covert channels are data.**  `acceptedCovertChannelsPerCore`
lists CC-1 … CC-9 as `CovertChannel` records carrying the plan's channel
number, the WS-W mitigation note, the severity, whether the channel is
*model-visible* (carried by the model: `ObservableState`, or for CC-8's audit
trail and CC-9's retype heap admission the caller's own syscall outcome) and
whether SMP gives it one instance per core — five model-visible, four
hardware-only, five per-core,
each split checked rather than asserted, and each entry paired with the
theorem that fixes its status.  `enforcementBoundaryPerCore` was, at this round, the canonical
38-entry boundary plus the one operation SMP adds — the 2PL bracket,
capability-only for the same reason `storeObject` is — at 53 entries, with
`SyscallId` coverage re-checked against the extended list; the SM9 growth
and the PR #887 review round's fault-handler configuration entry have since
taken it to 59 (`enforcementBoundaryPerCore_count`, §2).

**`crossCoreLeakage_bounded`** states the bound as an `↔`: a `c'`-confined
transition freezes core `c`'s per-core fragment outright, so the observer's
view moves *if and only if* the shared fragment moves — six of the thirteen
components carry no cross-core flow at all.

**Per-core declassification audit (WS-SM SM8.C, v0.33.7).**
Declassification is the one path allowed to move information *down* the
lattice, and until this cut the tree gated it without recording it: nothing
constructed a `DeclassificationEvent`, so the audit trail was a type with no
writer.  `declassifyStoreOnCore` is the producer — the same gate, threading an
append-only log, appending exactly one event per authorized downgrade, with the
state effect provably identical to the unaudited gate, so auditing adds a record
and not a transition.  `DeclassificationEvent.originatingCore` is undefaulted
(a default would attribute every event to the boot core) and
`authorizationBasis` is typed, so the kernel can check its own records while an
external consumer reads the same rendered strings as before.
`declassifyStoreFromCore` reads the source domain off the subject the executing
core is running, so an event's subject is a fact about the state rather than a
caller's claim.  The per-core audit views partition the log exactly
(`declassificationAuditLog_partitions_by_core`), and the theorem that decides the
design is `crossCoreChain_not_within_one_view`: a declassification chain that
crosses cores is contained in **no** single core's view, so one log per core —
the natural SMP implementation — would lose the composed downgrade.  Eight
cross-core declassification rules ship as data, each supplying a proof of its own
claim; the substantive ones are laundering (per-hop authorization does not
compose, detectable only from the trail) and that a per-endpoint policy override
can never authorize a downgrade.

The same cut wires the per-endpoint flow policy WS-E5/H-04 specified and nothing
ever read: `LabelingContext.endpointPolicy` is now consulted by the four
endpoint-keyed gates through `endpointFlowGate`, which **conjoins** the global
lattice check with the endpoint's override rather than replacing it — so V6-G's
`endpointPolicyRestricted` is structural (a misconfigured override cannot widen
anything) and unconfigured deployments are unchanged.

**Endpoints and notification waits join only equal labels (`v0.37.37`).**  The
gate's lattice conjunct is the two-way label gate, `twoWayLabelGate a b :=
securityFlowsTo a b && securityFlowsTo b a`, proved equal to label equality
(`twoWayLabelGate_iff_eq`).  `endpointFlowGate` uses it at every endpoint
operation — send, receive, call, reply-receive, fault delivery — and
`notificationFlowGate` at every notification Wait, bound delivery,
bound-notification completion and bind (`bindNotificationChecked`, policy-gated
since this cut).  Each of those operations can enqueue the thread on the object,
or make a later operation's result depend on it, so a one-way gate let a thread
write an object a lower observer sees: a higher waiter on a lower notification
changed a later lower `Signal`'s result, and a lower sender's blocking on a
higher endpoint read back whether a higher receiver waited.  A cross-label
attempt is refused `flowDenied` before any write.  **Cross-label traffic uses
notifications**: `Signal` keeps the one-way gate (`thread ⊑ notification`),
because it never blocks the signaller and returns nothing that depends on a
receiver.  An admitted step therefore needs no hypothesis that the object is
non-observable: it follows from the gate (`notificationObjectHigh_of_admittedThreadHigh`,
`endpointObjectHigh_of_admittedReceiverHigh`), and every queue an admission
builds is label-uniform (`endpointAdmissionUniform`).  `SchedContext_Bind`
follows the same rule (D35): a context binds only a thread or a notification
of its own label (`schedContextBindLabelAdmits`,
`schedContextBindNotificationLabelAdmits`), so no thread holds a context whose
charges and pops a lower domain sees; a Call lend's holder is at or below the
lent context by the endpoint gate (`callLend_holderFlowsToContext`).  The state invariant that
carries that uniformity across every transition is registered debt
(`docs/REGISTERED_DEBT.md`).

**Binding words shown with what they name; the notification lend in two runs
(`v0.37.38`).**  The projection shows a thread's binding words, a context's
thread word and a notification's context word to an observer that sees the
object the word names, and erases them otherwise (`scWordShown`,
`threadWordShown`; D34); a thread's affinity is shown with the thread.  With
equal labels on every binding pair (`bindingLabelsEqual`, D37) a binding word
is shown exactly where its holder is.  The NI theorems that were unconditional
only because the words were erased take the hidden-context hypotheses they
need, and the NI composition takes `bindingLabelsEqual` of each state it
steps from, in the standing per-state slot beside the object-store invariant
(`step_preserves_projection`, `NonInterferenceTrace.cons`,
`nonInterference_perCore`; WS-SX SX18, `v0.37.47`), where the receive steps
read the hidden loan return off it; no step carries it as a premise.
The notification lend, made in two low-equivalent runs, leaves them
low-equivalent for every observer
(`maybeDonateSchedContext_lowEquivalent_pair`), given equal binding
labels in both runs, the woken thread carrying the notification's label, the runs' agreement on the timer (covert channel CC-2),
run queues agreeing with their threads, and each thread carrying its TCB's
label, which every deployment context meets
(`maybeDonateSchedContext_lowEquivalent_pair_deployment`).  Both lends'
label refusals were proved unreachable and are deleted (the Call lend's, WS-SX
SX19, `v0.37.48`; the notification lend's, SX22, `v0.37.51`).  Every booted image has equal binding labels: the
checked boot refuses every configured binding pair and creates none
(`bootFromPlatformCheckedStartedFor_bindingLabelsEqual`, `v0.37.39`), and the
predicate also says a lent binding's owner carries the context's label (the
return to the owner binds the owner).  A step that writes a binding word to a
new value carries it when every new word pairs equal labels (the binding grow,
`bindingLabelsEqual_of_grow`, WS-SX SX13, `v0.37.42`).  A one-slot store of a
thread, notification or context record is read as a stack shrink with a
binding grow, which carries the lenders' labels and equal binding labels
together (`lendingLabelsEqual_of_grow`, SX15 at `v0.37.44`, restated over the
lending labels by SX16), and the summaries that forget the binding words, and
the finalisation's steps, have binding-word siblings (SX15).  Since SX16
(`v0.37.45`) the lenders' frame family carries the binding words: a frame keeps
or clears every binding word (`contextStackLinksShrink`'s `binding` field), and
every pop is a labelled step (`LendersStep`) that reads its recipient's label at
its own pre-state, so every kernel entry carries the pair (`lendingLabelsEqual`)
with no label premise since SX17 (`v0.37.46`): each creating site's label
equation is proved from the gate it checks, on SX11's invariant (`v0.37.40`,
below) that every thread blocked on an endpoint carries the endpoint's label,
which the syscall and fault entries take at their own state beside the
records.  The gate at a Call or receive-take lend checks one side of the
endpoint, and the other side was checked when the waiting thread blocked: the
receive leg dequeues the receiver itself or its send queue's head, which is
blocked on the endpoint (`endpointReceiveDualWithCapsOnCore_dequeued_labelEq`).
SchedContext_Bind reads its label gate.  The Call lend's refusal was unreachable under the
invariant (the caller carries the context's label), and SX19 (`v0.37.48`)
deleted it with the `lend` argument it fed: every Call, fault and receive-take
lend is seL4's.  The notification lend's label check was unreachable
too: the thread the signal wakes carries the notification's label
(`notificationLabelsAgree`, which every entry carries since SX21, below), and
the notification its context's (`bindingLabelsEqual`), so SX22 (`v0.37.51`,
D47) deleted it at its four sites (the signal arm, the declassified signal,
the interrupt delivery and the completed-signal arm of a receive): every
notification lend is seL4's, and the interrupt entry reads no labelling
context.
Since SX20 (`v0.37.49`, D45) the kernel records' view holds every field
coherence reads: a thread's two notification-queue links and a notification's
bound thread, queue head and queue tail (`TcbRecordView`,
`Notification.recordView`).  So every records frame keeps them, and the writes
of those fields (the bind and the unbind, the signal's and the wait's
notification stores, the waiter's link and the head's detach) are core frames
(`RecordsCoreFrame`), which keep the kernel records alone.
Since SX23 (`v0.37.52`, D47) the view also holds what the endpoint queue's
link labels read: a thread's two endpoint-queue links and an endpoint's send
and receive queues' heads and tails (`Endpoint.recordView`), so every records
frame keeps them too, ready for SX24 to carry their labels.  The core view
erases them beside the notification fields, and the writes of the endpoint
queues (the link store, the dual queue's pop, append and removal, the
timeout's removal and the cancel's in-place pop) are endpoint-queue frames
(`RecordsEndpointFrame`): core frames that keep every notification-queue read,
so notification label coherence crosses them with no new proof.
Since SX24 (`v0.37.53`, D46, D47) every entry carries those links' labels
beside the waiters' and the notifications': an endpoint's send and receive
queues end at threads of its label, and a thread's two endpoint-queue links
name threads of its own (`endpointQueueLabelsAgree`, the third part of
`QueueLabelsStage`; label facts only, the queue's shape staying with
`ipcReachable`).  The boot's queues are empty; the append keeps it under the
label equation its two-way gate gives the new member, and every other writer
keeps it under every labelling.  With it the IPC teardown of a hidden victim is
invisible on every arm (`cancelIpcBlocking_preserves_projection_high`): the
endpoint it rewrites carries the victim's label (an end named the victim), the
neighbours it splices carry the victim's label, and the notification it leaves
admitted the victim; so the cross-core cancellation's non-interference
(`cancelIpcBlockingOnCore_cancellation_NI` and its SMP form) takes the carried
labels and no teardown-projection hypothesis.

**What the gate checked is recorded in the state, on both sides (WS-RR RR8.16,
`v0.35.191` and `v0.35.196`; equalities and carried by every entry since WS-SX
SX11, `v0.37.40`).**  `endpointFlowGate` is evaluated at a transition and the
state records no trace of it, so a *later* transition cannot see that it passed.
Two predicates close that.  `blockedSenderLabelsEqual` says every thread blocked
*sending* or *calling* on an endpoint has the endpoint's label, and
`blockedReceiverLabelsEqual` says the same of every thread blocked *receiving*
on one.  They are equalities because each endpoint gate is two-way
(`endpointFlowGate_implies_eq`); the one-way readings `thread ⊑ endpoint` and
`endpoint ⊑ thread` are corollaries (`blockedSenderLabelsEqual.flowsToEndpoint`,
`blockedReceiverLabelsEqual.flowsFromEndpoint`), and their composition is what
makes a *donated* scheduling context's two ends comparable: `label owner ⊑ label
ep ⊑ label holder`.  The pair, `endpointWaitersLabelsEqual`, holds of every
booted state under every labelling, since a booted state blocks no thread
(`bootFromPlatformCheckedStartedFor_endpointWaitersLabelsEqual`), and every
committing entry keeps it (`QueueLabelsStage`, `SeLe4n/Kernel/QueueLabels/`:
the timer, reschedule, FP/SIMD, interrupt, fault, unknown-syscall and syscall
entries).  Every writer of a thread's IPC state is a frame (it keeps every
thread's IPC state; each records' frame is one), a shrink (it writes a state
that waits on no endpoint: the cancellations, the timeouts, the wakes, the
finalisation, the carve's fresh `.ready` thread), or a creator: the checked
send, call and fault delivery, each past its own two-way gate, and the receive
and reply-receive past the gate the dispatch checks before either runs, so each
new waiter has its endpoint's label.  The `.call` arm's donation reads the
receiver's half off the state at the rendezvous, and `queueHeadBlockedConsistent`
— an `ipcInvariantFull` conjunct — is what says *which* thread the receiver is,
the sending gate being evaluated on the invoking thread while the receiving gate
is evaluated on a thread the rendezvous finds on a queue.  `ipcReachableUnder ctx`
is the reachable-state pack under a labelling: `ipcReachable` and the three flow
facts, opt-in, so a consumer that reasons about no flow keeps the unlabelled pack
unchanged.

**A notification's labels are carried too (WS-SX SX21, `v0.37.50`, ruling
D46).**  `notificationLabelsAgree` says every notification's bound thread and
wait-queue ends pass its two-way `notificationFlowGate`, every thread blocked
on a notification passes it, and every thread's notification-queue links name
threads of its own label.  The boot's check implies it
(`notificationLabelsCoherent_agree`, `drainBootPhysicalWrites_notificationLabelsAgree`),
and it is the second half of `QueueLabelsStage`, which every committing entry
keeps.  Each records frame keeps it through the extended view (SX20); the link,
detach, unlink and queue-removal writes keep it because each new link names a
thread of its owner's label; the two creators, the Wait and the bind, add a
member only past the two-way gate their checked arms evaluate
(`QueueLabelsGatedFrame.notificationWaitCrossCoreDispatchChecked`,
`QueueLabelsGatedFrame.tcbBindNotificationArmChecked`).  The boot's check also
asks that a thread blocked on no notification hold no links; that clause is a
queue-shape fact, not carried here (the send stores its receiver `.ready`
without reading it), and is owned beside `ipcReachable` (WS-PK).

**Information flow under fine locks (WS-SM SM8.D, v0.33.9).**
The SM3 two-phase-locking bracket writes a per-object `RwLockState` on every
acquire and every release, so the question the phase answers is what an observer
— and what an integrity policy — can learn from those writes.  The answer to the
first is **nothing**, and it is proven in the form that settles the field rather
than one operation: the observer's view **factors through** lock erasure
(`projectKernelObject_setLock` — overwriting an object's lock with an *arbitrary*
`RwLockState` leaves the projected object literally identical), and
`lockWritesOnly` lifts that to states, with instances for the acquire, the
release, both 2PL folds and the bracket.  It is deliberately not the claim that
the state is unchanged, which is false under fine locks
(`KernelObject.updateLock_not_identity`).  Reader multiplicity is therefore
unobservable (`readerMultiplicity_not_observable`, instantiated at the
*reachable* two-reader state the RwLock spec constructs), and so is writer
exclusion — including to the blocked acquirer itself
(`blockedAcquirer_observes_nothing`), whose observer is the very core sitting in
the wait queue.

What is left of the lock-contention channel is timing, and SM8.D **bounds** it
rather than only registering it: `lockContention_delay_bounded` composes the
RwLock spec's tight wait-depth cap with its admission-step bound to give a
contending core's observation a ceiling of `(numCores − 1) × (maxDelay + 1)`
steps, and `lockContentionChannel_alphabet_bounded` /
`lockContentionChannel_trace_capacity` turn that into a per-acquisition alphabet
and a run capacity — the same construction the scheduling channel CC-1 is costed
by, so the two accepted timing channels are comparable.  The ceiling is
denominated in **lock operations**, not seconds; reading it as elapsed time
needs a per-critical-section bound, which `lockContention_wallClock_bounded`
carries as an explicit hypothesis.  Bounded is not closed:
`lockContentionChannel_two_codes_reachable` exhibits two fair, in-premise
executions in which the *same* contending core reads different codes.  (The
weaker `lockContentionAlphabet_at_least_two` counts the *allocated* alphabet and
is deliberately not the witness — the two codes it counts are precisely the two
an accepted acquisition cannot produce.)

Integrity is proven in **both** directions.  seLe4n's `integrityFlowsTo`
deliberately reverses standard BIBA (the dimension tracks authority delegation,
not data purity), so a result about one order would say nothing about a
deployment configured with the other; SM8.D states the property over an
arbitrary write rule and instantiates it at both, with `writeRules_differ` the
witness that those are two claims.  `lockWrite_carries_no_subject_data` is why
erasing the lock word is an abstraction and not a way of defining the write away:
two objects with wildly different content but the same lock word get the same
lock word out, so nothing the writing subject holds reaches the field.

Finally, the witness for the live path.  `syscallEntryUnderLockSet` is the shape
the deferred `withLockSet` migration installs at the `@[export]` bodies, and its
non-interference statement takes exactly the hypotheses the unbracketed per-core
statement takes — **no hypothesis about the lock set at all**, which is the
result: fine-grained locking is a change of concurrency control, not of the
security argument.  Since WS-LS LS2.1 the bracket runs over the
`LockedSystemState` pair: the entry runs on the kernel half and the growing and
shrinking phases write only the ghost lock table, so the fail-closed statement
concludes that the kernel half is *identical* and the observer's view is
unchanged on every core — the `lockWritesOnly` weakening the word-level bracket
needed is gone.

The bound is **conditional**, and the model says so: it holds under the SM2.C
release-delay (`FairTrace`) assumption, which nothing in the kernel establishes,
and `lockContention_unbounded_without_fairness` exhibits the execution in which
a queued core is never admitted at all.  Its arithmetic likewise separates what
is grounded from what is not — `numCores - 1` is the shipped hardware's real
factor, while the release budget is an explicit placeholder pending tuning, so
the concrete alphabet figure is a property of that symbol rather than of the
kernel.  And the observation the bound is about is keyed to the acquisition that
made it: a core meeting the same lock twice has its second wait reported rather
than swallowed, which is what distinguishes the enqueue-relative admission step
from the execution's first one.

## 12. Licensing and Third-Party Attribution

seLe4n is distributed under the GNU General Public License v3.0 or later
(GPLv3+), as stated in [`LICENSE`](../../LICENSE). Every Lean source file,
Rust source file, and assembly file carries an SPDX-compatible copyright
header identifying the project license.

### 12.1 Runtime TCB composition

The final kernel binary contains **no third-party Rust crates**. Every
crate in the runtime dependency tree (`sele4n-types`, `sele4n-abi`,
`sele4n-sys`, `sele4n-hal`) is `#![no_std]` and authored entirely within
this repository. Hardware access in the HAL uses `core::ptr::read_volatile`
and `core::ptr::write_volatile` directly rather than any third-party MMIO
crate (e.g., the deprecated `mmio` crate or the newer `safe-mmio`). This
keeps the trusted computing base minimal and under unified GPLv3+
governance.

### 12.2 Build-time dependencies

A small number of external crates are required at **build time only** to
assemble the ARM64 boot assembly files (`boot.S`, `vectors.S`, `trap.S`)
via `rust/sele4n-hal/build.rs`:

| Crate             | Version | License              | Role                                                 |
|-------------------|---------|----------------------|------------------------------------------------------|
| `cc`              | 1.2.59  | `MIT OR Apache-2.0`  | Invokes the C toolchain to assemble `*.S` files.     |
| `find-msvc-tools` | 0.1.9   | `MIT OR Apache-2.0`  | Transitive dep of `cc`; inactive on non-Windows.     |
| `shlex`           | 1.3.0   | `MIT OR Apache-2.0`  | Transitive dep of `cc`; POSIX shell-word splitting.  |

Both MIT and Apache-2.0 are GPL-3.0-compatible per the Free Software
Foundation. seLe4n consumes each crate under the MIT option; the verbatim
upstream copyright and permission notices (plus contributor lists for
`shlex`) are reproduced in
[`THIRD_PARTY_LICENSES.md`](../../THIRD_PARTY_LICENSES.md) at the
repository root. Apache-2.0 § 4(d) requires propagation of any upstream
`NOTICE` file; as of the versions listed above, none of the three crates
ships a `NOTICE` file, so no additional text is required by that clause.

When upgrading any of these crates, the PR must re-check the upstream
`LICENSE-MIT` for authorship or copyright changes and re-check for a new
`NOTICE` file. The `scripts/website_link_manifest.txt` file tracks
`THIRD_PARTY_LICENSES.md` as a protected path so the file cannot be
renamed without website-repo coordination.
