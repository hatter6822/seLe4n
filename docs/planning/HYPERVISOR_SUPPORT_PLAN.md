# WS-VZ — Hypervisor support: the kernel side of Odo

> **Workstream**: WS-VZ (the kernel support the Odo virtual machine monitor
> needs). Not WS-HV: the identifier-naming gate derives its families from the
> workstream registry, and an `HV` family would claim the proof hypotheses
> named `hv0` and `hv1` in seven existing modules.
> **Status**: **PLANNED** — registered at `v0.37.77`, docs only. Nothing in
> this plan has landed.
> **Queue**: after WS-FZ, the last workstream in the queue (the owner's
> request, 2026-11-30), so the queue is WS-SX, WS-KI, WS-PK, WS-CK, WS-CB,
> WS-FZ, WS-VZ. Odo's plan suggests opening right after WS-SX instead; the
> owner chose the end of the queue over it on a card (2026-12-01).
> **Baseline**: `v0.37.75` (`e7aa16e`). Every `file:line` below was re-read
> against it.
> **Source**: Odo's WS-VM plan, `docs/planning/ODO_VMM_WORKSTREAM_PLAN.md` in
> `hatter6822/Odo`: its phases VM5–VM9, its kernel rows VM19.2–VM19.4, its
> needs X1, X2, X3 and X6, its facts F1–F4, F7, F8, its decisions and its
> theorems T1 and T2. §7 maps every row here to the Odo row it implements.
> **Rows**: VZ1.1–VZ7.6, 91 rows in seven phases, numbered in the order they
> are implemented. A row consumes only lower-numbered rows; its *Needs* cell
> names those it consumes beyond the row above it. No two rows run in
> parallel, with one stated exception (VZ1.1, §4).
> **Decisions**: D1–D12 are the owner's (2026-11-30) and are not reopened by
> any row. P1–P6 are this plan's choices inside them; each says what an
> overrule would move.
> **Axioms and `sorry`**: none. Hardware behaviour a proof rests on is a
> named field of a platform boundary contract, never an `axiom`.

## 1. The problem

seLe4n has no virtualisation. The Raspberry Pi 5's firmware enters the kernel
at EL2, and the kernel's first act is to leave it (F1). Odo runs unmodified
arm64 guests on seLe4n, and only the kernel can give it a second translation
stage, a virtual CPU, the switch between a guest and a native thread, the
virtual interrupt interface and the delivery of a guest's exits. This
workstream adds exactly that surface, under every standing rule of the
kernel: a kernel entry allocates nothing, every transition is a deterministic
executable function with explicit refusals, Operations and Invariant stay
split, and every invariant joins `proofLayerInvariantBundle` with a
non-interference theorem for every new step.

Everything a guest can talk to at length (the interrupt distributor, device
models, the firmware interface) stays in Odo, in user space, with no more
authority than its capabilities.

## 2. Facts the rows rest on

Each fact is stated once and cited by its number. Where the tree differs from
Odo's plan, the tree is right and the difference is named.

- **F1. The boot leaves EL2.** `.L_enter_el1` (`rust/sele4n-hal/src/boot.S:518-556`)
  masks interrupts, writes `HCR_EL2 := RW` alone (`:524-528`), sets up EL2 for a
  non-virtualised EL1 (`CPTR_EL2 = 0x33FF`, `CNTHCTL_EL2 = 0x3`,
  `CNTVOFF_EL2 = 0`, `MDCR_EL2`) and returns at EL1h, reporting the entry
  level in `x9` (`:461-469`). `build.rs` pins that sequence item for item and
  refuses a write to any EL2 register anywhere else (`scan_el1_entry`,
  `rust/sele4n-hal/build.rs:11695`).
- **F2. The exception model has two levels and no reader.** `ExceptionLevel`
  (`SeLe4n/Kernel/Architecture/ExceptionModel.lean:192`, Odo cites `:190`) is
  `el0 | el1`, and no declaration reads it. Odo's `exceptionLevelFromSpsr` no
  longer exists: only a stale audit note names it
  (`SeLe4n/Kernel/Architecture/InterruptDispatch.lean:442`). What keeps a
  native thread out of EL1 today is a HAL fact with no model counterpart: a
  user resume's saved program status is masked to its condition flags, so the
  `eret` lands at EL0t (`sanitise_user_spsr`, `rust/sele4n-hal/src/trap.rs:373`;
  the model keeps PSTATE out of a handler's reach, `:810`).
- **F3. Objects, locks and the conformance table.** `KernelObject` has ten
  kinds (`SeLe4n/Model/Object/Structures.lean:3826-3839`; the type tags at
  `:3858`). The lock hierarchy is `LockKind`, levels 0–11, `tcb` at 3 and
  `vspaceRoot` at 8 (`SeLe4n/Kernel/Concurrency/Locks/Kind.lean:78-90`). The
  seL4 conformance table records no VCPU capability
  (`SeLe4n/Testing/Sel4ConformanceTable.lean:128`) and records seLe4n's own
  operations as `.modelOnly` rows (`:113`, `:435-440`).
- **F4. The ABI.** Invocation labels are `SyscallId.label?`
  (`SeLe4n/Model/Object/Types.lean:5535`): seL4's generated numbers for
  aarch64 with MCS and SMP and without the hypervisor option, then seLe4n's own
  from 57. The last label today is 66 (`tcbSetAffinity`); Odo says "57 and
  up", which is where seLe4n's own begin, not where the next one goes. The
  Rust mirror is `rust/sele4n-types/src/syscall.rs:266`. Fault tags follow the
  MCS layout: `VMFault` is 6, and 7, 8 and 9 are seL4's `VGICMaintenance`,
  `VCPUFault` and `VPPIEvent` (`SeLe4n/Kernel/Architecture/Fault.lean:341-352`).
- **F5. Translation and memory.** The native walk is four levels from L0
  (`pageTableWalk`, `SeLe4n/Kernel/Architecture/PageTable.lean:456`) over the
  descriptor model at `:125-251`. A frame has one size, a base, `isDevice`
  and its sticky write-or-execute mode (`FrameObject`,
  `SeLe4n/Model/Object/Structures.lean:742-758`, WS-SX SX43). A RAM frame
  maps only cacheable (`frameMappingAdmissible`, `SeLe4n/Kernel/API.lean:4293`);
  a device untyped backs no kernel object (`UntypedObject.isDevice`,
  `SeLe4n/Model/Object/Types.lean:4638`). Mapping records are held to the
  tables by `liveMappingsRecorded` (`SeLe4n/Model/MappingRecords.lean:108`);
  table writes go through the physical-write ledger
  (`SeLe4n/Kernel/Architecture/PhysicalWrite.lean:60`). TLB coherence is
  `tlbConsistent` (`SeLe4n/Kernel/Architecture/TlbModel.lean:70`), carried
  across cores by `tlbShootdownBroadcast` and its ASID form
  (`TlbShootdownProtocol.lean:514`, `:1537`); every TLB operation the HAL
  issues is an `…E1` form (`rust/sele4n-hal/src/tlb.rs:202-374`). ASIDs come
  from seL4's two-level pools (`SeLe4n/Model/AsidPoolTable.lean`; the
  `AsidManager` bump allocator was retired at v0.37.111).
- **F6. Interrupts and time.** The timer's interrupt number is written twice,
  30 in Lean (`timerInterruptId`, `InterruptDispatch.lean:60`) and 30 in the
  HAL (`TIMER_PPI_ID`, `rust/sele4n-hal/src/gic.rs:102`). The GIC driver
  knows the distributor and the CPU interface only (`gic.rs:6-33`). An
  interrupt line's handler capability lives in its node's slot (`irqNodeAddr`,
  `SeLe4n/Model/State.lean:1273`). The counter offset is written 0 at boot
  (`boot.S:534`); the hardware partition plan closes the machine-timer channel
  with a per-domain offset (`HARDWARE_PARTITION_ISOLATION_PLAN.md:49`), and
  with `E2H` and `TGE` both set the offset does not apply to native EL0, so
  that closure is available to guests only.
- **F7. The PSCI conduit.** `select_conduit` picks `smc` or `hvc` from the
  entry level (`rust/sele4n-hal/src/psci.rs:74`, `:248`), and an EL2 entry
  already uses `smc`. The registered row that remains is the **EL1** entry's
  inferred conduit, owned by WS-BP BP8 (`docs/REGISTERED_DEBT.md:158`). Odo's
  VM5.6 would close it; it cannot, because an EL2-resident kernel never takes
  the EL1 path's decision.
- **F8. FP/SIMD.** The lazy switch is `fpAccessOnCore`
  (`SeLe4n/Kernel/Architecture/FpContext.lean:143`), with the HAL's buffers in
  `rust/sele4n-hal/src/fp_context.rs`; at EL1 the trap is `CPACR_EL1`'s, and
  `CPTR_EL2.TFP` is 0 (`boot.S:485-492`).
- **F9. The Lean runtime.** The kernel links Lean compiled to C with a Rust
  runtime that is a module of the HAL crate
  (`rust/sele4n-hal/src/lean_runtime/`). Odo's monitor cores link the same way
  (Odo F8, D2), and need it as a crate (Odo X6).
- **F10. Boundary contracts.** Hardware facts the proofs use are fields of
  `RuntimeBoundaryContract` and `InterruptBoundaryContract`
  (`SeLe4n/Kernel/Architecture/Assumptions.lean:75`, `:86-92`).
- **F11. The bundle and the flow proofs.** `proofLayerInvariantBundle` has 23
  conjuncts (`SeLe4n/Kernel/Architecture/Invariant.lean:214-237`); every step
  is a `NonInterferenceStep` constructor
  (`SeLe4n/Kernel/InformationFlow/Invariant/Composition.lean:36`); the
  enforcement boundary's size is a proved count
  (`SeLe4n/Kernel/InformationFlow/Enforcement/Soundness.lean:501`).
- **F12. Gates.** The heap gate is the exerciser driver
  `heap-allocations-per-syscall` (`scripts/qemu_exerciser_lib.sh:37`), with
  each carve's cell pin in `carve_cells` (`:287`). The QEMU lanes already boot
  `virt` at EL1 and at EL2 (`scripts/test_qemu.sh:305`,
  `scripts/qemu_boot_lib.sh:74`). seLe4n pins rpi5_machine at `88494fd`
  (`scripts/setup_rpi5_machine.sh:39`); Odo's baseline `7128b02` is
  rpi5_machine's head, not seLe4n's pin.
- **F13. User programs.** The eight Tier-4 gates that need a user program
  close with SM10's root task, "a user-level driver program the image links"
  (`docs/REGISTERED_DEBT.md:180`). Nothing loads separately built programs,
  which Odo's X2 needs.
- **F14. The board** (rpi5_machine `docs/hardware/bcm2712.md:15-28`, Odo F4).
  Four Cortex-A76 cores: host extensions, 16-bit VMIDs, 40-bit physical
  addresses, no nested virtualisation, no fine-grained traps. A GIC-400 with
  the virtualisation extensions: maintenance on INTID 25, the EL2 physical
  timer on 26, the EL1 virtual timer on 27, the EL2 virtual timer unconnected.
  The list-register count is `GICH_VTR.ListRegs + 1`, four on a GIC-400.

## 3. Decisions

### 3.1 The owner's (2026-11-30)

Each restates the owner's constraint; a row that cites it is written against
it.

- **D1. Exception level.** The kernel stays at EL2 with the host extensions
  (`HCR_EL2.E2H = 1`). Native threads run at EL0 in the EL2&0 regime with
  `TGE = 1`, keeping today's one-stage translation, ASIDs and W^X rules.
  Guests run in the EL1&0 regime under a second stage. Entered at EL1 (QEMU
  `virt` without virtualisation), the kernel runs as today and refuses to
  create hypervisor objects. The first phase moves the kernel to EL2 and
  changes no behaviour; every existing gate is its regression test.
- **D2. Interface.** seLe4n-native, not seL4's ARM VCPU API, designed whole
  in one early row as types only and not dispatched: every operation, label,
  exit tag and message layout, as Lean definitions `sele4n-abi` mirrors, with
  a table comparing each to seL4's nearest operation and saying why it
  differs. New labels come after seLe4n's last, so no label moves; the
  conformance table records them as seLe4n's own.
- **D3. Guest address space.** A new object kind beside `vspaceRoot`,
  sharing the page-table object and the walk code, with its own stage-2
  descriptor encoding, its own identifiers (VMIDs from a fixed pool, no
  rollover) and its own invariants.
- **D4. W^X.** Native per-frame W^X is unchanged. A guest's second stage may
  map RAM read-write-execute. Guest memory is never executable in a native
  address space, and never mapped in two guest spaces unless a shared-region
  capability says so. Device frames map only with device attributes.
- **D5. Guest physical addresses.** 39 bits: a three-level second stage
  starting at level 1, one root table. 4 KiB pages first; 2 MiB and 1 GiB
  blocks later.
- **D6. Handled in the kernel without the monitor.** Only: saving, restoring
  and delivering the virtual timer, with a per-VCPU counter offset; blocking a
  VCPU that executes `WFI` until a virtual interrupt is deliverable or a
  per-VCPU deadline passes; refilling list registers from a bounded,
  priority-ordered overflow set in the VCPU; the existing lazy FP/SIMD switch.
  Every other exit goes to the monitor, except the SMCCC calls D11 names.
- **D7. Exit message.** One fault message carries the syndrome, the faulting
  guest physical address and the value of the register the syndrome names.
  The reply may set at most that register and advance the program counter by
  zero or one instruction.
- **D8. I/O shortcuts, built up front.** A **doorbell**: a guest space holds a
  fixed-capacity table of guest address ranges, each bound to a notification
  and badge by a capability-checked operation; a guest write to a registered
  range signals the notification and resumes the guest with no exit. A
  **virtual interrupt line capability**: names one VM and one virtual
  interrupt, is minted only by the holder of that VM's VCPUs, and its single
  operation raises or lowers that interrupt and nothing else.
- **D9. Interrupt controller.** GIC-400, list-register count read from
  `GICH_VTR` at boot. Hardware-linked list registers for passthrough
  interrupts. The distributor is emulated in user space.
- **D10. Trap configuration.** The guest values of `HCR_EL2`, `MDCR_EL2`,
  `CPTR_EL2` and `CNTHCTL_EL2` are model constants no operation changes,
  chosen so a guest reaches no debug, performance-monitor,
  implementation-defined or EL2 state. AArch32 guests are refused.
- **D11. Speculation.** Branch-predictor hardening on every switch between
  VCPUs of different domains; the SMCCC architecture-workaround calls answered
  in the kernel.
- **D12. Dependencies.** None added: no crate, no tool.

### 3.2 This plan's choices

Each is made inside the owner's decisions; an overrule moves only the rows it
names.

- **P1. Fault tags after seL4's.** The exit tags are 10 and up. seL4's 7, 8
  and 9 stay reserved with seL4's meaning, so a reader of seL4's tag table is
  never told a different layout under a number seL4 uses. *Moves:* VZ2.2.
- **P2. Each phase joins its invariants to the bundle before its dispatch
  row.** Odo joins them all at VM9.11. A transition that goes live must have
  its invariants in the bundle every kernel entry's theorems already carry,
  so each phase has a bundle row (VZ3.12, VZ4.14, VZ5.12) before it
  dispatches, and VZ6.16 closes the last conjuncts and states T1 and T2.
- **P3. A guest's first instruction runs with its exits.** VCPU binding and
  the resume into a guest go live in VZ5.13, beside the exit entry, not in
  the VCPU phase (Odo VM7.10): a guest that ran before its exits are
  delivered would take an exception the kernel has no answer for. VZ4's gate
  switches VCPU state in and out without running a guest instruction.
- **P4. Guest memory is a frame mode.** "Guest memory" (D4) is a third value
  of the frame's sticky mode beside write and execute (F5): set by the first
  guest mapping, refusing every native executable mapping and every second
  guest space without a shared-region capability, cleared only by a retype.
  *Moves:* VZ3.5, VZ3.6.
- **P5. Lock kinds.** `vcpu` sits after `tcb` and `guestSpace` after
  `vspaceRoot` in `LockKind` (F3); a virtual interrupt line capability names
  no object and takes no lock. The relative order of the existing kinds is
  unchanged. *Moves:* VZ3.2, VZ4.1.
- **P6. Fixed capacities.** A guest space holds 32 doorbells and 64 interrupt
  routes; a VCPU's overflow set holds 32 virtual interrupts. Each is a model
  constant whose bounded-work theorem is stated over the constant; raising one
  is a row of its own. *Moves:* VZ2.1, VZ5.5, VZ6.2, VZ6.11.

## 4. Schedule, dependencies and what it needs from outside

Phases run in order, rows in order within a phase. The one stated exception:
**VZ1.1 may land at any time before the workstream opens**, because Odo's
VM2.3 needs it early and it changes no kernel behaviour; its acceptance is
the kernel image's own pins unchanged.

| Need | From | Consumed by | State at baseline |
|------|------|-------------|-------------------|
| Odo X1: a queue slot and registration | this plan | — | registered here (`docs/REGISTERED_DEBT.md`, `docs/agent_guide/WORKSTREAM_CONTEXT.md`) |
| Odo X2: a root task that starts separately built user programs | SM10 | Odo VM10.8; no HV row | absent (F13); registered as table B debt |
| Odo X3: SMP closure, for guests on more than one core | WS-SM | VZ4.9, VZ6.20 | in flight |
| Odo X6: the Lean runtime as a crate a user program links | VZ1.1 | Odo VM2.3 | a HAL module (F9); registered as table C debt pointing here |
| rpi5_machine's virtualisation fidelity tests (Odo VM4.1–VM4.7) | rpi5_machine | **VZ1.2**, which moves seLe4n's pin (the seLe4n half of Odo VM4.8) | not started |
| Odo's benchmark profile (Odo VM19.1) | Odo | VZ7.1–VZ7.5 | not started |

**Every row's gate runs on `raspi5b` and on `virt` with and without
virtualisation.** On `virt` entered at EL1 the gate checks the refusal: the
retype of a guest space or a VCPU answers `illegalOperation`, and nothing
else changes. Every new kernel entry reads 0 on the heap gate, and every new
carve reads its object's cells on its pin (F12).

## 5. The obligations, and the row that closes each

Each is a named theorem in the row that closes it. A transition goes live
only after the rows that prove it (P2, P3).

| Obligation | Theorem | Row |
|------------|---------|-----|
| VMID uniqueness | `vmidUnique` | VZ3.3 |
| Guest space well-formed; guest memory exclusive (D4, P4); no kernel memory reachable through a guest space | `guestSpaceWellFormed`, `guestMemoryExclusive`, `guestSpaceExcludesKernelMemory` | VZ3.6 |
| Stage-2 descriptor round trip | `stage2Descriptor_roundTrip` | VZ3.1 |
| TLB coherence with VMID-tagged entries; one guest address and one VMID invalidated across cores | `tlbConsistent` restated; `guestAddressShootdown_coherent`, `vmidShootdown_coherent` | VZ3.8, VZ3.9 |
| VCPU, thread and guest space binding symmetry | `vcpuBindingSymmetric` | VZ4.2 |
| Fixed trap configuration | `guestTrapConfigurationFixed` | VZ4.4 |
| No thread resumed at EL2 or in AArch32, under every register write an invocation or a fault reply can make | `noReturnToHypervisorLevel` | VZ4.5, VZ5.4 |
| The world switch restores what a VCPU observes | `worldSwitch_restores` | VZ4.8 |
| A VCPU loaded on at most one core | `vcpuLoadedOnAtMostOneCore` | VZ4.9 |
| The guest step, confined under the stage-2 contract, with its non-interference theorem | `guestStep_confined`, `guestStep_nonInterference` | VZ5.10, VZ5.11 |
| Doorbell lookup bounded by its capacity | `doorbellLookup_bounded` | VZ5.5 |
| List registers well formed; list-register round trip | `listRegistersWellFormed`, `listRegister_roundTrip` | VZ6.2, VZ6.1 |
| Overflow refill bounded by its capacity | `overflowRefill_bounded` | VZ6.2 |
| Virtual timer liveness | `virtualTimer_delivered` | VZ6.5 |
| A blocked VCPU with a deliverable interrupt is runnable | `waitingVcpu_wakes` | VZ6.7 |
| The hardware link between an IRQ node and its list register | `hardwareLinkAgrees` | VZ6.9 |
| The interrupt line capability changes only its own interrupt in its own VM | `interruptLine_confined` | VZ6.12 |
| Every teardown path (delete, revoke, untyped reset, unbind, suspend) leaves no stale mapping record, binding, doorbell or interrupt link | one preservation theorem per path and record | VZ3.7, VZ4.3, VZ5.8, VZ6.10 |
| A non-interference theorem for every new step; VCPU and guest-space state carry their domain's label and are erased by projection for other observers | one `NonInterferenceStep` constructor per step | VZ3.10, VZ3.11, VZ4.12, VZ4.13, VZ5.9, VZ5.11, VZ6.14, VZ6.15 |
| Every hypervisor invariant a conjunct of `proofLayerInvariantBundle`, established by boot, preserved by every step (Odo T1); every step non-interfering (Odo T2) | `hypervisorBundle_preserved`, `hypervisorNonInterference` | VZ6.16 |

## 6. The rows

Columns: **Needs** lists the lower rows a row consumes beyond the one above
it. **Done when** is the acceptance; a theorem it names is stated and proved
in that row. **Size**: **S** a small change, **M** up to about a week. No row
is larger; a row whose first measurement says it is larger is split before
it lands, and the rows after it renumbered.

### VZ1 — The kernel resident at EL2 (no virtualisation)

The kernel moves to EL2 and nothing else changes. No new object, label or
lock.

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VZ1.1 | The Lean runtime (`rust/sele4n-hal/src/lean_runtime/`, F9) becomes a workspace crate the HAL depends on; the allocator and the panic path stay the linking program's, supplied through the crate's interface. Crate name describes what it is (no row ID). May land before the workstream opens (§4) | — | the kernel image's survivor and reach pins are unchanged; the cross-build and heap gates read as before; a host test links the crate without the HAL; `THIRD_PARTY_LICENSES.md` unchanged (no dependency) | M |
| VZ1.2 | Move seLe4n's rpi5_machine pin (`scripts/setup_rpi5_machine.sh:39`) to the commit carrying Odo VM4.1–VM4.7 | Odo VM4.1–VM4.7 | every QEMU lane passes on the new pin | S |
| VZ1.3 | Model: `ExceptionLevel` gains `el2`, and the trap entry classifies the level an exception came from (F2); the boot contract records the entry level and whether the host extensions are present; the stale audit note naming a deleted function (`InterruptDispatch.lean:442`) is rewritten to the new model | VZ1.2 | every theorem over the exception model is restated and proved; the trace fixture is unchanged | M |
| VZ1.4 | Boot: entered at EL2 on a core with the host extensions (`ID_AA64MMFR1_EL1.VH`), stay: `HCR_EL2 = RW, E2H, TGE`; `CPTR_EL2` and `CNTHCTL_EL2` in their host-extension layouts; `VBAR_EL2`, `SCTLR_EL2`; secondaries the same. Entered at EL1, or at EL2 without the extensions, the path is today's. `scan_el1_entry` (F1) pins both sequences and still refuses an EL2 write elsewhere, tested by breaking the relation | VZ1.3 | `raspi5b` and `virt,virtualization=on` report EL2 on all four cores; `virt` at EL1 is unchanged | M |
| VZ1.5 | Vectors and trap decode at EL2: the syndrome classes of native EL0 exceptions under `TGE`; the user-resume status mask (F2) lands at EL0t AArch64 in the EL2&0 regime; each redirected register name the HAL uses is a table row with the register it reaches | VZ1.4 | the table is a HAL constant the cross-build gate checks against the disassembly, failing when a row is broken | M |
| VZ1.6 | The timer's interrupt is a boot fact with one owner, read by the Lean platform binding and the HAL: INTID 26 at EL2, 30 at EL1 (F6). The native EL0 counter offset is recorded as not applied under `E2H`/`TGE` (F6) | VZ1.4 | the timer gates pass at both levels; neither side holds a second copy of the number | S |
| VZ1.7 | Translation in the EL2&0 regime: `TCR_EL2`, `TTBR0_EL2`/`TTBR1_EL2`, `MAIR_EL2`, 16-bit ASIDs, every TLB operation the HAL issues (F5) and the shootdown path re-read and re-pinned | VZ1.4 | the TLB and shootdown gates pass at EL2 | M |
| VZ1.8 | The PSCI conduit becomes a boot fact beside the entry level (VZ1.3), and `select_conduit` (F7) reads it; the EL1 entry's registered row stays WS-BP BP8's | VZ1.3, VZ1.4 | secondaries start by the recorded conduit at both levels | S |
| VZ1.9 | FP/SIMD trapping and the lazy switch at EL2 (`CPTR_EL2.FPEN` in the host layout, F8); the speculation barriers (`csdb`, `sb`, `rust/sele4n-hal/src/barriers.rs:178`, `:198`) re-read at EL2 | VZ1.4 | the FP gates and the FP-free object check pass at both levels | S |
| VZ1.10 | Gates: every QEMU lane with the kernel at EL2 on `raspi5b`, and on `virt` with and without virtualisation; every fixture change carries its rationale | VZ1.5–VZ1.9 | Odo milestone M1; the heap gate reads 0 on every entry at both levels | M |
| VZ1.11 | Documentation: specification (the boot section's EL2 path), claim index, deployment and hardware guides, workstream context, debt register | VZ1.10 | the documentation rules' list is satisfied in the same change | S |

### VZ2 — The interface, designed whole (types only, nothing dispatched)

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VZ2.1 | Every operation as a `SyscallId` constructor with its label (after the last label when the row lands, 66 at baseline, F4), its invoked capability, its required right, its arguments and its extra capabilities; the two object type tags (`guestSpace`, `vcpu`) and the capability target of a virtual interrupt line; the capacities of P6; all mirrored in `sele4n-abi` / `sele4n-types`. The starting design is §6.1 below | VZ1 | the definitions build; `label?` stays injective by `decide`; the Lean and Rust encodings agree by the existing boundary test | M |
| VZ2.2 | Exit and reply messages (D7, P1). One exit layout: syndrome, guest physical address (0 where the exit has none), the value of the register the syndrome names (0 where it names none). Tags: guest-memory exit 10, guest-instruction exit 11, maintenance exit 12, virtual private-interrupt event 13. An `HVC` or `SMC` names no register, so a monitor reads the call's arguments with one register-read batch. The reply: at most the named register's value and a program-counter advance of 0 or 1. Each layout is one definition the model and `sele4n-abi` both read | VZ2.1 | encode and decode round-trip in Lean and in Rust, and agree with each other | M |
| VZ2.3 | The comparison table, each operation and tag against seL4's nearest (`seL4_ARM_VCPU_*`, `seL4_ARM_VSpace`/`Page_Map` on a stage-2 root, `VGICMaintenance`, `VCPUFault`, `VPPIEvent`) with why it differs; the conformance table records every new label as seLe4n's own (F3) and seL4's hypervisor labels stay absent | VZ2.2 | the owner has reviewed the table; the conformance suite passes | S |

#### 6.1 The interface's starting design (VZ2.1 refines it)

| Operation | Invoked on | Extra capabilities | What it does | seL4's nearest |
|-----------|------------|--------------------|--------------|----------------|
| Guest table map / unmap | page table | guest space | installs or removes a stage-2 intermediate table at a guest address | `ARMPageTableMap` on a stage-2 VSpace |
| Guest frame map | frame | guest space | maps a 4 KiB frame at a guest address with stage-2 rights and attributes (D4, P4) | `ARMPageMap` on a stage-2 VSpace |
| Guest unmap | guest space | — | removes the mapping at a guest address | `ARMPageUnmap` |
| Doorbell register / unregister | guest space | notification (send right) | binds or frees a guest address range to a notification and badge (D8) | none |
| Interrupt route set | guest space | VCPU | records the VCPU a virtual interrupt line targets | none (the VGIC is in the kernel's VCPU only) |
| VCPU bind / unbind | VCPU | thread, guest space | binds the three in one step | `ARMVCPUSetTCB` (and the TCB's VSpace) |
| VCPU registers read / write | VCPU | — | a batch named by a mask, validated (VZ4.5) | `ARMVCPUReadReg` / `WriteRegs`, one register each |
| VCPU inject | VCPU | — | places a virtual interrupt (identifier, priority, group) | `ARMVCPUInjectIRQ` (which names a list register) |
| VCPU link interrupt | VCPU | IRQ handler | injects a physical line hardware-linked (D9) | none |
| VCPU deadline set | VCPU | — | the one settable deadline of D6 | none |
| VCPU event acknowledge | VCPU | — | re-arms a virtual private interrupt a monitor asked to see | `ARMVCPUAckVPPI` |
| Interrupt line mint | VCPU | destination slot | mints a line capability for one virtual interrupt of the VCPU's VM (D8) | none |
| Interrupt line set | interrupt line | — | raises or lowers its one interrupt | none |

The exit reply is the ordinary reply of a fault message; it takes no label.

### VZ3 — Guest address spaces

Lock: `guestSpace`, after `vspaceRoot` (P5). A stage-2 intermediate table is
the existing `pageTable` object (D3).

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VZ3.1 | Model: the stage-2 descriptor (`S2AP`, execute-never, `MemAttr`, shareability, access flag; table and page forms), its encoding and decoding beside the native model (F5) | VZ2 | `stage2Descriptor_roundTrip` | M |
| VZ3.2 | Model: the guest space object (D3): its root table (one 4 KiB level-1 table, D5), its VMID as a word, its mapping records, its doorbell and route tables (empty until VZ5, VZ6); the `guestSpace` kind and type tag; its lock kind (P5); its carve size; the walk shared with the native one by taking the start level as an argument | VZ3.1 | the retype model builds one from an untyped; the native walk's theorems hold at start level 0 unchanged | M |
| VZ3.3 | VMIDs: a fixed pool sized from `ID_AA64MMFR1_EL1.VMIDBits` as a boot fact (65,535 usable on the board, F14; 0 reserved for no guest), taken when a guest space is carved and returned when it is retired; an empty pool refuses the carve; no rollover | VZ3.2 | `vmidUnique` | M |
| VZ3.4 | Operations (not dispatched): map and unmap a stage-2 intermediate table, total, refusals in seL4's error terms | VZ3.3 | each is a total function; every refusal is checked before the first write | M |
| VZ3.5 | Operations (not dispatched): map and unmap a 4 KiB frame at a guest address with `guestMappingAdmissible`: RAM maps Normal write-back with any of read, write, execute; a device frame only with device attributes and never executable (D4); the frame's mode becomes guest memory (P4), and a frame in any other mode is refused | VZ3.4 | each is total; the native `frameMappingAdmissible` refuses an executable mapping of guest memory | M |
| VZ3.6 | Invariants with their preservation by VZ3.4–VZ3.5: `guestSpaceWellFormed`, `guestMemoryExclusive` (D4, P4), `guestSpaceExcludesKernelMemory`; `liveMappingsRecorded` extended to stage-2 records | VZ3.5 | each invariant has a preservation theorem for every operation that can touch it | M |
| VZ3.7 | Teardown: delete and revoke of a guest space, a stage-2 table and a frame, and an untyped reset over any of them, leave no stale stage-2 mapping record and return the VMID | VZ3.6 | one preservation theorem per path | M |
| VZ3.8 | TLB model: entries tagged by VMID; `tlbConsistent` restated over native and stage-2 entries; invalidation of one guest address and of one VMID on one core | VZ3.7 | the TLB coherence theorems hold with the new entries | M |
| VZ3.9 | Cross-core invalidation of one guest address and one VMID through `tlbShootdownBroadcast` (F5) | VZ3.8 | `guestAddressShootdown_coherent`, `vmidShootdown_coherent`; the per-core TLB invariants hold | M |
| VZ3.10 | Information flow: a guest space and its tables carry their domain's label and are erased by projection for other observers; non-interference for the table map and unmap | VZ3.7 | one `NonInterferenceStep` constructor per operation, each proved | M |
| VZ3.11 | Non-interference for the frame map and unmap and for each teardown path of VZ3.7 | VZ3.10 | one constructor per step, each proved | M |
| VZ3.12 | The bundle (P2): VZ3.6's invariants and `vmidUnique` become conjuncts of `proofLayerInvariantBundle`, established by boot (no guest space exists) and framed by every existing kernel step | VZ3.9, VZ3.11 | the bundle's count pins move with rationale; `test_full.sh` passes | M |
| VZ3.13 | Decode and dispatch go live: the retype accepts `guestSpace` (refused at an EL1 entry, D1); the labels of VZ3.4–VZ3.5; conformance rows; enforcement-boundary pins | VZ3.12 | the negative-state suite refuses every inadmissible mapping and the EL1 retype; the enforcement-boundary count moves with rationale | M |
| VZ3.14 | HAL: `VTCR_EL2` for D5 (`T0SZ = 25`, start level 1, 4 KiB granule, 40-bit output, 16-bit VMID); stage-2 table writes through the physical-write ledger; the invalidation sequences of VZ3.8–VZ3.9 | VZ3.13 | the cross-build gate passes; the sequences match the model's by a derived check | M |
| VZ3.15 | QEMU gate: an exerciser builds a guest space, maps tables and frames, reads the translations back with the processor's address-translation instruction, and deletes it | VZ3.14 | passes on `raspi5b` and `virt` (EL2); refused on `virt` at EL1; the heap gate reads 0 on every new entry; the carve reads its object's cells | M |
| VZ3.16 | `sele4n-sys` wrappers with typed handles; specification, claim index, workstream context | VZ3.15 | host and cross tests pass; the documentation rules' list is satisfied | S |

### VZ4 — The VCPU and the world switch

Lock: `vcpu`, after `tcb` (P5). A VCPU is held by value: every field is a
word or a fixed array of words.

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VZ4.1 | Model: the VCPU object: the guest's EL1 system registers as an enumerated type (`SCTLR`, `TTBR0`, `TTBR1`, `TCR`, `MAIR`, `AMAIR`, `CONTEXTIDR`, `VBAR`, `ESR`, `FAR`, `AFSR0`, `AFSR1`, `PAR`, `SPSR`, `ELR`, `SP_EL1`, `TPIDR_EL1`, `CNTKCTL`, `CPACR`), the virtual processor identity (`VMPIDR`), the bound thread and guest space as code words; the `vcpu` kind, type tag, lock kind and carve size | VZ3 | the retype model builds one; reading a field builds no heap cell (checked on the compiled form) | M |
| VZ4.2 | Binding: a VCPU binds to one thread and one guest space in one operation; unbinding; both not dispatched | VZ4.1 | `vcpuBindingSymmetric`, preserved by bind and unbind | M |
| VZ4.3 | Teardown: delete of the VCPU, its thread or its guest space; suspend; revoke; untyped reset; each leaves no stale binding | VZ4.2 | one preservation theorem per path | M |
| VZ4.4 | The fixed trap configuration (D10) as model constants, each bit's reason beside it: `HCR_EL2` = `VM`, `SWIO`, `FMO`, `IMO`, `AMO`, `FB`, `BSU` inner-shareable, `TSC`, `TWI`, `TIDCP`, `TID3`, `TACR`, `TSW`, `TLOR`, `RW` (AArch64 only) and `E2H` set, `TGE` clear; `MDCR_EL2` = `TDE`, `TDA`, `TDOSA`, `TDRA`, `TPM`, `TPMCR`, `HPMN = 0`; `CPTR_EL2` = `TTA`, `TAM`, FP per the lazy switch; `CNTHCTL_EL2` = the guest's physical timer and counter trapped. Each bit is held to rpi5_machine's per-bit test (Odo VM4.6) | VZ4.1 | `guestTrapConfigurationFixed`: no operation changes them | M |
| VZ4.5 | Where a thread may return: a native thread at EL0t; a thread with a bound VCPU at EL1h, EL1t or EL0t; never EL2, never AArch32. The status mask the HAL applies today (F2) becomes the model's | VZ4.2 | `noReturnToHypervisorLevel` preserved by every register write an existing invocation can make | M |
| VZ4.6 | VCPU registers read and write in batches named by a mask, validated under VZ4.5 (not dispatched) | VZ4.5 | each is total; a write that would break VZ4.5 is refused | M |
| VZ4.7 | The world switch in the model: which VCPU each core's hardware holds; save and load | VZ4.4, VZ4.6 | save then load is the identity on every field | M |
| VZ4.8 | The lazy case: a VCPU stays loaded across a native kernel path and a switch to a native thread with no VCPU | VZ4.7 | `worldSwitch_restores`: what a VCPU observes after being switched out and in is what it had | M |
| VZ4.9 | Migration: a VCPU's thread is an ordinary thread with a scheduling context; an affinity change saves the VCPU first | VZ4.8 | `vcpuLoadedOnAtMostOneCore` | M |
| VZ4.10 | The per-core invariant suite extended over loaded VCPU state | VZ4.9 | the per-core preservation theorems hold | M |
| VZ4.11 | FP/SIMD: a guest uses its thread's FP context and the existing lazy switch (F8); no second mechanism | VZ4.10 | the FP theorems hold unchanged; no new FP state exists | S |
| VZ4.12 | Information flow: VCPU state carries its thread's label and is erased by projection for other observers; non-interference for bind, unbind and each teardown path | VZ4.3, VZ4.10 | one constructor per step, each proved | M |
| VZ4.13 | Non-interference for the register read and write and for the switch | VZ4.12 | one constructor per step, each proved | M |
| VZ4.14 | The bundle (P2): `vcpuBindingSymmetric`, `vcpuLoadedOnAtMostOneCore`, `guestTrapConfigurationFixed`, `noReturnToHypervisorLevel` become conjuncts, established by boot and framed by every existing step | VZ4.13 | the bundle's count pins move with rationale; `test_full.sh` passes | M |
| VZ4.15 | Decode and dispatch go live for the VCPU retype (refused at an EL1 entry) and the register batches; binding stays undispatched until VZ5.13 (P3) | VZ4.14 | the negative-state suite covers every refusal | M |
| VZ4.16 | HAL: the switch (the guest's EL1 registers through their `_EL12` names, `VMPIDR_EL2`, `VTTBR_EL2`), checking VZ4.5 before every return; no guest instruction runs yet | VZ4.15 | the cross-build and FP-free gates pass | M |
| VZ4.17 | QEMU gate: an exerciser loads a VCPU's state on each core, switches it out and in, migrates it, and reads it back | VZ4.16 | passes on `raspi5b` and `virt` (EL2); the heap gate reads 0 on a switch in each direction; the carve reads its cells | M |
| VZ4.18 | `sele4n-sys` wrappers; documentation | VZ4.17 | host and cross tests pass; the documentation rules' list is satisfied | S |

### VZ5 — Guest exits, the reply, the doorbell and the guest step

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VZ5.1 | Model: the classification of an exception taken from a guest, total over every `ESR_EL2` exception class, with one arm for what the kernel does not recognise carrying the raw syndrome | VZ4 | `guestExitClass_total` | M |
| VZ5.2 | A stage-2 abort as a guest-memory exit (VZ2.2): the guest physical address from `HPFAR_EL2` and the fault address's page offset; the named register's value when the syndrome is valid | VZ5.1 | the layout is VZ2.2's one definition | M |
| VZ5.3 | A trapped instruction (system register access, `HVC`, `SMC` other than the calls of VZ6.13, the unrecognised arm) as a guest-instruction exit | VZ5.1 | as VZ5.2 | M |
| VZ5.4 | The reply: at most the register the pending exit's own syndrome names, never one the reply names, and a program-counter advance of 0 or 1 instruction | VZ5.2, VZ5.3 | `exitReply_writesOnlyNamedRegister`; `noReturnToHypervisorLevel` preserved by the reply | M |
| VZ5.5 | The doorbell table (D8, P6): register and unregister, each capability-checked (the notification's send right; a range overlapping a mapped page or another entry is refused); the lookup | VZ5.1 | `doorbellLookup_bounded`: the lookup's steps are bounded by the capacity; each refusal is checked before the first write | M |
| VZ5.6 | Doorbell delivery: a guest write abort inside a registered range signals the entry's notification with its badge, advances the guest one instruction and resumes it, with no exit; a read, or a write the flow policy refuses for that pair of domains, is an ordinary guest-memory exit | VZ5.5 | the delivery is the existing signal (`notificationSignal`, `SeLe4n/Kernel/IPC/Operations/Endpoint.lean:10376`) composed with the advance | M |
| VZ5.7 | Preservation of the bundle by exit delivery and reply, reusing the fault IPC theorems, all in place | VZ5.4 | the theorems; the state-hold and allocation gates pass on the compiled forms | M |
| VZ5.8 | Preservation by doorbell registration, unregistration and delivery; teardown: deleting the guest space or the notification, or revoking the capability a doorbell was registered with, leaves no stale entry | VZ5.6, VZ5.7 | one preservation theorem per operation and path | M |
| VZ5.9 | Non-interference for exit delivery, reply and the doorbell: a doorbell is a signal from the guest's domain to the notification's, admitted only where the flow policy permits it | VZ5.8 | one constructor per step, each proved | M |
| VZ5.10 | The guest step in the model: a guest running between two exits is an adapter step that changes only memory its guest space maps writable and its own VCPU, under a named stage-2 contract field of the platform binding beside `RuntimeBoundaryContract` (F10) | VZ5.1 | `guestStep_confined` | M |
| VZ5.11 | The guest step's non-interference theorem | VZ5.10 | `guestStep_nonInterference` | M |
| VZ5.12 | The bundle (P2): the pending-exit record's well-formedness and the doorbell table's (`doorbellEntriesUnmapped`, `doorbellNotificationsLive`) become conjuncts, established by boot and framed by every existing step | VZ5.9, VZ5.11 | the bundle's count pins move with rationale; `test_full.sh` passes | M |
| VZ5.13 | Decode and dispatch go live: VCPU bind and unbind (P3), the doorbell operations, and the exit reply; the fault entry in Lean is extended for an exception taken from a guest | VZ5.12 | the negative-state suite covers every refusal | M |
| VZ5.14 | HAL: entry to a guest (`HCR_EL2` to the guest value, `TGE` cleared, `VTTBR_EL2`, `eret` to EL1) and back; the exception vector tells a guest exception from a native one by the state the core has loaded; the doorbell in place | VZ5.13 | the cross-build gate passes | M |
| VZ5.15 | QEMU gate: an exerciser guest issues `HVC` and touches an unmapped address; an exerciser handler receives each exit and replies, and the guest observes the reply; a guest write to a doorbell wakes a waiting thread without the handler running | VZ5.14 | Odo milestone M2 on `raspi5b` and `virt` (EL2); the heap gate reads 0 on every new entry | M |
| VZ5.16 | `sele4n-sys` types for exits and replies; conformance rows; documentation | VZ5.15 | host and cross tests pass; the documentation rules' list is satisfied | S |

### VZ6 — Virtual interrupts and time, the line capability, speculation, closure

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VZ6.1 | Model: the virtual interface state in the VCPU (list registers, their count a boot fact read from `GICH_VTR`, F14; priority mask; active priorities) and the list-register encoding (virtual and physical identifier, priority, state, group, hardware bit) | VZ5 | `listRegister_roundTrip` | M |
| VZ6.2 | The overflow set (D6, P6): bounded, ordered by priority, refilled into free list registers on entry; injection past capacity is an explicit refusal | VZ6.1 | `listRegistersWellFormed` (no virtual interrupt present twice across the registers and the set); `overflowRefill_bounded` | M |
| VZ6.3 | Injection (identifier, priority, group) with explicit refusals; into a VCPU loaded on another core through the existing cross-core seam | VZ6.2 | `listRegistersWellFormed` preserved; the cross-core case delivers before the target next enters its guest | M |
| VZ6.4 | The maintenance interrupt (INTID 25) as an exit to the VCPU's handler only for the conditions the refill cannot serve, enumerated in the row (an end of interrupt on an entry the monitor asked to be told of) | VZ6.3 | each condition is listed; each has a negative test | M |
| VZ6.5 | The virtual timer: control, compare value and counter offset are VCPU state switched with it; its interrupt (INTID 27) is delivered to the loaded VCPU in the kernel (D6) | VZ6.3 | `virtualTimer_delivered`: an enabled, unmasked timer whose deadline passed has its interrupt pending | M |
| VZ6.6 | The virtual private-interrupt event exit (VZ2.2) for a private interrupt the monitor asked to see, and its acknowledgement | VZ6.5 | the event is delivered once until acknowledged | S |
| VZ6.7 | `WFI`: a guest that waits is blocked in the kernel until a virtual interrupt is deliverable or its deadline passes | VZ6.5 | `waitingVcpu_wakes`: a blocked VCPU with a deliverable interrupt is runnable | M |
| VZ6.8 | The per-VCPU deadline: one settable deadline serves the virtual timer and a monitor's emulated timer, held in the existing timeout machinery; the core's idle counter advances while a guest waits | VZ6.7 | the deadline wakes the VCPU at the computed tick; the idle counter's theorem holds | M |
| VZ6.9 | Hardware-linked interrupts (D9): a physical line whose handler capability the monitor holds is injected linked, so the guest's completion deactivates it without a trap; the deactivation is a named field of the interrupt boundary contract (F10) | VZ6.3 | `hardwareLinkAgrees`: the IRQ node (F6) and the list register name each other | M |
| VZ6.10 | Unlinking on every teardown path: VCPU delete, unbind and suspend; handler clear and delete; revoke; untyped reset | VZ6.9 | one preservation theorem per path | M |
| VZ6.11 | The virtual interrupt line capability (D8): its capability target (a guest space and one virtual interrupt), the route table (P6) and its set operation, and the mint, invoked only on a VCPU of that guest space; route entries and line capabilities torn down with the VCPU and the guest space | VZ6.3 | the mint is refused for any other guest space; one teardown theorem per path | M |
| VZ6.12 | The line's single operation: raise or lower its interrupt on the routed VCPU | VZ6.11 | `interruptLine_confined`: it changes only the pending state of its own interrupt in its own VM | M |
| VZ6.13 | Speculation (D11): the SMCCC version, feature and architecture-workaround calls answered in the kernel, from the board's `ID_AA64PFR0_EL1.CSV2` and the firmware's own answers recorded at boot; branch-predictor hardening on a switch between VCPUs of different domains | VZ6.12 | a guest's discovery call reports them; the hardening sequence is on the path the model marks | M |
| VZ6.14 | Non-interference for injection, refill, the maintenance exit and the line capability | VZ6.13 | one constructor per step, each proved | M |
| VZ6.15 | Non-interference for the timer, the event exit, `WFI`, the deadline and the hardware link. The per-VCPU counter offset gives each domain's guests their own virtual time, the closure of the machine-timer channel for guests (F6); the covert-channel registry is updated | VZ6.14 | one constructor per step, each proved | M |
| VZ6.16 | Closure (P2): the virtual interface, timer, link and route invariants become conjuncts; every hypervisor invariant is established by boot and preserved by every step; Odo's T1 and T2 stated as named theorems | VZ6.15 | `hypervisorBundle_preserved`, `hypervisorNonInterference`; the bundle's count pins move with rationale; `test_full.sh` passes | M |
| VZ6.17 | Decode and dispatch go live for VZ6.3–VZ6.13 | VZ6.16 | the negative-state suite covers every refusal | M |
| VZ6.18 | HAL: the virtual interface driver (`GICH_*` at the device tree's addresses, list registers, maintenance interrupt) | VZ6.17 | the cross-build gate passes | M |
| VZ6.19 | HAL: the virtual timer and its offset, `WFI` blocking, the hardening sequence | VZ6.18 | the cross-build and FP-free gates pass | M |
| VZ6.20 | QEMU gates: injection, the timer, an idle guest, VCPUs on four cores; rpi5_machine's interrupt and timer tests run as guests | VZ6.19 | every gate passes on `raspi5b` and `virt` (EL2); the heap gate reads 0 on every new entry | M |
| VZ6.21 | `sele4n-sys` wrappers; README and specification describe the hypervisor surface; claim index, deployment guide | VZ6.20 | the documentation rules' list is satisfied | S |

### VZ7 — Performance (after Odo's benchmark profile, Odo VM19.1)

Each row names the measurement that justifies it; none starts on a guess.

| Row | Work | Needs | Done when | Size |
|-----|------|-------|-----------|------|
| VZ7.1 | 2 MiB stage-2 blocks: a frame size field (frames have one size today, F5) and its carve, the block descriptor form, admissibility, preservation, TLB and non-interference | VZ6, Odo VM19.1 | `stage2Descriptor_roundTrip` over the block form; the VZ3 invariants hold over blocks | M |
| VZ7.2 | 2 MiB blocks go live: dispatch, HAL, QEMU gate | VZ7.1 | stage-2 TLB misses under the memory benchmark fall to budget; the heap gate reads 0 | M |
| VZ7.3 | 1 GiB stage-2 blocks, the same in one row on VZ7.1's model | VZ7.2 | as VZ7.1 and VZ7.2 | M |
| VZ7.4 | The world switch trimmed to what the profile shows is hot, each trim with its `worldSwitch_restores` proof | Odo VM19.1 | the switch meets its budget; the heap gate reads 0 | M |
| VZ7.5 | Exit delivery and reply on the composed in-place path end to end | Odo VM19.1 | one exit round trip meets its instruction budget | M |
| VZ7.6 | Closure: the plan's status flips to closed; every open row is closed or re-homed; the plan moves to `docs/dev_history/planning/` | VZ7.5 | the registers name no open WS-VZ row without a new owner | S |

## 7. The rows beside Odo's

Every HV row appears once. Read left to right to find where an Odo row
lands; read the right column to find what an HV row implements.

| Odo row | HV rows | Odo row | HV rows |
|---------|---------|---------|---------|
| X6 (for VM2.3) | VZ1.1 | VM7.6 | VZ4.7, VZ4.8 |
| VM4.8, seLe4n's pin | VZ1.2 | VM7.7 | VZ4.9, VZ4.10 |
| VM5.1 | VZ1.3 | VM7.8 | VZ4.11 |
| VM5.2 | VZ1.4 | VM7.9 | VZ4.12, VZ4.13 |
| VM5.3 | VZ1.5 | VM7.10 | VZ4.15, VZ4.16, VZ4.17 |
| VM5.4 | VZ1.6 | — (the phase's wrappers and documentation) | VZ4.18 |
| VM5.5 | VZ1.7 | VM8.1 | VZ5.1 |
| VM5.6 | VZ1.8 | VM8.2 | VZ5.2 |
| VM5.7 | VZ1.9 | VM8.3 | VZ5.3 |
| VM5.8 | VZ1.10 | VM8.4 | VZ5.4 |
| VM5.9 | VZ1.11 | VM8.5 | VZ5.5, VZ5.6 |
| VM5.10 | VZ2.1, VZ2.2, VZ2.3 | VM8.6 | VZ5.7, VZ5.8, VZ5.9 |
| VM6.1 | VZ3.1 | VM8.7 | VZ5.10, VZ5.11 |
| VM6.2 | VZ3.2 | VM8.8 | VZ5.13, VZ5.14 |
| VM6.3 | VZ3.3 | VM8.9 | VZ5.15 |
| VM6.4 | VZ3.4, VZ3.5 | VM8.10 | VZ5.16 |
| VM6.5 | VZ3.6, VZ3.7 | VM9.1 | VZ6.1 |
| VM6.6 | VZ3.8, VZ3.9 | VM9.2 | VZ6.3 |
| VM6.7 | VZ3.10, VZ3.11 | VM9.3 | VZ6.2 |
| VM6.8 | VZ3.13, VZ3.16 | VM9.4 | VZ6.4 |
| VM6.9 | VZ3.14 | VM9.5 | VZ6.5, VZ6.6 |
| VM6.10 | VZ3.15 | VM9.6 | VZ6.7, VZ6.8 |
| VM7.1 | VZ4.1 | VM9.7 | VZ6.9, VZ6.10 |
| VM7.2 | VZ4.2, VZ4.3 | VM9.8 | VZ6.11, VZ6.12 |
| VM7.3 | VZ4.4 | VM9.9 | VZ6.13 |
| VM7.4 | VZ4.5 | VM9.10 | VZ6.14, VZ6.15 |
| VM7.5 | VZ4.6 | VM9.11 | VZ3.12, VZ4.14, VZ5.12, VZ6.16 |
| VM19.2 | VZ7.1, VZ7.2, VZ7.3 | VM9.12 | VZ6.17, VZ6.18, VZ6.19 |
| VM19.3 | VZ7.4 | VM9.13 | VZ6.20 |
| VM19.4 | VZ7.5 | VM9.14 | VZ6.21 |
| — (closure) | VZ7.6 | | |

| Phase | Rows | Odo phase |
|-------|------|-----------|
| VZ1 The kernel resident at EL2 | 11 | VM5.1–VM5.9, VM4.8's pin, X6 |
| VZ2 The interface | 3 | VM5.10 |
| VZ3 Guest address spaces | 16 | VM6 |
| VZ4 The VCPU and the world switch | 18 | VM7 |
| VZ5 Guest exits, the doorbell, the guest step | 16 | VM8 |
| VZ6 Virtual interrupts and time, closure | 21 | VM9 |
| VZ7 Performance | 6 | VM19.2–VM19.4 |
| **Total** | **91** | Odo counts 54 kernel rows in VM5–VM9 plus 3 in VM19 |

## 8. Where this plan departs from Odo's, and why

1. **Facts.** `exceptionLevelFromSpsr` no longer exists and `ExceptionLevel`
   has no reader (F2); seLe4n's next label is 67, not 57 (F4); seLe4n pins
   rpi5_machine at `88494fd`, not `7128b02` (F12).
2. **The PSCI conduit row stays open** (F7). Odo's VM5.6 closes it, but its
   remainder is the EL1 entry, which WS-BP BP8 owns; VZ1.8 makes the EL2
   conduit a boot fact.
3. **Invariants join the bundle per phase** (P2), not all at VM9.11.
4. **A guest's first instruction waits for its exits** (P3): binding goes
   live in VZ5.13, not with Odo's VM7.10.
5. **Exit tags start at 10** (P1); Odo leaves the numbers to VM5.10.
6. **The exit carries no register an `HVC` does not name.** The owner's
   message format (D7) holds one register value, so a monitor reads a
   hypervisor call's arguments with one register batch; Odo's D8 is the same
   format and does not say so.
7. **Overflow before injection.** VZ6.2 (Odo VM9.3) precedes VZ6.3 (Odo
   VM9.2), so the injection is written once over the bounded set.
8. **No row larger than a week.** Odo's L rows are split (the owner's rule),
   which is why the kernel side has 91 rows to Odo's 57.
9. **Blocks need a frame size** (VZ7.1): a frame has one size today (F5),
   which Odo's VM19.2 does not mention.
10. **Guest memory is a frame mode** (P4), reusing per-frame W^X's sticky
    mode rather than a new record.
11. **X6 is a row, X2 is debt.** VZ1.1 builds the runtime crate and may land
    early; the loader of separately built programs is registered against
    SM10, which owns the root task (F13).
12. **The machine-timer channel closes for guests only** (F6): with `E2H` and
    `TGE` set the counter offset does not apply to native threads.
13. **The owner's prompt and Odo's D7 differ on `WFI`**: the prompt adds the
    per-VCPU deadline and the bounded, priority-ordered overflow set; the
    prompt wins (Odo's own VM9.6 and VM9.3 already have both).
