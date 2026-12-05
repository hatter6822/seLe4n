-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Platform.Contract
import SeLe4n.Platform.RPi5.RuntimeContract
import SeLe4n.Platform.RPi5.BootContract
import SeLe4n.Platform.RPi5.ProofHooks
import SeLe4n.Platform.RPi5.MmioAdapter
-- WS-RC R3 (DEEP-BOOT-01): the canonical RPi5 boot VSpaceRoot exposed
-- to the platform binding so `bootFromPlatformChecked` can install it
-- via `installBootVSpaceRoot` during the gated boot pipeline.
import SeLe4n.Platform.RPi5.VSpaceBoot

/-!
# Raspberry Pi 5 — Platform Binding

> **STATUS: production binding** (typeclass instance reachable from
> `SeLe4n.lean`).  The Lean-side `PlatformBinding` instance composed
> here is in the production import chain; the substantive hardware
> path activation (FFI dispatch into `syscallEntryChecked` and
> `suspendThread`) is staged behind WS-RC R2 (the FFI wiring).
> See `docs/spec/SELE4N_SPEC.md` §8.15 for the activation roadmap.

Composed `PlatformBinding` instance for the Raspberry Pi 5 (BCM2712, ARM64).
This is the first hardware target for seLe4n.

## Hardware profile

- **SoC**: Broadcom BCM2712, quad-core ARM Cortex-A76 @ 2.4 GHz
- **Architecture**: ARMv8.2-A (AArch64)
- **RAM**: 1, 2, 4, 8 or 16 GB LPDDR4X, contiguous from address 0 (all five variants modeled)
- **Interrupt controller**: GIC-400 (ARM Generic Interrupt Controller v2)
- **Timer**: ARM Generic Timer, 54 MHz crystal
- **Debug**: PL011 UART10 at 0x10_7D00_1000 (the SoC-bus window `0x10_7C00_0000`)

## Status

**Production binding** (WS-RC R3 closure, v0.30.11).  All five
`PlatformBinding` typeclass fields are populated with substantive
values:

- `machineConfig` — BCM2712 hardware constants (40-bit PA, 48-bit VA,
  4 KiB pages, 65 536 ASIDs).
- `runtimeContract` — `rpi5RuntimeContract` (timer monotonicity,
  RAM-bounded memory access, deny register writes).
- `bootContract` — `rpi5BootContract` (empty initial object store,
  GIC-400 IRQ range bounded).
- `interruptContract` — `rpi5InterruptContract` (GIC-400 dispatch).
- `bootVSpaceRoot` — `some rpi5BootVSpaceRootEntry` (W^X-compliant
  identity-mapped boot VSpace; canonical six-mapping table covering
  kernel text RX, kernel data RW, kernel stack RW, UART0,
  GIC distributor, GIC CPU interface; **WS-RC R3 / DEEP-BOOT-01**).

ARMv8 multi-level page table walk semantics, MMU TTBR0/TTBR1 + TLB
invalidation, ARM Generic Timer CNTPCT_EL0 binding, and full boot
sequence (ATF → U-Boot → kernel entry) live in the AG6 / WS-RC R2
+ WS-RC R3 portfolio; remaining hardware integration items
(SMP secondary core bring-up, CCI-400 interconnect coherency,
out-of-Lean firmware handoff) are tracked in the **Registered debt
index** of `docs/REGISTERED_DEBT.md`.  That is the project's one
register: `docs/audits/AUDIT_v0.30.11_DEFERRED.md`, which this note
previously named, was never created, so the items it pointed at were
registered nowhere (WS-RR RR0.9, v0.34.26).
-/

namespace SeLe4n.Platform.RPi5

/-- Marker type for the Raspberry Pi 5 platform. -/
structure RPi5Platform where
  deriving Repr

/-- **WS-RC R3 (DEEP-BOOT-01)**: Reserved ObjId for the canonical RPi5
    boot VSpaceRoot.  Production boot configs (and the trace harness
    when exercising the hardware path) MUST NOT reuse this ObjId for
    any `initialObjects` entry — `bootVSpaceRootObjIdDistinct` (in
    `Platform.Boot`) enforces this at the gated boot path.

    **Value choice**: `ObjId.ofNat 1` — the smallest non-sentinel ObjId.
    Per `Prelude.lean` H-06/WS-E3, `ObjId.sentinel = ⟨0⟩` is reserved
    as the "unallocated" sentinel, so the boot VSpaceRoot MUST NOT use
    that value.  Using `1` keeps the reserved range compact and clearly
    distinguishable from sentinel.  Test suites that allocate ObjIds
    starting from `1` (e.g., `MainTraceHarness` threads 1-5) do NOT
    exercise `bootFromPlatformChecked` with this entry, so there is no
    runtime collision; the gate above defends against any future config
    that does. -/
def rpi5BootVSpaceRootObjId : SeLe4n.ObjId := SeLe4n.ObjId.ofNat 1

/-- **WS-RC R3 (DEEP-BOOT-01)**: The canonical RPi5
    `BootVSpaceRootEntry` — composes the reserved ObjId with the
    proven-W^X-compliant `rpi5BootVSpaceRoot` data structure and its
    `mappings.invExt` discharge witness. -/
def rpi5BootVSpaceRootEntry : SeLe4n.Platform.BootVSpaceRootEntry where
  id := rpi5BootVSpaceRootObjId
  root := SeLe4n.Platform.RPi5.VSpaceBoot.rpi5BootVSpaceRoot
  hMappings := SeLe4n.Platform.RPi5.VSpaceBoot.rpi5BootVSpaceRoot_mappings_invExt

/-- **WS-RR RR5.1**: the entity index at which the RPi5 deployment's untrusted
    domain begins — the one number `confinedLabelingContext` asks a deployment
    for.

    Everything the boot image creates lives below it and is therefore
    `lowTrusted`: the config's `initialObjects` (the canonical configs keep
    theirs below `idleThreadIdBase`, which is how they discharge
    `idleSlotsFreshAt`), the boot VSpace root at `rpi5BootVSpaceRootObjId`
    (`rpi5UpperDomainBase_clears_bootVSpaceRoot`) and the four per-core idle
    threads (`rpi5UpperDomainBase_clears_idle_range`).  Every entity a running
    system creates at or above it is `highUntrusted`, and the two domains cannot
    reach each other in either direction (`confinedLabelingContext_confines`).

    Numerically equal to `Kernel.harnessSeparationBoundary`, and deliberately
    **not** defined as it: the harness boundary is a fixture parameter that may
    move with the fixtures, while this one is the hardware deployment's choice
    and moves only with the deployment. -/
def rpi5UpperDomainBase : Nat := 0x10_0000

/-- **WS-RR RR5.1**: the per-core idle threads sit below the RPi5 domain
    boundary, so they carry the boot domain's label. -/
theorem rpi5UpperDomainBase_clears_idle_range :
    SeLe4n.Kernel.idleThreadIdBase + SeLe4n.Kernel.Concurrency.numCores ≤
      rpi5UpperDomainBase := by
  decide

/-- **WS-RR RR5.1**: the boot VSpace root sits below the RPi5 domain boundary. -/
theorem rpi5UpperDomainBase_clears_bootVSpaceRoot :
    rpi5BootVSpaceRootObjId.toNat < rpi5UpperDomainBase := by
  decide

/-- PR #889 review round 5: the RPi5 deployment's lower-domain separation
    witness — the boot-domain thread whose label the labeling separates from
    the untrusted domain's, and which the boot image must therefore install as
    a TCB (`Platform.Boot.declaredWitnessesInstalled`).

    `2`, not `1`: `1` is `rpi5BootVSpaceRootObjId`, and a config carrying the
    canonical root cannot install a thread at the root's own id
    (`bootVSpaceRootObjIdDistinct` refuses it), so under the labeling family's
    old fixed witness every hardware boot that carried its own boot VSpace root
    was refused for an uninstalled witness.  This is the first slot the root
    leaves free — below `idleThreadIdBase` and below the domain boundary
    (`rpi5LowerWitnessIndex_admissible`, `rpi5LowerWitnessIndex_below_boundary`)
    and distinct from the root (`rpi5LowerWitnessIndex_ne_bootVSpaceRoot`).
    SM10.1's boot config installs the initial thread here; the binding's
    obligation `witnessesOffBootVSpaceRoot` holds the choice apart from the root
    by evaluation, so moving either one without the other fails to elaborate. -/
def rpi5LowerWitnessIndex : Nat := 2

/-- PR #889 review round 5: the RPi5 witness is admissible — neither the
    reserved sentinel nor a per-core idle thread. -/
theorem rpi5LowerWitnessIndex_admissible :
    SeLe4n.Kernel.separationWitnessAdmissible ⟨rpi5LowerWitnessIndex⟩ = true := by
  decide

/-- PR #889 review round 5: the RPi5 witness lies in the boot domain. -/
theorem rpi5LowerWitnessIndex_below_boundary :
    rpi5LowerWitnessIndex < SeLe4n.Kernel.separationBoundary rpi5UpperDomainBase := by
  decide

/-- PR #889 review round 5: the RPi5 witness is not the boot VSpace root's id. -/
theorem rpi5LowerWitnessIndex_ne_bootVSpaceRoot :
    rpi5LowerWitnessIndex ≠ rpi5BootVSpaceRootObjId.toNat := by
  decide

/-- **WS-SX SX5.1**: the root task's IPC buffer address — the first page of the
    512 GiB window under level-0 index 2 of its address space, as on `virt`.
    The root task's address space maps nothing else at boot. -/
def rpi5RootTaskIpcBufferVAddr : SeLe4n.VAddr := SeLe4n.VAddr.ofNat (2 <<< 39)

/-- **WS-SX SX5.1**: the first of the root server's four object ids, above the
    root task's untypeds (`6` and `7`, one per extension, at most two) and
    below the untrusted domain's boundary. -/
def rpi5RootServerFirstObjId : SeLe4n.ObjId := ⟨8⟩

/-- **WS-SX SX5.1**: the root CNode slot of the root task's IPC buffer frame,
    the three tables' after it: slots 7 to 10, between the untypeds' (5 and 6)
    and the interrupt control (11). -/
def rpi5RootServerFrameSlot : Nat := 7

/-- **WS-SX SX5.1 (D13, D14)**: the root server's reservation on a board
    bound to `v`: four pages cut from the last extension the boot maps,
    directly below its region map (`rootServerReservationOf`). -/
def rpi5RootServerAt (v : BCM2712Config) : Option SeLe4n.Platform.RootServerReservation :=
  SeLe4n.Platform.rootServerReservationOf (rpi5BootRamExtensions v) ⟨rpi5LowerWitnessIndex⟩
    rpi5RootTaskIpcBufferVAddr rpi5RootServerFirstObjId (SeLe4n.Slot.ofNat rpi5RootServerFrameSlot)

/-- The Raspberry Pi 5 platform binding instance.

    **WS-RC R3 (DEEP-BOOT-01)**: `bootVSpaceRoot` is now populated with
    the canonical RPi5 boot VSpaceRoot entry, threading the
    proven-W^X-compliant `rpi5BootVSpaceRoot` through the platform
    binding so `bootFromPlatformChecked` can install it via
    `installBootVSpaceRoot` during gated boot.  The standalone
    pre-R3 binding left this field implicit (`none`) and the verified
    boot VSpace data structure was inert; per the implement-the-
    improvement rule, the verified structure is the better state. -/
instance rpi5PlatformBinding : SeLe4n.Platform.PlatformBinding RPi5Platform where
  name := "Raspberry Pi 5 (BCM2712 / ARM64)"
  machineConfig := rpi5MachineConfig
  runtimeContract := rpi5RuntimeContract
  bootContract := rpi5BootContract
  interruptContract := rpi5InterruptContract
  bootVSpaceRoot := some rpi5BootVSpaceRootEntry
  -- WS-SM SM0.G: BCM2712 is a single-cluster quad-core Cortex-A76
  -- SoC.  All four cores share the inner-shareable domain.  Boot
  -- proceeds on the PE whose affinity is zero; the Cortex-A76 sets
  -- `MPIDR_EL1.MT`, so the secondaries are Aff1 = 1, 2, 3, MPIDR 0x100,
  -- 0x200, 0x300 (`rust/sele4n-hal/src/board.rs`'s `RPI5.secondary_mpidrs`).
  coreCount := 4
  coreCountPos := by decide
  -- PR #889 review round 5: the model is exactly this wide
  -- (`numCores_eq_rpi5_coreCount`), so the bound is an equality here.
  coreCountLe := by decide
  -- PR #889 review round 20: the machine the boot installs has exactly the
  -- PEs this binding declares (`rpi5MachineConfig.declaredCoreCount = 4`).
  declaredCoreCountAgrees := by decide
  -- PR #892 review round 2: the board's account selects the RAM variant — the
  -- largest of `rpi5Variants` it covers, the smallest when it covers none —
  -- and every member is the canonical configuration with its own map, so the
  -- PE count is this binding's on all of them by definition.
  bindMachineConfig := rpi5BoundMachineConfig
  bindMachineConfig_declaredCoreCount := fun _ => rfl
  -- WS-SX SX5.1: the root server's pages, cut from the RAM the boot maps for
  -- the variant the account selects.
  rootServerFor := fun board => rpi5RootServerAt (rpi5VariantFor board)
  objIdRanges := confinedObjIdRanges rpi5LowerWitnessIndex rpi5UpperDomainBase
  -- WS-SX SX53.2 (D84): the pool table labelled by halves, the lower label's
  -- slots first; the boot takes each label's first pool, which holds its boot
  -- address space's ASID, as seL4's boot makes the initial thread's pool.
  bootAsidPools := [0, SeLe4n.Platform.confinedUpperAsidPool]
  -- WS-SX SX53.2 part 6: each boot pool carries the label of its range's
  -- first id, which the boot checks against its address spaces.
  bootAsidPoolLabels :=
    [(0, rpi5LowerWitnessIndex), (SeLe4n.Platform.confinedUpperAsidPool, rpi5UpperDomainBase)]
  -- WS-SX SX53.1 (D87): each label's memory, cut from the RAM the boot maps
  -- for the variant the account selects (`confinedMemoryPartitions`).
  memoryPartitionsFor := fun board =>
    SeLe4n.Platform.confinedMemoryPartitions
      (SeLe4n.Platform.untypedExtentsOf (rpi5BootRamExtensions (rpi5VariantFor board)))
  bootCoreId := ⟨0, by decide⟩
  sharingDomain := .inner
  -- WS-RR RR5.1: the production labeling — two mutually isolated domains
  -- split at `rpi5UpperDomainBase`, witnessed below by `rpi5LowerWitnessIndex`.
  -- The binding stores the `DeploymentLabeling` source (PR #889 review), so
  -- admission and full `LabelingContextValid`-ity of what the boot installs
  -- are theorems of the constructor.
  deploymentLabeling :=
    SeLe4n.Kernel.confinedDeploymentLabeling rpi5UpperDomainBase rpi5LowerWitnessIndex
      rpi5LowerWitnessIndex_admissible rpi5LowerWitnessIndex_below_boundary
  -- WS-SX SX53.1 (D87): each id range lies on one side of the boundary.
  labelingConstant := SeLe4n.Platform.confinedObjIdRanges_labelingConstant
    (b := rpi5UpperDomainBase) (fun _ => rfl) (fun _ => rfl) (by decide) (by decide)
  bootAsidPoolLabelsAgree := by decide
  -- PR #889 review round 5: neither witness is the canonical boot root's id
  -- (`rpi5BootVSpaceRootObjId`, `ObjId.ofNat 1`) — decided by evaluation.
  witnessesOffBootVSpaceRoot := by decide

/-- **PR #892 review round 2**: what the hardware boot installs for a board
    account, pinned — the RPi5 binding's bound configuration *is* the variant
    selection over `rpi5Variants`, so every theorem about
    `rpi5BoundMachineConfig` (membership in the family, maximality, the
    fallback, the canonical account binding the canonical configuration) is a
    theorem about the hardware boot's machine configuration. -/
theorem rpi5_bindMachineConfig :
    SeLe4n.Platform.PlatformBinding.bindMachineConfig (platform := RPi5Platform) =
      rpi5BoundMachineConfig := rfl

/-- **WS-RR RR5.1**: what the hardware boot installs, pinned — the RPi5
    binding's labeling *is* the confined production context at the RPi5
    boundary.  `Kernel.confinedLabelingContext`'s docstring cites this theorem
    for its "what a hardware boot installs" claim; if the binding ever carried
    something else, this is the line that would fail. -/
theorem rpi5_deploymentLabeling :
    SeLe4n.Platform.PlatformBinding.labeling (platform := RPi5Platform) =
      SeLe4n.Kernel.confinedLabelingContext rpi5UpperDomainBase rpi5LowerWitnessIndex
        rpi5LowerWitnessIndex_admissible rpi5LowerWitnessIndex_below_boundary := by
  rfl

/-- PR #889 review round 5: the witnesses the RPi5 boot declares, pinned — the
    lower witness at `rpi5LowerWitnessIndex` and the upper one at the domain
    boundary (which lies past the idle range, so the lift is the identity).  A
    hardware boot config installs a TCB at each, or the boot is refused
    (`Platform.Boot.declaredWitnessesInstalled`). -/
theorem rpi5_deploymentLabeling_separatedThreads :
    (SeLe4n.Platform.PlatformBinding.labeling (platform := RPi5Platform)).separatedThreads =
      some (⟨rpi5LowerWitnessIndex⟩, ⟨rpi5UpperDomainBase⟩) := by
  decide

/-- **WS-RR RR5.1**: every entity the boot image creates is in the boot
    domain — an index below `idleThreadIdBase` (where the canonical configs keep
    their objects) carries `lowTrusted` under the RPi5 labeling. -/
theorem rpi5_deploymentLabeling_boot_entities_lowTrusted (tid : SeLe4n.ThreadId)
    (h : tid.toNat < SeLe4n.Kernel.idleThreadIdBase) :
    (SeLe4n.Platform.PlatformBinding.labeling (platform := RPi5Platform)).threadLabelOf tid =
      SeLe4n.Kernel.SecurityLabel.lowTrusted := by
  rw [rpi5_deploymentLabeling, SeLe4n.Kernel.confinedLabelingContext]
  apply SeLe4n.Kernel.indexPartitionedLabelingContext_threadLabel_below
  simp only [SeLe4n.Kernel.separationBoundary, rpi5UpperDomainBase,
    SeLe4n.Kernel.idleThreadIdBase] at h ⊢
  omega

/-- **WS-RR RR5.1**: the per-core idle threads are in the boot domain too. -/
theorem rpi5_deploymentLabeling_idle_lowTrusted (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (SeLe4n.Platform.PlatformBinding.labeling (platform := RPi5Platform)).threadLabelOf
        (SeLe4n.Kernel.idleThreadId c) =
      SeLe4n.Kernel.SecurityLabel.lowTrusted := by
  rw [rpi5_deploymentLabeling, SeLe4n.Kernel.confinedLabelingContext]
  apply SeLe4n.Kernel.indexPartitionedLabelingContext_threadLabel_below
  have hc := c.isLt
  simp only [SeLe4n.Kernel.separationBoundary, rpi5UpperDomainBase, SeLe4n.Kernel.idleThreadId,
    SeLe4n.Kernel.idleThreadIdBase, SeLe4n.ThreadId.toNat, SeLe4n.ThreadId.ofNat,
    SeLe4n.Kernel.Concurrency.numCores] at hc ⊢
  omega

/-- **WS-SM SM0.E / SM0.G**: structural pinning of the
    `Concurrency.numCores` literal to the RPi5 binding's
    `coreCount` field.  Build-time `rfl` discharge — if either
    side changes without the other being updated in lockstep, this
    theorem fails to elaborate, blocking the offending PR.

    The two values are intentionally pinned: SM0.E keeps
    `Concurrency.numCores` as a platform-agnostic literal (no
    Platform import in the foundational types module), while the
    RPi5 binding is the single source of truth for the actual
    core count.  This theorem is the bridge that makes the
    drift-detection structural rather than convention-based. -/
theorem numCores_eq_rpi5_coreCount :
    SeLe4n.Kernel.Concurrency.numCores =
      SeLe4n.Platform.PlatformBinding.coreCount (platform := RPi5Platform) := by
  rfl

/-- PR #889 review round 3: the RPi5 binding declares every model core, so the
    checked platform boot's declared-list idle install is the all-cores one and
    every all-cores boot theorem is a theorem of the hardware boot. -/
theorem rpi5_cores_eq_allCores :
    SeLe4n.Platform.PlatformBinding.declaredCores (platform := RPi5Platform) =
      SeLe4n.Kernel.Concurrency.allCores :=
  SeLe4n.Platform.PlatformBinding.declaredCores_eq_allCores_of_full numCores_eq_rpi5_coreCount.symm

/-- **WS-SM SM0.E / SM0.G**: parallel pinning for `bootCoreId.val`.
    Both the SM0.E literal (`bootCoreId := ⟨0, _⟩`) and the RPi5
    binding (`bootCoreId := ⟨0, _⟩`) agree on the underlying core
    index; this theorem witnesses the agreement. -/
theorem bootCoreId_val_eq_rpi5 :
    SeLe4n.Kernel.Concurrency.bootCoreId.val =
      (SeLe4n.Platform.PlatformBinding.bootCoreId (platform := RPi5Platform)).val := by
  rfl

/-- **WS-SM SM0.G**: RPi5 is single-cluster, so the sharing domain
    is `.inner`.  Surfaced as a named theorem so SM3 lock primitives
    can `rfl`-rewrite `PlatformBinding.sharingDomain RPi5Platform`
    to `.inner` when emitting DSB ISH barriers on the RPi5 build
    profile. -/
theorem rpi5_sharingDomain :
    SeLe4n.Platform.PlatformBinding.sharingDomain (platform := RPi5Platform) =
      SeLe4n.Kernel.Concurrency.SharingDomain.inner := by
  rfl

end SeLe4n.Platform.RPi5
