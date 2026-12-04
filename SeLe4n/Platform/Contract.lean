-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.Assumptions
import SeLe4n.Model.Object.Structures
import SeLe4n.Kernel.Service.Interface
-- WS-SM SM0.G: SharingDomain comes from the SM0.F foundational types
-- module so the typeclass field can name it without copying the
-- definition into the Platform namespace.
import SeLe4n.Kernel.Concurrency.Types
import SeLe4n.Kernel.InformationFlow.Policy
import SeLe4n.Platform.Boot.RegionMapReservation

/-!
# Platform Binding Contract (H3 preparation)

This module defines the `PlatformBinding` typeclass — the formal interface that
any hardware platform must satisfy to instantiate the seLe4n kernel. A platform
binding bundles:

1. **MachineConfig** — architectural constants (register width, page size, ASID
   limits, physical memory map).
2. **RuntimeBoundaryContract** — decidable predicates on timer monotonicity,
   register context stability, and memory access permissions.
3. **BootBoundaryContract** — propositions about initial object-store and
   capability-ref consistency.
4. **InterruptBoundaryContract** — predicates on supported IRQ lines and handler
   mappings.

## Design rationale

The typeclass approach makes platform selection a type parameter rather than a
value parameter. Kernel transitions remain platform-agnostic (they do not
mention any `PlatformBinding` instance). Only architecture-adapter entrypoints
and test harnesses instantiate a concrete platform.

## Current instantiations

- `SeLe4n.Platform.Sim.simPlatformBinding` — simulation target for trace
  harness and test execution. Defines permissive contracts parallel to
  `SeLe4n.Testing.RuntimeContractFixtures` (functionally equivalent but
  organized under the Platform namespace).
- `SeLe4n.Platform.Sim.simRestrictivePlatformBinding` — S5-D: simulation
  restrictive target with substantive contracts mirroring RPi5 structure
  (timer monotonicity, RAM-bounded memory access, deny register writes).
  Catches contract-level bugs in simulation before hardware bring-up.
- `SeLe4n.Platform.RPi5.rpi5PlatformBinding` — Raspberry Pi 5 (BCM2712/ARM64)
  stub for H3 hardware binding.
-/

namespace SeLe4n.Platform

/-- **WS-SX SX53.1 (D87): the object-id quota of each label of a confined
deployment**: `0x7000` ids each, so the two labels' ranges, the idle threads,
the interrupt nodes and the boot objects stay within the object table's
`maxObjects` slots. -/
def confinedObjIdRangeSize : Nat := 0x7000

/-- **WS-SX SX53.1 (D87): the id ranges of a confined two-label deployment**:
the lower label's from its first object id (`lowerBase`, the lower separation
witness, below its boot untyped's id) and the upper label's from the labeling's
boundary (`upperBase`), `confinedObjIdRangeSize` ids each. -/
def confinedObjIdRanges (lowerBase upperBase : Nat) : List (Nat × Nat) :=
  [(lowerBase, confinedObjIdRangeSize), (upperBase, confinedObjIdRangeSize)]

/-- **WS-SX SX53.1 (D87): the labeling is constant on each id range** — every
id of a range `(base, size)` carries the label of the range's first id, as an
object (`entityLabelOf`) and as an endpoint (`endpointLabelOf`), so an id the
kernel draws from a range carries that range's label. -/
def labelingConstantOnRanges (d : SeLe4n.Kernel.DeploymentLabeling)
    (ranges : List (Nat × Nat)) : Prop :=
  ∀ r ∈ ranges, ∀ x : Nat, r.1 ≤ x → x < r.1 + r.2 →
    d.entityLabelOf x = d.entityLabelOf r.1 ∧
      d.endpointLabelOf ⟨x⟩ = d.endpointLabelOf ⟨r.1⟩

/-- No range, nothing to agree with. -/
theorem labelingConstantOnRanges_nil (d : SeLe4n.Kernel.DeploymentLabeling) :
    labelingConstantOnRanges d [] := fun _ h => nomatch h

/-- **An index-partitioned label is constant on a range wholly on one side of
its boundary.** -/
theorem indexPartitionedLabel_constantOn {b : Nat} {lo hi : SeLe4n.Kernel.SecurityLabel}
    {base size : Nat}
    (h : base + size ≤ SeLe4n.Kernel.separationBoundary b ∨
      SeLe4n.Kernel.separationBoundary b ≤ base) {x : Nat} (h1 : base ≤ x)
    (h2 : x < base + size) :
    SeLe4n.Kernel.indexPartitionedLabel b lo hi x =
      SeLe4n.Kernel.indexPartitionedLabel b lo hi base := by
  unfold SeLe4n.Kernel.indexPartitionedLabel
  rcases h with h | h
  · rw [if_pos (by omega), if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega)]

/-- **WS-SX SX53.2 (D88): the ASID pool table's slots of a confined two-label
deployment**: the lower label's slots `0` to `63` and the upper label's `64` to
`127`, index-aligned with its id ranges (`confinedObjIdRanges`), split where the
index-partitioned family splits them (`Kernel.asidUpperSlotBase`). -/
def confinedAsidSlotRanges : List (Nat × Nat) :=
  [(0, SeLe4n.Kernel.asidUpperSlotBase),
   (SeLe4n.Kernel.asidUpperSlotBase, asidPoolCount - SeLe4n.Kernel.asidUpperSlotBase)]

/-- **WS-SX SX53.2 (D88): the pool slot a confined deployment's upper label's
boot address space takes**, its first slot. -/
def confinedUpperAsidPool : Nat := SeLe4n.Kernel.asidUpperSlotBase

/-- **WS-SX SX53.2 (D88): the ASID of a confined deployment's upper label's
boot address space**, the first ASID of the upper label's first pool
(`32768`), so its ASID carries its label. -/
def confinedUpperBootAsid : SeLe4n.ASID :=
  SeLe4n.ASID.ofNat (confinedUpperAsidPool * asidPoolSize)

/-- **WS-SX SX53.2 (D88): each slot range carries its id range's label** — the
`i`th slot range of `slotRanges` is labelled, slot by slot
(`asidPoolLabelOf`), as the first id of the `i`th id range of `idRanges`, so
an ASID of a pool in a label's slots carries that label (l4v's `pasASIDAbs`
agreeing with `pasObjectAbs`). -/
def asidSlotLabelsAgree (d : SeLe4n.Kernel.DeploymentLabeling)
    (idRanges slotRanges : List (Nat × Nat)) : Prop :=
  ∀ p ∈ idRanges.zip slotRanges, ∀ k : Nat, p.2.1 ≤ k → k < p.2.1 + p.2.2 →
    d.asidPoolLabelOf k = d.entityLabelOf p.1.1

/-- No slot range, nothing to agree with. -/
theorem asidSlotLabelsAgree_nil (d : SeLe4n.Kernel.DeploymentLabeling)
    (idRanges : List (Nat × Nat)) : asidSlotLabelsAgree d idRanges [] := by
  intro p hp; simp at hp

/-- **A confined deployment's slot ranges carry its id ranges' labels** when its
labeling partitions the ids at a boundary its lower range starts below and its
upper range starts at or above, and partitions the slots as the family does. -/
theorem confinedAsidSlotRanges_labelsAgree {d : SeLe4n.Kernel.DeploymentLabeling}
    {b lowerBase upperBase : Nat} {lo hi : SeLe4n.Kernel.SecurityLabel}
    (hE : ∀ i, d.entityLabelOf i = SeLe4n.Kernel.indexPartitionedLabel b lo hi i)
    (hA : ∀ k, d.asidPoolLabelOf k =
      SeLe4n.Kernel.indexPartitionedLabel SeLe4n.Kernel.asidUpperSlotBase lo hi k)
    (hLow : lowerBase < SeLe4n.Kernel.separationBoundary b)
    (hUp : SeLe4n.Kernel.separationBoundary b ≤ upperBase) :
    asidSlotLabelsAgree d (confinedObjIdRanges lowerBase upperBase) confinedAsidSlotRanges := by
  intro p hp k h1 h2
  simp only [confinedObjIdRanges, confinedAsidSlotRanges, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [hE, hA]
  unfold SeLe4n.Kernel.indexPartitionedLabel
  have hB : SeLe4n.Kernel.separationBoundary SeLe4n.Kernel.asidUpperSlotBase = 64 := by decide
  rw [hB]
  rcases hp with rfl | rfl
  · simp only at h1 h2 ⊢
    have : SeLe4n.Kernel.asidUpperSlotBase = 64 := by decide
    rw [if_pos (by omega), if_pos hLow]
  · simp only at h1 h2 ⊢
    have : SeLe4n.Kernel.asidUpperSlotBase = 64 := by decide
    rw [if_neg (by omega), if_neg (Nat.not_lt.mpr hUp)]

/-- **A confined deployment's labeling is constant on each of its two ranges**
when its labeling partitions the ids at a boundary the lower range ends at or
below and the upper range starts at or above. -/
theorem confinedObjIdRanges_labelingConstant {d : SeLe4n.Kernel.DeploymentLabeling}
    {b lowerBase upperBase : Nat} {lo hi : SeLe4n.Kernel.SecurityLabel}
    (hE : ∀ i, d.entityLabelOf i = SeLe4n.Kernel.indexPartitionedLabel b lo hi i)
    (hP : ∀ oid, d.endpointLabelOf oid = SeLe4n.Kernel.indexPartitionedLabel b lo hi oid.toNat)
    (hLow : lowerBase + confinedObjIdRangeSize ≤ SeLe4n.Kernel.separationBoundary b)
    (hUp : SeLe4n.Kernel.separationBoundary b ≤ upperBase) :
    labelingConstantOnRanges d (confinedObjIdRanges lowerBase upperBase) := by
  intro r hr x h1 h2
  have hs : r.1 + r.2 ≤ SeLe4n.Kernel.separationBoundary b ∨
      SeLe4n.Kernel.separationBoundary b ≤ r.1 := by
    simp only [confinedObjIdRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl hLow
    · exact .inr hUp
  have hc := indexPartitionedLabel_constantOn (lo := lo) (hi := hi) hs h1 h2
  exact ⟨by rw [hE, hE]; exact hc, by rw [hP, hP]; exact hc⟩

open SeLe4n.Kernel.Architecture
open SeLe4n.Model

/-- **WS-RC R3 (DEEP-BOOT-01)**: Boot VSpaceRoot entry threaded through
    `PlatformConfig.bootVSpaceRoot` and `PlatformBinding.bootVSpaceRoot`.

    Carries the ObjId at which the boot VSpace will be installed, the
    VSpaceRoot itself, and the `mappings.invExt` proof obligation that
    `installBootVSpaceRoot` (defined in `Platform.Boot`) consumes when
    threading the root through the builder.

    Distinct from `Platform.Boot.ObjectEntry` because the boot VSpaceRoot
    has special ASID-pool registration semantics — handled by
    `installBootVSpaceRoot` rather than the standard `createObject`
    builder.  Lifted to `Platform.Contract` so platform bindings can
    expose the optional boot root via the typeclass without pulling in
    the heavy `Platform.Boot` dependency. -/
structure BootVSpaceRootEntry where
  id : SeLe4n.ObjId
  root : VSpaceRoot
  hMappings : root.mappings.invExt

/-- A complete platform binding bundles all architecture-boundary contracts
    together with the platform's machine configuration.

    Platform implementors provide an instance of this class. Kernel code
    never depends on a specific instance — it is parameterized over the
    typeclass when adapter operations need platform-specific contracts. -/
class PlatformBinding (platform : Type) where
  /-- Platform name used for diagnostics and trace output. -/
  name : String
  /-- Hardware architectural parameters. -/
  machineConfig : SeLe4n.MachineConfig
  /-- Runtime boundary contract governing timer, register, and memory access. -/
  runtimeContract : RuntimeBoundaryContract
  /-- Boot-time boundary contract governing initial state consistency. -/
  bootContract : BootBoundaryContract
  /-- Interrupt routing contract governing IRQ line support and handler mapping. -/
  interruptContract : InterruptBoundaryContract
  /-- **WS-RC R3 (DEEP-BOOT-01)**: Optional canonical boot VSpaceRoot.
      Platforms with a hardware-specific identity-mapped boot VSpace
      (RPi5: `rpi5BootVSpaceRoot`) populate this with an entry.  The
      simulation platform also populates it with `simBootVSpaceRoot`
      (a minimal single-mapping root) for parity with the RPi5
      hardware path, so the trace harness exercises the same
      `installBootVSpaceRoot` code path.

      When set, `Platform.Boot.bootFromPlatformChecked` threads the
      entry through `installBootVSpaceRoot` after the standard
      `initialObjects` fold, installing it as the kernel's global
      address space (`globalVSpaceRoot`); it holds no ASID, so it binds
      no ASID pool entry (`bootAsidsPooled`).

      The default `none` is kept on the typeclass field for
      compatibility with future bare-metal platforms that boot in
      EL3/SECURE mode without an MMU; current production bindings
      (RPi5, sim) all override the default. -/
  bootVSpaceRoot : Option BootVSpaceRootEntry := none
  /-- **WS-ZA ZA5.5**: the service interfaces the binding's boot installs
      in the interface registry (`PlatformConfig.initialInterfaces`, which
      `bindPlatformConfig` sets from this).  No syscall adds an interface, so
      a deployment's services can register only against these.  Empty by
      default. -/
  serviceInterfaces : List SeLe4n.Model.InterfaceSpec := []
  /-- **WS-SX SX5.1 (D13, D14)**: the root server's reservation on a board
      account (`PlatformConfig.rootServer`, which `bindPlatformConfig` sets
      from this): the pages, object ids and root CNode slots from which the
      boot builds the root task's IPC buffer, as seL4's boot builds its initial
      thread's (`create_ipcbuf_frame_cap`).  A function of the account because
      the pages are cut from the RAM the boot maps for it
      (`rootServerReservationOf`).  `none` by default: a binding without one
      boots no root server. -/
  rootServerFor : SeLe4n.MachineConfig → Option RootServerReservation := fun _ => none
  /-- **WS-SX SX53.1 (D87)**: the object-id range of each label of the
      binding's labeling, as `(base, size)` (`PlatformConfig.objIdRanges`,
      which `bindPlatformConfig` sets from this): a retype takes its objects'
      ids from the range its untyped's id lies in, so a range's size is its
      label's quota of objects.  Empty by default: a binding without ranges
      admits no retype. -/
  objIdRanges : List (Nat × Nat) := []
  /-- **WS-SX SX53.1 (D87)**: the memory of each label on a board account, by
      the index of its id range (`PlatformConfig.memoryPartitions`, which
      `bindPlatformConfig` sets from this): the extents its boot untypeds may
      cover.  A function of the account because the RAM is the board's.  Empty
      by default. -/
  memoryPartitionsFor : SeLe4n.MachineConfig → List (List (Nat × Nat)) := fun _ => []
  /-- **WS-SX SX53.2 (D84)**: the ASID pool table's slots the boot takes
      (`PlatformConfig.bootAsidPools`, which `bindPlatformConfig` sets from
      this), a pool each.  Empty by default: a binding without pools takes no
      slot. -/
  bootAsidPools : List Nat := []
  /-- **WS-SX SX53.2 (D88)**: the ASID pool table's slots of each label, by the
      index of its id range (`PlatformConfig.asidSlotRanges`, which
      `bindPlatformConfig` sets from this): the pools its boot address spaces
      take and, from `ARM_ASIDControl_MakePool`, the pools it makes.  Empty by
      default: a binding without slot ranges labels no pool by range. -/
  asidSlotRanges : List (Nat × Nat) := []
  /-- **WS-SM SM0.G**: number of cores the platform exposes.

      Multi-core (SMP) coordination in WS-SM SM1..SM10
      derives every per-core enumeration / iteration loop / lock
      partition from this single value.  Bindings supply the
      numeric value here; the SM0.E `Concurrency.Types.numCores`
      constant is pinned to the RPi5 binding's `coreCount` via the
      `numCores_eq_rpi5_coreCount` theorem in
      `Platform.RPi5.Contract`. -/
  coreCount : Nat
  /-- **WS-SM SM0.G**: positivity witness for `coreCount`.  Required
      because every consumer (bootCoreId, allCores enumeration,
      `Fin coreCount` typed identifiers) needs at least one core to
      inhabit `Fin coreCount`. -/
  coreCountPos : coreCount > 0
  /-- PR #889 review round 5: the binding declares **no more cores than the
      model has**.  Every per-core kernel structure is a `Vector` of
      `Concurrency.numCores` entries — run queues, current slots, register
      banks, the idle threads' ids — so a core the model has no entry for can
      hold no state, and a `bootCoreId : Fin coreCount` past the model's range
      would name no `CoreId` at all.  Stated as an obligation rather than a
      theorem because it relates two independent choices: the model's width,
      pinned to the hardware target by `numCores_eq_rpi5_coreCount`, and each
      binding's own count.  A single-core binding declares fewer
      (`SimSingleCorePlatform`); none may declare more.  What it buys:
      `declaredCores` has exactly `coreCount` members (`declaredCores_length`),
      membership in it is `c.val < coreCount` (`mem_declaredCores_iff`), and the
      boot core embeds in the model (`bootCoreModelId`). -/
  coreCountLe : coreCount ≤ SeLe4n.Kernel.Concurrency.numCores
  /-- **PR #889 review round 20**: the machine description a binding installs
      declares the same number of PEs the binding does.

      `coreCount` is what the *boot* enforces (`bootAffinitiesDeclared`, RR5);
      `machineConfig.declaredCoreCount` is what the *live* affinity path reads,
      since a kernel transition sees `SystemState.machine` and not the binding.
      They are two statements of one fact, so a binding proves them equal
      rather than restating them — otherwise a binding could declare one PE and
      install a four-PE machine, and `.tcbSetAffinity` would strand a thread on
      a core that does not exist, which is exactly the gap this closes. -/
  declaredCoreCountAgrees :
    machineConfig.declaredCoreCount = coreCount
  /-- **PR #892 review round 2**: the machine configuration this binding
      installs for a board whose own account of itself is `board` — the
      configuration `Platform.FFI.bindPlatformConfig` puts under the caller's
      deployment half, with the caller's `machineConfig` as the account.

      A binding with one hardware description binds it unconditionally, which
      is the default: the account selects nothing.  A binding whose hardware
      ships in several memory sizes — the Raspberry Pi 5, in 1, 2, 4, 8 and
      16 GiB — installs the member of its declared family the account covers
      (`RPi5.rpi5BoundMachineConfig`: the largest covered, the smallest when
      none is), so a device tree from a 1 GiB board boots the 1 GiB
      configuration rather than being refused against the 4 GiB one.

      What the account can and cannot do is the point.  It selects **among**
      the binding's declared configurations and never becomes one: the caller
      of the direct entry still cannot describe hardware the image does not run
      on (PR #889 review round 7), and on the RPi5 the bound configuration is a
      member of `rpi5Variants` — cut, since WS-BP BP7.10, to the first-gigabyte
      RAM the account reports, which can only shrink it — whatever the account
      says (`rpi5BoundMachineConfig_mem_family`).  Selecting a *smaller* member
      or a lower cut is the lost-resource direction and never a false claim;
      selecting a larger one requires the account to cover it, and on the
      production path the account is the board's device tree, validated by the
      bridge against this very function (`rpi5PlatformConfigFromDtb`). -/
  bindMachineConfig : SeLe4n.MachineConfig → SeLe4n.MachineConfig := fun _ => machineConfig
  /-- **PR #892 review round 2**: every configuration the binding can install
      declares the binding's PE count — `declaredCoreCountAgrees` extended over
      the family, and the obligation the boot's live count is read off
      (`Platform.FFI.bootAndInitialisePlatform_checked_declaredCoreCount`).
      Without it a binding could bind a member that names more PEs than it
      declares, and the round-20 refusal in `.tcbSetAffinity` would trust it.
      Stated without a default so a binding that overrides the family cannot
      inherit a proof about the configuration it no longer installs. -/
  bindMachineConfig_declaredCoreCount :
    ∀ board, (bindMachineConfig board).declaredCoreCount = coreCount
  /-- **WS-SM SM0.G**: the boot core id, scoped to `Fin coreCount`
      so it is structurally in-range.  Always `0` in practice
      (PSCI brings up secondaries from `Aff0 = 0`); typeclass-
      supplied so a future multi-platform port that boots on a
      non-zero affinity slot can override it. -/
  bootCoreId : Fin coreCount
  /-- **WS-SM SM0.G**: ARMv8 memory-shareability domain selecting
      the right DSB barrier kind on this platform.  RPi5 BCM2712
      is single-cluster Cortex-A76 (`.inner`); future big.LITTLE /
      multi-cluster targets use `.outer`. -/
  sharingDomain : SeLe4n.Kernel.Concurrency.SharingDomain
  /-- **WS-RR RR5.1**: the deployment's security-domain assignment — the
      **source** of the labeling context this platform's boot installs, bound
      here so that "what a hardware boot installs" is a definite object in the
      tree rather than a sentence about one.  `Platform.FFI.bootAndInitialisePlatform`
      boots under `PlatformBinding.labeling`, the `Kernel.deploymentLabelingContext`
      of this field.

      **Why the source and not the context** (PR #889 review): the constructor
      is what discharges every `LabelingContextValid` obligation
      (`Kernel.deploymentLabelingContext_valid`) — thread/object coherence by
      construction, non-triviality from the declared witness — and the
      boot-time guard decides only non-triviality.  A binding that stored a
      bare `LabelingContext` with a proof the guard admits it could still label
      a thread and its own TCB object incompatibly, and the non-interference
      theorems would silently stop applying to that deployment.  With the
      source stored, admission (`PlatformBinding.labeling_admitted`) and
      validity (`PlatformBinding.labeling_valid`) are theorems of every
      binding, present and future, rather than obligations each one carries.

      The RPi5 binding supplies the confined two-domain production labeling
      (`Kernel.confinedDeploymentLabeling`); the simulation bindings supply the
      harness labeling (`Kernel.harnessDeploymentLabeling`), under which every
      fixture id sits in one domain. -/
  deploymentLabeling : SeLe4n.Kernel.DeploymentLabeling
  /-- **WS-SX SX53.1 (D87): the labeling is constant on each of the binding's
      id ranges** (`labelingConstantOnRanges`), so every id the kernel draws
      from a range carries the range's label.  The ranges and the labeling are
      two choices of one binding, so their agreement is that binding's
      obligation; it is vacuous for a binding without ranges. -/
  labelingConstant : labelingConstantOnRanges deploymentLabeling objIdRanges := by
    exact labelingConstantOnRanges_nil _
  /-- **WS-SX SX53.2 (D88): each slot range carries its id range's label**
      (`asidSlotLabelsAgree`), so a pool in a label's slots, and every ASID in
      it, carries that label.  The two lists and the labeling are choices of
      one binding, so their agreement is that binding's obligation; it is
      vacuous for a binding without slot ranges. -/
  asidLabelsAgree : asidSlotLabelsAgree deploymentLabeling objIdRanges asidSlotRanges := by
    exact asidSlotLabelsAgree_nil _ _
  /-- PR #889 review round 5: the labeling's declared separation witnesses are
      **not the boot VSpace root's object id**.

      A witness must be an installed thread of the boot state
      (`Platform.Boot.declaredWitnessesInstalled`), and the checked boot refuses
      a config that places an object at the root's id
      (`bootVSpaceRootObjIdDistinct`), so a witness at that id can never be
      installed: every boot carrying the binding's own root was refused for an
      uninstalled witness — on both bindings, since the labeling family fixed
      its lower witness at `1` and both roots sit at `ObjId.ofNat 1`.  The root
      and the labeling are two choices of the *same* binding, so their coherence
      is that binding's obligation; the constructor cannot discharge it, because
      the root is not visible where the labeling is built.  Every current
      binding discharges it by evaluation, and it is vacuous for a binding
      without a boot root.  The Prop form is
      `PlatformBinding.witnesses_ne_bootVSpaceRoot`. -/
  witnessesOffBootVSpaceRoot :
    bootVSpaceRoot.all (fun root =>
      deploymentLabeling.separatedLower.toNat != root.id.toNat &&
      deploymentLabeling.separatedUpper.toNat != root.id.toNat) = true

/-- **PR #892 review round 2**: the configuration the binding installs for a
    board account (`bindMachineConfig`), as a projection. -/
@[inline] def PlatformBinding.boundConfig [PlatformBinding platform]
    (board : SeLe4n.MachineConfig) : SeLe4n.MachineConfig :=
  PlatformBinding.bindMachineConfig (platform := platform) board

/-- **PR #892 review round 2**: a binding that binds its one configuration
    unconditionally — the class default — binds `machineConfig` on every
    account.  Stated so a binding relying on the default has a name for what
    it committed to. -/
theorem PlatformBinding.boundConfig_declaredCoreCount [PlatformBinding platform]
    (board : SeLe4n.MachineConfig) :
    (PlatformBinding.boundConfig (platform := platform) board).declaredCoreCount =
      PlatformBinding.coreCount (platform := platform) :=
  PlatformBinding.bindMachineConfig_declaredCoreCount (platform := platform) board

/-- **WS-RR RR5.1**: the labeling context the platform's boot installs — the
    constructor's output on the binding's `DeploymentLabeling`. -/
@[inline] def PlatformBinding.labeling [PlatformBinding platform] :
    SeLe4n.Kernel.LabelingContext :=
  SeLe4n.Kernel.deploymentLabelingContext (PlatformBinding.deploymentLabeling (platform := platform))

/-- **WS-RR RR5.1**: every binding's labeling is admitted by the boot-time
    fail-closed guard — a theorem of the constructor, not an obligation the
    binding carries (`isInsecureDefaultContext_deploymentLabelingContext`). -/
theorem PlatformBinding.labeling_admitted [PlatformBinding platform] :
    SeLe4n.Kernel.isInsecureDefaultContext (PlatformBinding.labeling (platform := platform))
      = false :=
  SeLe4n.Kernel.isInsecureDefaultContext_deploymentLabelingContext _

/-- **WS-BP BP7.11**: the threads a hardware boot of this binding **starts** —
    its labeling's two declared separation witnesses, lower then upper, one per
    domain.

    Derived rather than declared, so the threads the labeling guard is decided
    on and the threads that run cannot be two lists: the guard admits a
    labeling for separating two admissible threads, the boot refuses unless
    both are installed (`Platform.Boot.declaredWitnessesInstalled`), and now
    starts both.  Before WS-BP BP7.11 neither ever ran, so the separation the
    guard was decided on separated two threads that could never originate or
    receive a flow — the vacuity `separationWitnessAdmissible` excludes for the
    idle threads, one object over.  Starting both — rather than giving one of
    them a capability to the other — keeps every capability inside its own
    domain, which is what the confined labeling states. -/
@[inline] def PlatformBinding.initialThreads [PlatformBinding platform] :
    List SeLe4n.ThreadId :=
  [(PlatformBinding.deploymentLabeling (platform := platform)).separatedLower,
   (PlatformBinding.deploymentLabeling (platform := platform)).separatedUpper]

/-- **WS-BP BP7.11**: the started threads are exactly the labeling's declared
    separation witnesses — definitional. -/
theorem PlatformBinding.labeling_separatedThreads_initialThreads [PlatformBinding platform] :
    (PlatformBinding.labeling (platform := platform)).separatedThreads =
      some ((PlatformBinding.deploymentLabeling (platform := platform)).separatedLower,
        (PlatformBinding.deploymentLabeling (platform := platform)).separatedUpper) ∧
    PlatformBinding.initialThreads (platform := platform) =
      [(PlatformBinding.deploymentLabeling (platform := platform)).separatedLower,
       (PlatformBinding.deploymentLabeling (platform := platform)).separatedUpper] :=
  ⟨rfl, rfl⟩

/-- PR #889 review round 3: the cores the binding **declares**, as model core
    ids — the first `coreCount` of `allCores` (`cores` is the count itself).
    What the checked platform boot installs idle threads on
    (`bootFromPlatformCheckedWithIdleThreadsFor`), so a single-core binding
    boots a single idle thread; on the full core count this is `allCores`
    (`declaredCores_eq_allCores_of_full`).

    A prefix (`List.take`), not a filter (round 5): with `coreCountLe` the list
    has exactly `coreCount` members (`declaredCores_length`) and membership is
    `c.val < coreCount` (`mem_declaredCores_iff`) — the filter form stated
    neither, so a binding declaring more cores than the model has would have
    booted fewer idle threads than it declared, silently. -/
def PlatformBinding.declaredCores [PlatformBinding platform] :
    List SeLe4n.Kernel.Concurrency.CoreId :=
  SeLe4n.Kernel.Concurrency.allCores.take (PlatformBinding.coreCount (platform := platform))

/-- PR #889 review round 5: the binding declares exactly `coreCount` model
    cores — the count and the list agree, by `coreCountLe`. -/
theorem PlatformBinding.declaredCores_length [PlatformBinding platform] :
    (PlatformBinding.declaredCores (platform := platform)).length =
      PlatformBinding.coreCount (platform := platform) := by
  unfold PlatformBinding.declaredCores
  simp only [List.length_take, SeLe4n.Kernel.Concurrency.allCores, List.length_finRange]
  exact Nat.min_eq_left (PlatformBinding.coreCountLe (platform := platform))

/-- **WS-BP BP3.5**: the declared cores are distinct — a prefix of `allCores`,
    which is.  The idle fold's per-core equations need it, so the invariant
    bundle of the state a binding's boot installs rests on it. -/
theorem PlatformBinding.declaredCores_nodup [PlatformBinding platform] :
    (PlatformBinding.declaredCores (platform := platform)).Nodup := by
  unfold PlatformBinding.declaredCores
  exact (List.take_sublist _ _).nodup SeLe4n.Kernel.Concurrency.allCores_nodup

/-- PR #889 review round 5: a model core is declared iff its index is below
    the declared count. -/
theorem PlatformBinding.mem_declaredCores_iff [PlatformBinding platform]
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    c ∈ PlatformBinding.declaredCores (platform := platform) ↔
      c.val < PlatformBinding.coreCount (platform := platform) := by
  unfold PlatformBinding.declaredCores
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j, hj, hEq⟩
    have hv := congrArg Fin.val hEq
    simp only [SeLe4n.Kernel.Concurrency.allCores, List.getElem_finRange, Fin.val_cast] at hv
    have := (Nat.lt_min.mp hj).1
    omega
  · intro h
    refine ⟨c.val, Nat.lt_min.mpr ⟨h, by simp [SeLe4n.Kernel.Concurrency.allCores]⟩, ?_⟩
    apply Fin.ext
    simp [SeLe4n.Kernel.Concurrency.allCores]

/-- PR #889 review round 3: a binding declaring every model core declares
    `allCores` — the bridge from the declared-list boot to the all-cores theorems. -/
theorem PlatformBinding.declaredCores_eq_allCores_of_full [PlatformBinding platform]
    (h : PlatformBinding.coreCount (platform := platform) = SeLe4n.Kernel.Concurrency.numCores) :
    PlatformBinding.declaredCores (platform := platform) = SeLe4n.Kernel.Concurrency.allCores := by
  unfold PlatformBinding.declaredCores
  rw [h]
  exact List.take_of_length_le (by simp [SeLe4n.Kernel.Concurrency.allCores])

/-- PR #889 review round 5: the binding's boot core as a **model** core id —
    total because of `coreCountLe`; before it, a `bootCoreId : Fin coreCount`
    had no model counterpart in general. -/
def PlatformBinding.bootCoreModelId [PlatformBinding platform] :
    SeLe4n.Kernel.Concurrency.CoreId :=
  ⟨(PlatformBinding.bootCoreId (platform := platform)).val,
    Nat.lt_of_lt_of_le (PlatformBinding.bootCoreId (platform := platform)).isLt
      (PlatformBinding.coreCountLe (platform := platform))⟩

/-- PR #889 review round 5: the boot core is a declared core — so the checked
    platform boot stores an idle thread for it. -/
theorem PlatformBinding.bootCoreModelId_mem_declaredCores [PlatformBinding platform] :
    PlatformBinding.bootCoreModelId (platform := platform) ∈
      PlatformBinding.declaredCores (platform := platform) :=
  (PlatformBinding.mem_declaredCores_iff _).mpr
    (PlatformBinding.bootCoreId (platform := platform)).isLt

/-- PR #889 review round 5: the Prop form of the binding's witness obligation —
    when the binding carries a boot VSpace root, neither declared separation
    witness is the root's object id. -/
theorem PlatformBinding.witnesses_ne_bootVSpaceRoot [PlatformBinding platform]
    (root : BootVSpaceRootEntry)
    (h : PlatformBinding.bootVSpaceRoot (platform := platform) = some root) :
    (PlatformBinding.deploymentLabeling (platform := platform)).separatedLower.toNat ≠
        root.id.toNat ∧
    (PlatformBinding.deploymentLabeling (platform := platform)).separatedUpper.toNat ≠
        root.id.toNat := by
  have hAll := PlatformBinding.witnessesOffBootVSpaceRoot (platform := platform)
  rw [h] at hAll
  simpa only [Option.all_some, Bool.and_eq_true, bne_iff_ne, ne_eq] using hAll

/-- PR #889 review round 5: the witnesses the binding's labeling declares are
    its source's — so a binding's witness obligation, stated on the source, is
    a fact about what the boot installs. -/
theorem PlatformBinding.labeling_separatedThreads [PlatformBinding platform] :
    (PlatformBinding.labeling (platform := platform)).separatedThreads =
      some ((PlatformBinding.deploymentLabeling (platform := platform)).separatedLower,
        (PlatformBinding.deploymentLabeling (platform := platform)).separatedUpper) := rfl

end SeLe4n.Platform
