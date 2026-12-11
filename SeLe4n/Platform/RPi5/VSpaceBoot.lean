-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Platform.RPi5.Board
import SeLe4n.Kernel.Architecture.VSpace
import SeLe4n.Model.Object.Structures
import SeLe4n.Model.TableEntriesRead

/-!
# AN7-D.2 (PLT-M02 / PLT-M03) — RPi5 Boot VSpaceRoot

Establishes the **canonical boot-time VSpaceRoot** for the Raspberry Pi 5
(BCM2712) platform.  Before this module, every boot path refused to include
a VSpaceRoot in the `bootSafeObjectCheck` sweep (AK9-B exclusion); the bridge
theorem `bootFromPlatform_crossSubsystemInvariant` was only proven for
empty-config states.  This module closes **DEF-P-L9** (VSpaceRoot boot
exclusion deferred item) by providing:

1. `rpi5BootVSpaceRoot` — the concrete kernel-image VSpaceRoot with identity
   mappings matching `rust/sele4n-hal/src/mmu.rs::BOOT_L1_TABLE` semantics:
   kernel text/data/BSS/stack mapped RX/RW respectively, and MMIO device
   regions (UART, GIC-400 distributor, GIC-400 CPU interface) mapped RW
   non-executable.  All mappings use ASID 0 (reserved for the kernel).

2. `VSpaceRootWellFormed` — a freshly-defined structural predicate on
   the root with **five conjuncts** (third-audit hardening, WS-RC R3):
   ASID within hardware bounds, every mapping's permissions satisfy
   W^X, at least one mapping is present, every mapping's
   `paddr.toNat` lies within the Cortex-A76's 40-bit physical address
   space, and every mapping's virtual address is canonical
   (`vaddr.val < 2^48`).

3. `VSpaceRootWxCompliant` — per-root W^X: every mapping's permissions
   satisfy the `PagePermissions.wxCompliant` predicate (checked via an
   `RHTable.fold`-based accumulator).

4. `bootSafeVSpaceRoot` — per-root boot-safety predicate; currently
   equivalent to `VSpaceRootWellFormed`.  A boot VSpaceRoot with no
   mappings cannot serve a single executable page (an empty L1 table
   cannot even fetch the kernel's first instruction after MMU enable),
   so the non-empty conjunct is actively required.

The module is deliberately SELF-CONTAINED: it does not yet rewire
`bootFromPlatformChecked` to admit VSpaceRoot objects in `initialObjects`
(that would require a cascading update to ~50+ boot proofs that depend on
the current VSpaceRoot exclusion invariant).  Instead, it provides the
**substantive building blocks** that AN9 (Hardware-binding closure) will
compose when the H3 boot pipeline is wired to real silicon.  See
`docs/REGISTERED_DEBT.md`'s workstream registry for WS-AN's closure.

## Safety note on `insertIdentity`

The private `insertIdentity` helper used to build the boot root calls
`RHTable.insert` directly rather than routing through
`VSpaceRoot.mapPage` (which enforces `perms.wxCompliant`).  This bypass
is **safe by construction** because the three permission constants
(`permsTextRX`, `permsDataRW`, `permsMmioRW`) are each statically
verified `wxCompliant` by the three per-constant `decide` theorems
below; a future developer who adds a non-compliant permission constant
would see the corresponding theorem fail at compile time AND the
`rpi5BootVSpaceRoot_wxCompliant` aggregate decide fail at module build
time.

## Four-layer W^X defense composition

AK3-B and AK5-C enumerate the four-layer W^X defense:

1. **API-layer** — `vspaceMapArgsOfWords` rejects W+X perms at the ABI, read
   off seL4's rights and attributes words (`.policyDenied`).
2. **VSpace backend** — `vspaceMapPage` returns `.error .policyDenied` on
   non-compliant permissions.
3. **Page-table encoder** — `pageTableDescriptorToPerms` rejects W+X descriptor
   encodings.
4. **Hardware SCTLR_EL1.WXN bit** — enforced by the HAL at MMU init.

This module proves that the **boot-time VSpaceRoot itself** — populated
before the kernel's own W^X gates run — does not introduce any W+X mappings.
The composition with the four API-time layers above guarantees that NO code
path, boot or runtime, can establish a writable+executable mapping on RPi5.
-/

namespace SeLe4n.Platform.RPi5.VSpaceBoot

open SeLe4n
open SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.RobinHood
open SeLe4n.Model

-- ============================================================================
-- AN7-D.2.1 — Kernel image layout constants
-- ============================================================================

/-- Kernel text section base (Rust HAL `_start` at 0x80000). -/
def kernelTextBase : PAddr := PAddr.ofNat 0x80000

/-- Approximate kernel text size (1 MiB — generous upper bound; actual kernel
    text fits well within this on a production build).  For the model this
    is one identity-mapped page whose permissions are RX; the size constant
    documents how much physical address space the kernel text occupies on
    real hardware (used by the HAL's linker script to place `.text`). -/
def kernelTextSize : Nat := 0x100000

/-- Kernel data section base (immediately after text; 1 MiB aligned for the
    model).  RW non-executable.  Note: the base address equals
    `kernelTextBase + kernelTextSize`, anchoring the layout contract that
    kernel data immediately follows kernel text in physical memory. -/
def kernelDataBase : PAddr := PAddr.ofNat 0x180000

/-- Kernel stack base (model: 64 KiB at a known offset).  RW non-executable. -/
def kernelStackBase : PAddr := PAddr.ofNat 0x200000

/-- AN7-D.2.1 layout contract: the kernel data section base equals
    `kernelTextBase.toNat + kernelTextSize`.  A regression that moves
    `kernelDataBase` without updating `kernelTextSize` (or vice versa)
    fails this `rfl`-provable equality at compile time. -/
theorem kernelDataBase_follows_kernelText :
    kernelDataBase.toNat = kernelTextBase.toNat + kernelTextSize := rfl

/-- AN7-D.2.1 layout contract: `kernelTextSize` is positive (a zero-size
    kernel text would be nonsensical on any real hardware). -/
theorem kernelTextSize_positive : kernelTextSize > 0 := by decide

-- ============================================================================
-- AN7-D.2.1 — Per-region permissions
-- ============================================================================

/-- Kernel text permissions: read + execute, no write (never writable at
    runtime; discharged via the HAL's read-only section). -/
def permsTextRX : PagePermissions :=
  { read := true, write := false, execute := true, user := false, cacheable := true }

/-- Kernel data permissions: read + write, not executable. -/
def permsDataRW : PagePermissions :=
  { read := true, write := true, execute := false, user := false, cacheable := true }

/-- MMIO device permissions: read + write, not executable, not cacheable
    (device memory bypasses the cache). -/
def permsMmioRW : PagePermissions :=
  { read := true, write := true, execute := false, user := false, cacheable := false }

/-- W^X sanity checks at every declared permission.  Machine-checked so a
    copy-paste error here fails the build. -/
theorem permsTextRX_wxCompliant : permsTextRX.wxCompliant = true := by decide

theorem permsDataRW_wxCompliant : permsDataRW.wxCompliant = true := by decide

theorem permsMmioRW_wxCompliant : permsMmioRW.wxCompliant = true := by decide

-- ============================================================================
-- AN7-D.2.1 — Canonical RPi5 boot VSpaceRoot
-- ============================================================================

/-- Convenience: insert a single identity mapping into a `VSpaceRoot`.  Used
    to build the boot root incrementally so each mapping is traceable.

    **WS-BP BP8.1**: public, because the QEMU `virt` binding builds its boot
    root the same way (`QemuVirt.qemuVirtBootVSpaceRoot`) — one builder for
    both boards' kernel roots rather than a second copy of it. -/
def insertIdentity (root : VSpaceRoot) (paddr : PAddr)
    (perms : PagePermissions) : VSpaceRoot :=
  let vaddr : VAddr := VAddr.ofNat paddr.toNat
  { root with mappings := root.mappings.insert vaddr (paddr, perms) }

/-- Empty boot root with ASID 0 (kernel ASID).  Public since WS-BP BP8.1, for
    the reason `insertIdentity` is. -/
def emptyBootRoot : VSpaceRoot :=
  { asid := ASID.ofNat 0
    mappings := RHTable.empty 16 }

/-- **AN7-D.2.1**: the canonical Raspberry Pi 5 boot VSpaceRoot.  Mirrors the
    identity-mapped L1 table constructed by the Rust HAL's
    `mmu.rs::BOOT_L1_TABLE` and populates ASID 0 (kernel).  Contains six
    identity mappings (kernel text RX, kernel data RW, kernel stack RW,
    UART0 RW non-executable, GIC-400 distributor RW non-executable, GIC-400
    CPU-interface RW non-executable). -/
def rpi5BootVSpaceRoot : VSpaceRoot :=
  emptyBootRoot
    |> (insertIdentity · kernelTextBase permsTextRX)
    |> (insertIdentity · kernelDataBase permsDataRW)
    |> (insertIdentity · kernelStackBase permsDataRW)
    |> (insertIdentity · uart0Base permsMmioRW)
    |> (insertIdentity · gicDistributorBase permsMmioRW)
    |> (insertIdentity · gicCpuInterfaceBase permsMmioRW)

/-- AN7-D.2.1: The boot root is in ASID 0 (kernel address space). -/
theorem rpi5BootVSpaceRoot_asid : rpi5BootVSpaceRoot.asid = ASID.ofNat 0 := rfl

-- ============================================================================
-- AN7-D.2.2/2.3 — `wellFormed` + `wxCompliant` predicates on VSpaceRoot
-- ============================================================================

/-- **AN7-D.2.3**: per-root W^X predicate.  Defined in terms of an
    `RHTable.fold`-based accumulator that checks `wxCompliant` on every
    stored `(paddr, perms)` entry.  The fold form is closed under `decide`
    on a fixed-shape boot root.  This is the substantive W^X guard for the
    page-table layer (layer 2 of the four-layer defense). -/
def VSpaceRootWxCompliant (root : VSpaceRoot) : Prop :=
  root.mappings.fold true (fun acc _ entry => acc && entry.2.wxCompliant) = true

/-- **`v0.36.40`: the physical-address bound a boot root is held to** — the
    Cortex-A76's implemented physical address size, `ID_AA64MMFR0_EL1.PARange
    = 0b0010`, 40 bits (Cortex-A76 TRM r4p1 §B2.58).  It is the RPi5 machine
    configuration's own width (`bootRootPaddrBound_eq_physicalAddressWidth`), so
    the boot-root check and the bound every other physical address is held to
    are one number.  The check read `2^44` — the value the v0.36.2 audit retired
    from `physicalAddressWidth` because the PE answers an address in
    `[2^40, 2^44)` with an Address size fault — and the sweep that retired it did
    not reach this check. -/
def bootRootPaddrBound : Nat := 2 ^ 40

/-- `v0.36.40`: the boot-root bound **is** the RPi5 configuration's width. -/
theorem bootRootPaddrBound_eq_physicalAddressWidth :
    bootRootPaddrBound = 2 ^ SeLe4n.Platform.RPi5.rpi5MachineConfig.physicalAddressWidth := rfl

/-- **AN7-D.2.2**: per-root physical-address bounds predicate.  Every
    mapping's physical address component must lie below `bootRootPaddrBound`
    (`2^40`, the Cortex-A76's implemented physical address size).  A boot
    VSpaceRoot containing a PA at or above it would take an Address size fault
    on real hardware; this predicate surfaces the violation structurally.
    The fold form is closed under `decide` on a fixed-shape boot root. -/
def VSpaceRootPaddrBounded (root : VSpaceRoot) : Prop :=
  root.mappings.fold true
    (fun acc _ entry => acc && decide (entry.1.toNat < bootRootPaddrBound)) = true

/-- **WS-RC R3 (DEEP-BOOT-01) — third-audit hardening**: per-root virtual-
    address canonical-form predicate.  Every mapping's virtual-address
    key must fit within the ARMv8-A 48-bit canonical user-half address
    range (`vaddr.val < VAddr.canonicalBound = 2^48`).  ARMv8-A reserves
    the gap `[2^48, 2^64 - 2^48)` for non-canonical addresses; a boot
    VSpaceRoot containing such a vaddr would translation-fault on real
    hardware before the kernel could intercept it.

    Defense-in-depth: the canonical `rpi5BootVSpaceRoot` and
    `simBootVSpaceRoot` use `insertIdentity vaddr := VAddr.ofNat
    paddr.toNat` with `paddr < 2^40`, so vaddr `< 2^40 < 2^48` holds
    incidentally.  But a third-party `BootVSpaceRootEntry` (constructed
    via the public structure constructor on `Platform.Contract`) could
    embed an arbitrary vaddr; this predicate catches the violation at
    `bootSafeVSpaceRootCheck` time before `installBootVSpaceRoot` runs.
    The fold form is closed under `decide` on a fixed-shape boot root. -/
def VSpaceRootVaddrCanonical (root : VSpaceRoot) : Prop :=
  root.mappings.fold true
    (fun acc vaddr _ => acc && VAddr.isCanonical vaddr) = true

/-- WS-ZA ZA5.3: **the mapping table has room**: fewer entries than slots, and
at least the four slots the table's insert keeps its load-factor bound with
(`RHTable.invExtK`).  With the table invariant every object entry carries,
what makes a boot root's table a well-formed one (`vspaceMappingsWellFormed`),
so the first insert into it keeps it so.  WS-ZA ZA5.4: and the mapping-epoch
table is vacant (`RHTable.vacant`): no capability records a mapping at boot,
and a vacant table is a well-formed one. -/
def VSpaceRootTableRoom (root : VSpaceRoot) : Prop :=
  root.mappings.size < root.mappings.capacity ∧ 4 ≤ root.mappings.capacity ∧
    root.mappingEpochs.vacant = true

/-- **WS-SX SX53.2 part 3: the kernel's root installs no intermediate table.**
The boot root is the kernel's global address space (`globalVSpaceRoot`, seL4's
`armKSGlobalUserVSpace`), which no ASID names, so no table map can reach it; a
configured table slot would name a page-table object the boot does not create.
With the vacant epoch table (`VSpaceRootTableRoom`), it is what makes the boot
root meet `asidBindingsConsistent`'s condition on a root no ASID names: no mapping
epoch and no installed table. -/
def VSpaceRootNoTables (root : VSpaceRoot) : Prop :=
  root.tables = []

/-- **WS-SX SX53.3 part 3.4: the kernel's root carries no table page.**  It is
the kernel's global address space, which the boot installs in no `TTBR0_EL1`
of a thread and no ASID names, so no walk starts at it; a configured page would
name memory no untyped owns, and the table facts the boot establishes
(`mappingsCovered`, `tableEntriesAgree`) hold of the root because no walk
reads its translations or its top level. -/
def VSpaceRootNoTablePage (root : VSpaceRoot) : Prop :=
  root.tableBase = none

/-- **AN7-D.2.2 / WS-RC R3**: structural well-formedness predicate for a
    VSpaceRoot used at kernel boot.  Five conjuncts:

    - `asidBounded`: `asid.val ≤ asidPoolCount * asidPoolSize` (ARM64 reserves ASID=0 for
      the kernel address space, so ASID 0 is explicitly allowed).
    - `wxCompliant`: every mapping satisfies W^X.
    - `nonEmptyMappings`: at least one mapping is populated (an empty
      L1 table cannot serve the kernel's first instruction fetch after MMU
      enable, so an empty boot root is actively unsafe).
    - `paddrBounded`: every mapping's `paddr.toNat` fits within the
      Cortex-A76's 40-bit PA space (pa < `bootRootPaddrBound`).
    - `vaddrCanonical` (WS-RC R3 third-audit hardening): every mapping's
      virtual address fits within the ARMv8-A 48-bit canonical-form
      range (`vaddr.val < 2^48`). -/
def VSpaceRootWellFormed (root : VSpaceRoot) : Prop :=
  root.asid.val ≤ asidPoolCount * asidPoolSize ∧
  VSpaceRootWxCompliant root ∧
  root.mappings.size > 0 ∧
  VSpaceRootPaddrBounded root ∧
  VSpaceRootVaddrCanonical root ∧
  VSpaceRootTableRoom root ∧
  VSpaceRootNoTables root ∧
  VSpaceRootNoTablePage root

/-- **AN7-D.2.3**: The canonical RPi5 boot root satisfies per-root W^X.

    Proof strategy: reduce to `decide` on the concrete, finite list of
    stored permissions.  Every non-`none` entry's permissions component is
    one of `permsTextRX`, `permsDataRW`, or `permsMmioRW` — each wxCompliant
    by decidable reduction (proven above).  The `RHTable.fold` iterates
    only over actually-stored pairs, so the kernel can evaluate the
    statement in a bounded number of steps. -/
theorem rpi5BootVSpaceRoot_wxCompliant :
    VSpaceRootWxCompliant rpi5BootVSpaceRoot := by
  -- Convert to a decide-eligible statement: every value pair's permission
  -- component is wxCompliant.  The six inserts produce a finite .fold
  -- trace; each element is one of the three permission constants.
  unfold VSpaceRootWxCompliant
  decide

/-- **AN7-D.2.2**: The canonical RPi5 boot root's mapped physical
    addresses all fit within the Cortex-A76's 40-bit PA space.  Every base
    (kernel text 0x80000, data 0x180000, stack 0x200000, UART10 0x10_7D00_1000,
    GIC dist 0x10_7FFF_9000, GIC CPU 0x10_7FFF_A000) is below 2^37, well below
    `bootRootPaddrBound` = 2^40.  Discharged by `decide` on the finite six-element fold. -/
theorem rpi5BootVSpaceRoot_paddrBounded :
    VSpaceRootPaddrBounded rpi5BootVSpaceRoot := by
  unfold VSpaceRootPaddrBounded
  decide

/-- **WS-RC R3 (DEEP-BOOT-01) — third-audit hardening**: The canonical
    RPi5 boot root's mapped virtual addresses all fit within the
    ARMv8-A 48-bit canonical-form range.  `insertIdentity` constructs
    each vaddr from the matching paddr (`vaddr := VAddr.ofNat
    paddr.toNat`), so `paddr < 2^40 < 2^48` directly implies
    `vaddr < 2^48`.  Discharged by `decide` on the finite six-element
    fold. -/
theorem rpi5BootVSpaceRoot_vaddrCanonical :
    VSpaceRootVaddrCanonical rpi5BootVSpaceRoot := by
  unfold VSpaceRootVaddrCanonical
  decide

/-- **AN7-D.2.2 / WS-RC R3**: The canonical RPi5 boot root is well-formed
    (all five conjuncts hold). -/
theorem rpi5BootVSpaceRoot_wellFormed :
    VSpaceRootWellFormed rpi5BootVSpaceRoot := by
  refine ⟨?_, rpi5BootVSpaceRoot_wxCompliant, ?_,
          rpi5BootVSpaceRoot_paddrBounded,
          rpi5BootVSpaceRoot_vaddrCanonical, ?_, ?_⟩
  · -- asid = 0 ≤ asidPoolCount * asidPoolSize
    rw [rpi5BootVSpaceRoot_asid]
    exact Nat.zero_le _
  · -- mappings.size > 0 — six inserts were performed
    show rpi5BootVSpaceRoot.mappings.size > 0
    decide
  · -- six entries in sixteen slots, and no epoch recorded
    unfold VSpaceRootTableRoom
    exact ⟨by decide, by decide, RHTable.empty_vacant _ (by decide)⟩
  · -- `insertIdentity` writes the mappings alone
    exact ⟨rfl, rfl⟩

-- ============================================================================
-- AN7-D.2.4 — `bootSafeVSpaceRoot` + `rpi5BootVSpaceRoot_bootSafe`
-- ============================================================================

/-- **AN7-D.2.4 / WS-RC R3**: Per-VSpaceRoot boot-safety predicate.  A
    VSpaceRoot is boot-safe iff it is well-formed: ASID bounded, all
    mappings W^X compliant, at least one mapping present, all
    physical addresses fit within the Cortex-A76's 40-bit PA space, and
    all virtual addresses canonical (< 2^48; third-audit hardening).
    Callers that wish to admit VSpaceRoots in the
    `bootFromPlatformChecked` object sweep compose this predicate
    with the per-object `bootSafeObject` exclusion. -/
def bootSafeVSpaceRoot (root : VSpaceRoot) : Prop :=
  VSpaceRootWellFormed root

/-- **AN7-D.2.4**: The canonical RPi5 boot root is boot-safe.  Direct
    consequence of `rpi5BootVSpaceRoot_wellFormed`. -/
theorem rpi5BootVSpaceRoot_bootSafe :
    bootSafeVSpaceRoot rpi5BootVSpaceRoot :=
  rpi5BootVSpaceRoot_wellFormed

-- ============================================================================
-- AN7-D.2.6 (partial) — non-empty-config admit helper
-- ============================================================================

/-- **AN7-D.2.6 admit helper**: The boot VSpaceRoot can be admitted to a
    boot-safe object sweep by bridging to the per-object `bootSafeVSpaceRoot`
    predicate.  Callers that extend `bootFromPlatformChecked` to accept
    VSpaceRoots can use this witness as the refinement hypothesis.  The full
    cascade rewrite of `bootSafeObject` is tracked for AN9 hardware-binding
    closure (see `docs/REGISTERED_DEBT.md`'s workstream registry — DEF-P-L9 is
    closed by the LANDING of this module; the downstream sweep refinement
    remains a follow-up integration task cross-referenced in AN9-E). -/
theorem rpi5BootVSpaceRoot_admits_bootSafe :
    ∃ root, bootSafeVSpaceRoot root ∧ root.asid = ASID.ofNat 0 ∧
      root.mappings.size > 0 :=
  ⟨rpi5BootVSpaceRoot, rpi5BootVSpaceRoot_bootSafe, rpi5BootVSpaceRoot_asid,
    rpi5BootVSpaceRoot_wellFormed.2.2.1⟩

-- ============================================================================
-- WS-RC R3 (DEEP-BOOT-01) — Bool-valued boot-safety check
-- ============================================================================

/-- **WS-RC R3 (DEEP-BOOT-01)**: Bool-valued mirror of `bootSafeVSpaceRoot`,
    used by the runtime-decidable `bootSafeObjectCheck` sweep to admit
    well-formed boot VSpaceRoots into the initial object store.

    Returns `true` iff the five `VSpaceRootWellFormed` conjuncts hold:

    1. `asid.val ≤ asidPoolCount * asidPoolSize` — ASID within hardware bounds
       (ASID 0 is the kernel ASID and explicitly allowed).
    2. Every mapping satisfies `PagePermissions.wxCompliant` — no W+X
       page may be installed in a boot root.
    3. `mappings.size > 0` — the root must contain at least one mapping
       (an empty L1 table cannot serve the kernel's first instruction
       fetch after MMU enable).
    4. Every mapping's physical address fits within the Cortex-A76's 40-bit
       PA space (`paddr.toNat < bootRootPaddrBound`).
    5. **WS-RC R3 third-audit hardening** — every mapping's virtual
       address is canonical (`vaddr.val < 2^48`).  Non-canonical
       addresses fall in the ARMv8-A reserved gap `[2^48, 2^64 - 2^48)`
       and translation-fault on hardware before the kernel can
       intercept them.
    6. The mapping table has room and the epoch table is vacant
       (`VSpaceRootTableRoom`).
    7. **WS-SX SX53.2 part 3** — no intermediate table is installed
       (`VSpaceRootNoTables`): the kernel's root is named by no ASID.
    8. **WS-SX SX53.3 part 3.4** — no table page (`VSpaceRootNoTablePage`):
       no walk starts at the kernel's root.

    Companion equivalence theorem `bootSafeVSpaceRootCheck_iff` proves
    this Bool form coincides with the Prop-level `bootSafeVSpaceRoot`
    predicate, so callers in proof contexts can use either form. -/
def bootSafeVSpaceRootCheck (root : VSpaceRoot) : Bool :=
  decide (root.asid.val ≤ asidPoolCount * asidPoolSize) &&
  (root.mappings.fold true (fun acc _ entry => acc && entry.2.wxCompliant)) &&
  decide (root.mappings.size > 0) &&
  (root.mappings.fold true (fun acc _ entry => acc && decide (entry.1.toNat < bootRootPaddrBound))) &&
  (root.mappings.fold true (fun acc vaddr _ => acc && VAddr.isCanonical vaddr)) &&
  decide (root.mappings.size < root.mappings.capacity) && decide (4 ≤ root.mappings.capacity) &&
  root.mappingEpochs.vacant &&
  root.tables.isEmpty &&
  root.tableBase.isNone

/-- **WS-RC R3**: The Bool-valued check coincides with the Prop-level
    boot-safety predicate.  Both forms unfold to the same five
    decidable conjuncts. -/
theorem bootSafeVSpaceRootCheck_iff (root : VSpaceRoot) :
    bootSafeVSpaceRootCheck root = true ↔ bootSafeVSpaceRoot root := by
  unfold bootSafeVSpaceRootCheck bootSafeVSpaceRoot VSpaceRootWellFormed
    VSpaceRootWxCompliant VSpaceRootPaddrBounded VSpaceRootVaddrCanonical VSpaceRootTableRoom
    VSpaceRootNoTables VSpaceRootNoTablePage
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, List.isEmpty_iff, Option.isNone_iff_eq_none]

/-- **WS-SX SX53.2 part 3**: a root the check admits installs no table —
    the soundness of its seventh conjunct, read back through
    `bootSafeVSpaceRootCheck_iff`. -/
theorem bootSafeVSpaceRootCheck_noTables {root : VSpaceRoot}
    (h : bootSafeVSpaceRootCheck root = true) : root.tables = [] :=
  ((bootSafeVSpaceRootCheck_iff root).mp h).2.2.2.2.2.2.1

/-- **WS-SX SX53.3 part 3.4**: a root the check admits carries no table page —
the soundness of its eighth conjunct. -/
theorem bootSafeVSpaceRootCheck_noTablePage {root : VSpaceRoot}
    (h : bootSafeVSpaceRootCheck root = true) : root.tableBase = none :=
  ((bootSafeVSpaceRootCheck_iff root).mp h).2.2.2.2.2.2.2

/-- **WS-RC R3**: The canonical RPi5 boot root passes the Bool-valued
    boot-safety check.  Direct consequence of `rpi5BootVSpaceRoot_bootSafe`
    via the equivalence theorem. -/
theorem rpi5BootVSpaceRoot_bootSafeCheck :
    bootSafeVSpaceRootCheck rpi5BootVSpaceRoot = true :=
  (bootSafeVSpaceRootCheck_iff rpi5BootVSpaceRoot).mpr rpi5BootVSpaceRoot_bootSafe

-- ============================================================================
-- WS-BP BP3.2 — a configured (user) VSpace root at boot
-- ============================================================================

/-- **WS-BP BP3.2**: a VSpace root a boot configuration may install for a
    thread — the root task's, or any other boot thread's — as opposed to the
    binding's own boot root (`bootSafeVSpaceRoot`).

    Two conditions, and why each differs from the kernel root's:

    * **Its ASID is a user ASID**, `1 ≤ asid ≤ asidPoolCount * asidPoolSize`.  ASID 0 is the
      kernel's (`rpi5BootVSpaceRoot_asid`), and the boot refuses two roots on
      one ASID (`Boot.bootVSpaceAsidsDistinct`), so a user root on ASID 0 would
      be refused anyway; saying so here names the fault.
    * **It maps nothing.**  The kernel root must map something — an empty table
      cannot serve the first instruction fetch after the MMU is enabled — but a
      thread's address space is populated by the thread, from frames it retypes
      out of its own untypeds.  A configured mapping would name physical memory
      no boot check has placed: it could map the kernel image, or a frame an
      untyped also describes, and nothing here could see either.  Refusing every
      mapping is exact rather than conservative for the root task this
      configuration boots, which has no image to map until the bootable image
      exists, and a later cut that maps one widens this predicate with the
      placement check its frames need.

    WS-SX SX53.3 part 3.4: and every top-level entry is invalid, as the table
    page of a seL4 address space is zeroed when it is created; with no slot and
    no mapping, the root then meets every table fact the boot establishes. -/
def bootSafeUserVSpaceRoot (root : VSpaceRoot) : Prop :=
  0 < root.asid.val ∧ root.asid.val ≤ asidPoolCount * asidPoolSize ∧ root.mappings.size = 0 ∧
    root.tables = [] ∧ 4 ≤ root.mappings.capacity ∧ root.mappingEpochs.vacant = true ∧
    ∀ j, root.topEntries.entryIs j 0 0

/-- **WS-BP BP3.2**: the Bool form the boot's object sweep evaluates.

    **WS-BP BP7.1**: and it holds no intermediate table — a configured table slot
    would name a page-table object the boot does not create (the boot refuses
    memory-backed objects), so the walk would pass through memory nothing owns.
    Its *top-level* table page is placed by the configuration-level check
    (`Platform.Boot.bootRootTablesPlaced`), since whether two roots share a page
    is a question about the configuration, not about one root.

    **WS-SX SX53.3 part 3.4**: and its top-level entries are all invalid — the
    root holds no table, so a valid entry would name a table its slots do not,
    and the walk from its page would reach memory nothing owns.  Read in place
    (`TableEntries.allInvalid`); a proof about a concrete root reads its fresh
    entries through `bootSafeUserVSpaceRootCheck_of_freshTop`. -/
def bootSafeUserVSpaceRootCheck (root : VSpaceRoot) : Bool :=
  decide (0 < root.asid.val) && decide (root.asid.val ≤ asidPoolCount * asidPoolSize) &&
    decide (root.mappings.size = 0) && root.tables.isEmpty &&
    decide (4 ≤ root.mappings.capacity) && root.mappingEpochs.vacant &&
    root.topEntries.allInvalid

/-- **WS-BP BP3.2**: the Bool check decides the predicate. -/
theorem bootSafeUserVSpaceRootCheck_iff (root : VSpaceRoot) :
    bootSafeUserVSpaceRootCheck root = true ↔ bootSafeUserVSpaceRoot root := by
  unfold bootSafeUserVSpaceRootCheck bootSafeUserVSpaceRoot
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, List.isEmpty_iff,
    TableEntries.allInvalid_iff]

/-- **WS-SX SX53.3 part 3.4**: the check on a root built with fresh top
entries is its other conjuncts — the entries read through
`TableEntries.fresh_allInvalid`, so a proof about a concrete root decides the
rest without evaluating an entry array. -/
theorem bootSafeUserVSpaceRootCheck_of_freshTop {root : VSpaceRoot}
    (h : root.topEntries = TableEntries.fresh ()) :
    bootSafeUserVSpaceRootCheck root =
      (decide (0 < root.asid.val) && decide (root.asid.val ≤ asidPoolCount * asidPoolSize) &&
        decide (root.mappings.size = 0) && root.tables.isEmpty &&
        decide (4 ≤ root.mappings.capacity) && root.mappingEpochs.vacant) := by
  unfold bootSafeUserVSpaceRootCheck
  rw [h, TableEntries.fresh_allInvalid, Bool.and_true]

/-- **WS-BP BP3.2**: the kernel's own boot root is not a user root — its ASID
    is the kernel's.  So the two checks cannot be substituted for each other,
    and a configuration cannot pass the kernel's map off as a thread's. -/
theorem rpi5BootVSpaceRoot_not_bootSafeUser :
    bootSafeUserVSpaceRootCheck rpi5BootVSpaceRoot = false := by
  unfold bootSafeUserVSpaceRootCheck
  rw [rpi5BootVSpaceRoot_asid]
  decide

-- ============================================================================
-- WS-RC R3 — RHTable.invExt witness for the boot root's mappings
-- ============================================================================

/-- **WS-RC R3**: The canonical RPi5 boot root's `mappings` table satisfies
    `invExt` (Robin Hood load-factor + key uniqueness invariants).  Six
    sequential `RHTable.insert` operations starting from
    `RHTable.empty 16` preserve `invExt` at every step.  Discharged by
    chaining the empty-table base case with `insert_preserves_invExt`
    through each insertion. -/
theorem rpi5BootVSpaceRoot_mappings_invExt :
    rpi5BootVSpaceRoot.mappings.invExt := by
  unfold rpi5BootVSpaceRoot insertIdentity emptyBootRoot
  -- Six iterated `RHTable.insert` calls, each preserving `invExt`.
  -- Base case: empty table at capacity 16.
  exact RHTable.insert_preserves_invExt _ _ _ <|
        RHTable.insert_preserves_invExt _ _ _ <|
        RHTable.insert_preserves_invExt _ _ _ <|
        RHTable.insert_preserves_invExt _ _ _ <|
        RHTable.insert_preserves_invExt _ _ _ <|
        RHTable.insert_preserves_invExt _ _ _ <|
        RHTable.empty_invExt 16 (by omega)


-- ============================================================================
-- WS-BP BP3.5 — what a boot root's checks say about each mapping
-- ============================================================================

/-- **WS-BP BP3.5**: what the invariant bundle reads of a VSpace root the boot
    installs — every mapping W^X-compliant, below the ARMv8 LPA bound `2^52`
    (`boundedAddressTranslation`'s default), at a canonical virtual address.

    Both kinds of boot root satisfy it, for different reasons: the binding's
    because its checks say so of every mapping
    (`bootSafeVSpaceRoot_mappingsSafe`), a thread's because it maps nothing
    (`bootSafeUserVSpaceRoot_mappingsSafe`).  So the bundle's three
    per-mapping conjuncts are one argument over the boot state, not one per
    kind of root.

    **WS-SX SX5.3**: the tables' half asks the mapping table to have room and
    the mapping-epoch table to be well formed (`RHTable.invExtK`), not vacant:
    the root task's root, once the boot has built its IPC buffer, maps the
    buffer under epoch 0 (`Boot.rootServerVSpace`).  A configured root's vacant
    epoch table is a well-formed one (`VSpaceRootTableRoom.tablesWellFormed`). -/
def bootVSpaceRootMappingsSafe (root : VSpaceRoot) : Prop :=
  (∀ (v : VAddr) (p : PAddr) (perms : PagePermissions),
    root.mappings[v]? = some (p, perms) →
      perms.wxCompliant = true ∧ p.toNat < 2^52 ∧ v.isCanonical = true) ∧
  root.mappings.size < root.mappings.capacity ∧ 4 ≤ root.mappings.capacity ∧
    root.mappingEpochs.invExtK

/-- A root whose tables have room and whose epoch table is vacant has the tables'
    half of `bootVSpaceRootMappingsSafe`. -/
theorem VSpaceRootTableRoom.tablesWellFormed {root : VSpaceRoot} (h : VSpaceRootTableRoom root) :
    root.mappings.size < root.mappings.capacity ∧ 4 ≤ root.mappings.capacity ∧
      root.mappingEpochs.invExtK :=
  ⟨h.1, h.2.1, SeLe4n.Kernel.RobinHood.RHTable.vacant_invExtK _ h.2.2⟩

/-- **WS-BP BP3.5**: the binding's boot root satisfies the per-mapping facts —
    each of its three mapping checks is a fold, read back per lookup by
    `RHTable.fold_and_true_of_get?`, and the Cortex-A76's 40-bit physical address space
    lies below the LPA bound. -/
theorem bootSafeVSpaceRoot_mappingsSafe {root : VSpaceRoot}
    (h : bootSafeVSpaceRoot root) : bootVSpaceRootMappingsSafe root := by
  obtain ⟨_, hWx, _, hPa, hVa, hRoom, -⟩ := h
  refine ⟨?_, hRoom.tablesWellFormed⟩
  intro v p perms hMap
  rw [RHTable_getElem?_eq_get?] at hMap
  have hWx' := RHTable.fold_and_true_of_get? root.mappings
    (fun _ (entry : PAddr × PagePermissions) => entry.2.wxCompliant) hWx hMap
  have hPa' := RHTable.fold_and_true_of_get? root.mappings
    (fun _ (entry : PAddr × PagePermissions) => decide (entry.1.toNat < bootRootPaddrBound)) hPa hMap
  have hVa' := RHTable.fold_and_true_of_get? root.mappings
    (fun (vaddr : VAddr) (_ : PAddr × PagePermissions) => VAddr.isCanonical vaddr) hVa hMap
  simp only [decide_eq_true_eq, bootRootPaddrBound] at hPa'
  exact ⟨hWx', by omega, hVa'⟩

/-- **WS-BP BP3.5**: a thread's boot root satisfies the per-mapping facts
    vacuously — it maps nothing, and a well-formed empty table resolves no
    address. -/
theorem bootSafeUserVSpaceRoot_mappingsSafe {root : VSpaceRoot}
    (h : bootSafeUserVSpaceRoot root) (hExt : root.mappings.invExt) :
    bootVSpaceRootMappingsSafe root := by
  refine ⟨?_, by rw [h.2.2.1]; exact root.mappings.hCapPos, h.2.2.2.2.1,
    SeLe4n.Kernel.RobinHood.RHTable.vacant_invExtK _ h.2.2.2.2.2.1⟩
  intro v p perms hMap
  rw [RHTable_getElem?_eq_get?,
    RHTable.get?_none_of_size_zero root.mappings hExt h.2.2.1 v] at hMap
  cases hMap

end SeLe4n.Platform.RPi5.VSpaceBoot
