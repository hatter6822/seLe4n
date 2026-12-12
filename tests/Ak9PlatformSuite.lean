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
import SeLe4n.Platform.Boot
import SeLe4n.Platform.RPi5.Board
import SeLe4n.Platform.RPi5.Deployment
import SeLe4n.Platform.RPi5.MmioAdapter
import SeLe4n.Platform.RPi5.BootContract
import SeLe4n.Platform.RPi5.RuntimeContract
import SeLe4n.Platform.RPi5.VSpaceBoot
import SeLe4n.Platform.Sim.BootContract
import SeLe4n.Platform.DeviceTree
import SeLe4n.Platform.FFI
import SeLe4n.Platform.QemuVirt.KernelMain
import SeLe4n.Platform.QemuVirt.Exerciser
import SeLe4n.Testing.Helpers

/-! # AK9 Platform Regression Suite — Phase AK9 audit remediation

Runtime regression checks for the AK9 Platform / Boot / DTB / MMIO
audit findings of WS-AN (see the *Workstream registry* of
`docs/REGISTERED_DEBT.md`, closed at `v0.30.11`):

- **AK9-A (P-H01)** — `mmioRead32` / `mmioRead64` enforce 4/8-byte
  alignment AND region-local bounds.
- **AK9-B (P-H02)** — `BootBoundaryContract.objectStoreEmptyAtBoot`
  renamed field asserts empty object store at boot.
- **AK9-C (P-M01)**, restated by WS-ZA ZA6.32 — the boot binds no interrupt
  line, so a configured interrupt-handler capability is refused
  (`bootIssuesNoInterruptHandler`); handlers come from `seL4_IRQControl_Get`.
- **AK9-D (P-M02)** — `isDeviceRangeWithinRegion` tightens multi-byte
  write range to a single declared device region.
- **AK9-E (P-M03)** — `budgetSufficientCheck` fails closed on
  missing / wrong-variant SchedContext bindings.
- **AK9-F (P-M04/M05/M07)** — `classifyMemoryRegionChecked`,
  `applyMachineConfigChecked`, `findMemoryRegPropertyChecked`.
- **AK9-G (P-M06)** — `bootEnableInterruptsOp` mirrors HAL Phase 3.
-/

open SeLe4n
open SeLe4n.Model
open SeLe4n.Platform
open SeLe4n.Platform.RPi5
open SeLe4n.Platform.Boot
open SeLe4n.Platform.FFI
open SeLe4n.Testing

namespace SeLe4n.Testing.Ak9PlatformSuite

private def tag : String := "ak9-platform"

private def expect (label : String) (cond : Bool) : IO Unit :=
  expectCond tag label cond

-- ============================================================================
-- AK9-A: mmioRead32 / mmioRead64 alignment and range rejection
-- ============================================================================

/-- AK9-A: `mmioRead32` rejects a misaligned address with `.mmioUnaligned`. -/
def ak9a_01_mmioRead32_rejects_unaligned : IO Unit := do
  -- GIC distributor base + 2 is misaligned for a 32-bit read.
  let addr : PAddr := PAddr.ofNat (gicDistributorBase.toNat + 2)
  let st : SystemState := default
  -- Use the alignment predicate to drive the proof that this addr is unaligned.
  expect "AK9-A-01 mmioRead32 rejects unaligned"
    (match mmioRead32 addr st with
     | .error .mmioUnaligned => true
     | _ => false)

/-- AK9-A: `mmioRead64` rejects a misaligned address. -/
def ak9a_02_mmioRead64_rejects_unaligned : IO Unit := do
  let addr : PAddr := PAddr.ofNat (gicDistributorBase.toNat + 4)  -- 4-aligned, not 8
  let st : SystemState := default
  expect "AK9-A-02 mmioRead64 rejects unaligned"
    (match mmioRead64 addr st with
     | .error .mmioUnaligned => true
     | _ => false)

/-- AK9-A: `mmioRead32` rejects non-device addresses (e.g., RAM). -/
def ak9a_03_mmioRead32_rejects_ram : IO Unit := do
  -- An aligned address in the RAM region (base 0x0).
  let addr : PAddr := PAddr.ofNat 0x1000
  let st : SystemState := default
  expect "AK9-A-03 mmioRead32 rejects RAM address"
    (match mmioRead32 addr st with
     | .error .policyDenied => true
     | _ => false)

/-- AK9-A: `mmioRead32` succeeds on a valid GIC distributor address. -/
def ak9a_04_mmioRead32_accepts_gic : IO Unit := do
  let addr : PAddr := gicDistributorBase
  let st : SystemState := default
  expect "AK9-A-04 mmioRead32 accepts GIC distributor base"
    (match mmioRead32 addr st with
     | .ok _ => true
     | _ => false)

-- ============================================================================
-- AK9-D: isDeviceRangeWithinRegion region-local check
-- ============================================================================

/-- AK9-D: `isDeviceRangeWithinRegion` accepts a 4-byte range inside GIC dist. -/
def ak9d_01_range_within_gic_dist : IO Unit := do
  expect "AK9-D-01 4-byte range within GIC dist"
    (isDeviceRangeWithinRegion gicDistributorBase 4 = true)

/-- AK9-D: `isDeviceRangeWithinRegion` rejects a range that straddles the
    end of the RPi5 peripheral `.device` window into the unmapped space
    above it. The window is `[0x10_7C00_0000, 0x10_8000_0000)` in
    `rpi5MachineConfig.memoryMap` (the BCM2712 SoC-bus window); a read
    starting 4 bytes before the end would extend past it. -/
def ak9d_02_range_crosses_boundary : IO Unit := do
  -- Start 4 bytes before the window's end, ask for 16 bytes → crosses out.
  let addr : PAddr := PAddr.ofNat (socPeripheralBase.toNat + socPeripheralSize - 4)
  expect "AK9-D-02 cross-region range rejected"
    (isDeviceRangeWithinRegion addr 16 = false)

-- ============================================================================
-- AK9-B: objectStoreEmptyAtBoot rename
-- ============================================================================

/-- AK9-B: Sim boot contract's new-named predicate holds. -/
def ak9b_01_sim_objectStoreEmptyAtBoot : IO Unit := do
  -- The witness is a Prop — presence at compile-time is the check.
  let _ : Sim.simBootContract.objectStoreEmptyAtBoot :=
    Sim.simBootContract_objectStoreEmptyAtBoot_holds
  expect "AK9-B-01 sim objectStoreEmptyAtBoot" true

/-- AK9-B: RPi5 boot contract's new-named predicate holds. -/
def ak9b_02_rpi5_objectStoreEmptyAtBoot : IO Unit := do
  let _ : rpi5BootContract.objectStoreEmptyAtBoot :=
    rpi5BootContract_objectStoreEmptyAtBoot_holds
  expect "AK9-B-02 rpi5 objectStoreEmptyAtBoot" true

-- ============================================================================
-- AK9-C / WS-ZA ZA6.32: the boot issues no interrupt handler
-- ============================================================================

private def minimalNotif : Notification :=
  { state := .idle }

private def mkNotifObjectEntry (oid : ObjId) : ObjectEntry :=
  { id := oid
    obj := .notification minimalNotif
    hSlots := fun cn h => by cases h
    hMappings := fun vs h => by cases h }

/-- A CNode holding an interrupt-handler capability for line 40. -/
private def mkHandlerCNodeEntry (oid : ObjId) : ObjectEntry :=
  { id := oid
    obj := .cnode (CNode.ofList 1
      [(Slot.ofNat 0, { target := .irqHandler 40, rights := AccessRightSet.ofList [.write] })])
    hSlots := fun _ h => by cases h; exact CNode.slotsUnique_holds _
    hMappings := fun _ h => nomatch h }

/-- An empty configuration issues no handler. -/
def bootHandlerCheckAcceptsEmptyConfig : IO Unit := do
  let cfg : PlatformConfig := { initialObjects := [] }
  expect "AK9-C-01 empty config issues no handler"
    (bootIssuesNoInterruptHandler cfg = true)

/-- A notification is not a handler: the configuration is accepted. -/
def bootHandlerCheckAcceptsNotification : IO Unit := do
  let cfg : PlatformConfig := { initialObjects := [mkNotifObjectEntry (ObjId.ofNat 10)] }
  expect "AK9-C-02 a notification is accepted"
    (bootIssuesNoInterruptHandler cfg = true)

/-- A configured interrupt-handler capability is refused. -/
def bootHandlerCheckRefusesHandlerCapability : IO Unit := do
  let cfg : PlatformConfig := { initialObjects := [mkHandlerCNodeEntry (ObjId.ofNat 10)] }
  expect "AK9-C-03 a configured handler capability is refused"
    (bootIssuesNoInterruptHandler cfg = false)

-- ============================================================================
-- AK9-F: classifyMemoryRegionChecked + applyMachineConfigChecked
--         + findMemoryRegPropertyChecked
-- ============================================================================

/-- AK9-F (P-M04): Empty platform map → `classifyMemoryRegionChecked` = none. -/
def ak9f_01_classify_empty_map : IO Unit := do
  let fdtRegion : FdtMemoryRegion := { base := 0x1000, size := 0x1000 }
  expect "AK9-F-01 classifyChecked empty map rejected"
    (classifyMemoryRegionChecked fdtRegion [] = none)

/-- AK9-F (P-M04): Non-empty map with address unmapped → none. -/
def ak9f_02_classify_unmapped : IO Unit := do
  let fdtRegion : FdtMemoryRegion := { base := 0xDEAD_0000, size := 0x1000 }
  let pm : List MemoryRegion :=
    [{ base := (SeLe4n.PAddr.ofNat 0x0), size := 0x1000, kind := .ram }]
  expect "AK9-F-02 classifyChecked unmapped rejected"
    (classifyMemoryRegionChecked fdtRegion pm = none)

/-- AK9-F (P-M04): Non-empty map with address in region → some kind. -/
def ak9f_03_classify_mapped : IO Unit := do
  let fdtRegion : FdtMemoryRegion := { base := 0x500, size := 0x100 }
  let pm : List MemoryRegion :=
    [{ base := (SeLe4n.PAddr.ofNat 0x0), size := 0x1000, kind := .ram }]
  expect "AK9-F-03 classifyChecked mapped returns kind"
    (classifyMemoryRegionChecked fdtRegion pm = some .ram)

/-- AK9-F (P-M05): `applyMachineConfigChecked` rejects malformed config
    (physicalAddressWidth = 0 fails MachineConfig.wellFormed). -/
def ak9f_04_applyMachineConfigChecked_rejects_zero_pa : IO Unit := do
  let ist : IntermediateState := (mkEmptyIntermediateState ())
  let bad : MachineConfig := { defaultMachineConfig with physicalAddressWidth := 0 }
  let result := applyMachineConfigChecked ist bad
  expect "AK9-F-04 applyChecked rejects PA width = 0"
    (match result with | .error _ => true | _ => false)

/-- AK9-F (P-M05): `applyMachineConfigChecked` rejects `physicalAddressWidth > 52`. -/
def ak9f_05_applyMachineConfigChecked_rejects_pa_over_52 : IO Unit := do
  let ist : IntermediateState := (mkEmptyIntermediateState ())
  let bad : MachineConfig := { defaultMachineConfig with physicalAddressWidth := 64 }
  let result := applyMachineConfigChecked ist bad
  expect "AK9-F-05 applyChecked rejects PA width > 52"
    (match result with | .error _ => true | _ => false)

/-- AK9-F (P-M05): `applyMachineConfigChecked` accepts default config. -/
def ak9f_06_applyMachineConfigChecked_accepts_default : IO Unit := do
  let ist : IntermediateState := (mkEmptyIntermediateState ())
  let result := applyMachineConfigChecked ist defaultMachineConfig
  expect "AK9-F-06 applyChecked accepts defaultMachineConfig"
    (match result with | .ok _ => true | _ => false)

-- ============================================================================
-- AK9-G: bootEnableInterruptsOp mirrors HAL Phase 3
-- ============================================================================

/-- AK9-G: `bootEnableInterruptsOp` sets interruptsEnabled = true. -/
def ak9g_01_enables_interrupts : IO Unit := do
  let ist := bootFromPlatform { initialObjects := [] }
  let after := bootEnableInterruptsOp ist
  expect "AK9-G-01 bootEnableInterruptsOp enables IRQs"
    (after.state.machine.interruptsEnabled = true)

/-- AK9-G: Default `bootFromPlatform` leaves interrupts disabled. -/
def ak9g_02_default_disabled : IO Unit := do
  let ist := bootFromPlatform { initialObjects := [] }
  expect "AK9-G-02 bootFromPlatform default disabled"
    (ist.state.machine.interruptsEnabled = false)

/-- AK9-G: Full HAL-parity boot yields interrupts enabled. -/
def ak9g_03_withInterrupts_enables : IO Unit := do
  let ist := bootFromPlatformWithInterrupts { initialObjects := [] }
  expect "AK9-G-03 bootFromPlatformWithInterrupts enables IRQs"
    (ist.state.machine.interruptsEnabled = true)

-- ============================================================================
-- End-to-end: bootFromPlatformChecked wires AK9-C, AK9-F, AK9-G together
-- ============================================================================

/-- AK9-C (end-to-end, WS-ZA ZA6.32): `bootFromPlatformChecked` REJECTS a
    config that issues an interrupt-handler capability, with that conjunct's
    diagnostic. This exercises the full production check chain, not just the
    predicate. -/
def checkedBootRefusesHandlerCapability : IO Unit := do
  let cfg : PlatformConfig := { initialObjects := [mkHandlerCNodeEntry (ObjId.ofNat 10)] }
  expect "AK9-CE-01 checked boot rejects a configured handler capability"
    (match bootFromPlatformChecked cfg with
     | .error e => e == bootInterruptHandlerBootError
     | .ok _ => false)

/-- AK9-F (end-to-end): `bootFromPlatformChecked` REJECTS a config whose
    `machineConfig.physicalAddressWidth` exceeds 52. -/
def ak9fe_01_checked_boot_rejects_pa_over_52 : IO Unit := do
  let cfg : PlatformConfig :=
    { initialObjects := [],
      machineConfig := { defaultMachineConfig with physicalAddressWidth := 64 } }
  expect "AK9-FE-01 checked boot rejects PA width > 52"
    (match bootFromPlatformChecked cfg with
     | .error _ => true
     | .ok _ => false)

/-- AK9-F (end-to-end): `bootFromPlatformChecked` REJECTS a config with a
    malformed MachineConfig (page size 0 fails `wellFormed`). -/
def ak9fe_02_checked_boot_rejects_malformed_machine_config : IO Unit := do
  let cfg : PlatformConfig :=
    { initialObjects := [],
      machineConfig := { defaultMachineConfig with pageSize := 0 } }
  expect "AK9-FE-02 checked boot rejects malformed MachineConfig"
    (match bootFromPlatformChecked cfg with
     | .error _ => true
     | .ok _ => false)

/-- AK9-G (end-to-end): `bootFromPlatformChecked` emits a state with
    interrupts enabled on successful boot. -/
def ak9ge_01_checked_boot_enables_interrupts : IO Unit := do
  let cfg : PlatformConfig := { initialObjects := [] }
  let ok : Bool :=
    match bootFromPlatformChecked cfg with
    | .ok ist => ist.state.machine.interruptsEnabled
    | .error _ => false
  expect "AK9-GE-01 checked boot enables interrupts" ok

-- ============================================================================
-- AK9-A: mmioReadByte rename + backwards-compat alias
-- ============================================================================

/-- AK9-A: The primary `mmioReadByte` function accepts a valid UART address. -/
def ak9a_05_mmioReadByte_accepts_uart : IO Unit := do
  let addr : PAddr := uart0Base
  let st : SystemState := default
  expect "AK9-A-05 mmioReadByte accepts UART base"
    (match mmioReadByte addr st with
     | .ok _ => true
     | _ => false)

-- ============================================================================
-- AK9-A: positive correctness theorems
-- ============================================================================

/-- AK9-A: `mmioRead32` produces a success outcome at a valid GIC-400
    distributor address (the positive theorem existence witness is
    exercised at runtime). -/
def ak9a_07_mmioRead32_positive_success : IO Unit := do
  let addr : PAddr := gicDistributorBase
  let st : SystemState := default
  expect "AK9-A-07 mmioRead32 positive success at GIC dist"
    (match mmioRead32 addr st with
     | .ok _ => true
     | _ => false)

/-- AK9-A: `mmioRead64` positive success at an 8-byte aligned GIC-CPU address. -/
def ak9a_08_mmioRead64_positive_success : IO Unit := do
  let addr : PAddr := gicCpuInterfaceBase  -- 0x10_7FFF_A000 is 8-byte aligned
  let st : SystemState := default
  expect "AK9-A-08 mmioRead64 positive success at GIC CPU iface"
    (match mmioRead64 addr st with
     | .ok _ => true
     | _ => false)

-- ============================================================================
-- AK9-H P-L2: readCStringChecked
-- ============================================================================

/-- AK9-H (P-L2): Out-of-bounds offset rejected with `.malformedBlob`. -/
def ak9h_01_readCStringChecked_rejects_oob : IO Unit := do
  let blob : ByteArray := ByteArray.mk #[0x41, 0x42, 0x00]  -- "AB\0"
  let result := readCStringChecked blob 100 256
  expect "AK9-H-01 readCStringChecked rejects OOB"
    (match result with
     | .error .malformedBlob => true
     | _ => false)

/-- AK9-H (P-L2): Fuel = 0 rejected with `.fuelExhausted`. -/
def ak9h_02_readCStringChecked_rejects_fuel_zero : IO Unit := do
  let blob : ByteArray := ByteArray.mk #[0x41, 0x42, 0x00]
  let result := readCStringChecked blob 0 0
  expect "AK9-H-02 readCStringChecked rejects fuel 0"
    (match result with
     | .error .fuelExhausted => true
     | _ => false)

/-- AK9-H (P-L2): Valid null-terminated string returns `.ok` with the string. -/
def ak9h_03_readCStringChecked_ok : IO Unit := do
  let blob : ByteArray := ByteArray.mk #[0x41, 0x42, 0x00, 0x00]  -- "AB\0\0"
  let result := readCStringChecked blob 0 256
  expect "AK9-H-03 readCStringChecked accepts valid string"
    (match result with
     | .ok (s, _) => s == "AB"
     | _ => false)

/-- AK9-H (P-L2): String without null terminator exhausts fuel. -/
def ak9h_04_readCStringChecked_fuel_exhausted_on_unterminated : IO Unit := do
  -- A blob with no null byte within the first 3 bytes and fuel=2 forces
  -- the fuel to reach 0 before finding a terminator.
  let blob : ByteArray := ByteArray.mk #[0x41, 0x42, 0x43]
  let result := readCStringChecked blob 0 2
  expect "AK9-H-04 readCStringChecked fuel exhausted on unterminated"
    (match result with
     | .error .fuelExhausted => true
     | _ => false)

-- ============================================================================
-- AN7-D.2 (PLT-M02/PLT-M03): RPi5 boot VSpaceRoot + DEF-P-L9 closure
-- ============================================================================

/-- AN7-D.2.8: `rpi5BootVSpaceRoot` is well-formed (ASID bounded, every
    mapping W^X, non-empty). -/
def an7d2_01_rpi5BootVSpaceRoot_wellFormed : IO Unit := do
  -- The theorem is discharged at compile time by `decide`; we exercise it
  -- by asserting every projected conjunct holds.  Failure at any one of
  -- these assertions surfaces a regression in either the boot root
  -- definition or the `wellFormed` predicate.
  expect "AN7-D.2-01 boot VSpaceRoot asid = 0"
    (RPi5.VSpaceBoot.rpi5BootVSpaceRoot.asid.val == 0)
  expect "AN7-D.2-01 boot VSpaceRoot mappings non-empty"
    (decide (RPi5.VSpaceBoot.rpi5BootVSpaceRoot.mappings.size > 0))
  -- Witness all three mapping permissions are wxCompliant by spot-check.
  expect "AN7-D.2-01 permsTextRX wxCompliant"
    (RPi5.VSpaceBoot.permsTextRX.wxCompliant)
  expect "AN7-D.2-01 permsDataRW wxCompliant"
    (RPi5.VSpaceBoot.permsDataRW.wxCompliant)
  expect "AN7-D.2-01 permsMmioRW wxCompliant"
    (RPi5.VSpaceBoot.permsMmioRW.wxCompliant)

/-- AN7-D.2.8: `rpi5BootVSpaceRoot` satisfies the per-root W^X predicate.
    A regression that introduces a W+X mapping (e.g., by flipping a
    permission constant to `execute := true, write := true`) fails
    `decide` at module compile time AND trips this runtime assertion. -/
def an7d2_02_rpi5BootVSpaceRoot_wxCompliant : IO Unit := do
  -- At runtime we can't directly evaluate the fold (it's decidable at
  -- compile time via `decide`).  We instead exercise it by inspecting the
  -- specific permissions used in the boot root and asserting they are
  -- wxCompliant one-by-one.  This anchors the three permission constants
  -- to their W^X witnesses.
  let allCompliant :=
    RPi5.VSpaceBoot.permsTextRX.wxCompliant &&
    RPi5.VSpaceBoot.permsDataRW.wxCompliant &&
    RPi5.VSpaceBoot.permsMmioRW.wxCompliant
  expect "AN7-D.2-02 all boot permissions wxCompliant" allCompliant
  -- Specific negative: permsTextRX must NOT have write flag
  expect "AN7-D.2-02 permsTextRX not writable"
    (!RPi5.VSpaceBoot.permsTextRX.write)
  -- Specific negative: permsDataRW must NOT have execute flag
  expect "AN7-D.2-02 permsDataRW not executable"
    (!RPi5.VSpaceBoot.permsDataRW.execute)
  -- Specific negative: permsMmioRW must NOT have execute or cacheable
  expect "AN7-D.2-02 permsMmioRW not executable"
    (!RPi5.VSpaceBoot.permsMmioRW.execute)
  expect "AN7-D.2-02 permsMmioRW not cacheable"
    (!RPi5.VSpaceBoot.permsMmioRW.cacheable)

/-- AN7-D.2.8: The boot VSpaceRoot's MMIO mappings cover the three
    canonical BCM2712 device regions.  A regression that drops (e.g.) the
    GIC CPU interface mapping breaks kernel boot on real silicon. -/
def an7d2_03_rpi5BootVSpaceRoot_covers_mmio_regions : IO Unit := do
  -- The boot root's mappings must cover UART0, GIC distributor, GIC CPU
  -- interface at their identity physical addresses.  We spot-check via
  -- RHTable.get? on each PAddr's corresponding VAddr.
  let uartVaddr : VAddr := VAddr.ofNat uart0Base.toNat
  let gicDistVaddr : VAddr := VAddr.ofNat gicDistributorBase.toNat
  let gicCpuVaddr : VAddr := VAddr.ofNat gicCpuInterfaceBase.toNat
  let root := RPi5.VSpaceBoot.rpi5BootVSpaceRoot
  expect "AN7-D.2-03 boot root maps UART0"
    (root.mappings[uartVaddr]?.isSome)
  expect "AN7-D.2-03 boot root maps GIC distributor"
    (root.mappings[gicDistVaddr]?.isSome)
  expect "AN7-D.2-03 boot root maps GIC CPU interface"
    (root.mappings[gicCpuVaddr]?.isSome)
  -- Each MMIO mapping should have the `permsMmioRW` permissions (not
  -- executable, not cacheable).
  match root.mappings[uartVaddr]? with
  | some (_, perms) =>
    expect "AN7-D.2-03 UART perms = permsMmioRW"
      (decide (perms = RPi5.VSpaceBoot.permsMmioRW))
  | none =>
    expect "AN7-D.2-03 UART mapping present (unreachable if prior assert holds)" false

/-- AN7-D.2.8 (audit remediation): The boot VSpaceRoot's `paddrBounded`
    conjunct witnesses that every mapped PA fits the BCM2712 44-bit PA
    range.  A regression that adds a PA ≥ 2^44 would fail `decide` on
    the aggregated fold and this runtime test would detect the lapse
    by spot-checking the six known bases. -/
def an7d2_04_rpi5BootVSpaceRoot_paddrBounded : IO Unit := do
  -- Every known base address is below 2^44 = 0x100000000000.
  let twoPow44 : Nat := 0x100000000000
  expect "AN7-D.2-04 kernelTextBase < 2^44"
    (decide (RPi5.VSpaceBoot.kernelTextBase.toNat < twoPow44))
  expect "AN7-D.2-04 kernelDataBase < 2^44"
    (decide (RPi5.VSpaceBoot.kernelDataBase.toNat < twoPow44))
  expect "AN7-D.2-04 kernelStackBase < 2^44"
    (decide (RPi5.VSpaceBoot.kernelStackBase.toNat < twoPow44))
  expect "AN7-D.2-04 uart0Base < 2^44"
    (decide (uart0Base.toNat < twoPow44))
  expect "AN7-D.2-04 gicDistributorBase < 2^44"
    (decide (gicDistributorBase.toNat < twoPow44))
  expect "AN7-D.2-04 gicCpuInterfaceBase < 2^44"
    (decide (gicCpuInterfaceBase.toNat < twoPow44))

-- ============================================================================
-- AN7-D.5 (PLT-M06): extractPeripherals recursive walk tests
-- ============================================================================

/-- Helper: build a 16-byte big-endian `reg` property encoding
    (base, size) as two 64-bit big-endian values.  Used by the
    depth-3+ DTB peripheral-walk tests below. -/
private def mkRegProperty (base size : UInt64) : ByteArray :=
  let baseBytes : Array UInt8 :=
    #[ ((base >>> 56) &&& 0xFF).toUInt8
     , ((base >>> 48) &&& 0xFF).toUInt8
     , ((base >>> 40) &&& 0xFF).toUInt8
     , ((base >>> 32) &&& 0xFF).toUInt8
     , ((base >>> 24) &&& 0xFF).toUInt8
     , ((base >>> 16) &&& 0xFF).toUInt8
     , ((base >>> 8)  &&& 0xFF).toUInt8
     , ( base         &&& 0xFF).toUInt8 ]
  let sizeBytes : Array UInt8 :=
    #[ ((size >>> 56) &&& 0xFF).toUInt8
     , ((size >>> 48) &&& 0xFF).toUInt8
     , ((size >>> 40) &&& 0xFF).toUInt8
     , ((size >>> 32) &&& 0xFF).toUInt8
     , ((size >>> 24) &&& 0xFF).toUInt8
     , ((size >>> 16) &&& 0xFF).toUInt8
     , ((size >>> 8)  &&& 0xFF).toUInt8
     , ( size         &&& 0xFF).toUInt8 ]
  ByteArray.mk (baseBytes ++ sizeBytes)

/-- Helper: make an `FdtNode` with `reg` + `compatible` properties. -/
private def mkPeripheral (name : String) (base : UInt64)
    (children : List FdtNode := []) : FdtNode :=
  { name
    properties :=
      [ { name := "reg", value := mkRegProperty base 0x1000 }
      , { name := "compatible", value := ByteArray.mk #[0x61, 0x72, 0x6D, 0x00] } ]  -- "arm\0"
    children }

/-- **PR #892 review round 5**: one `ranges` triple, in the 2/2/2 cell widths
this suite's `reg` helper already writes — child base, parent base, length. -/
private def mkRangesProperty (childBase parentBase length : UInt64) : ByteArray :=
  (mkRegProperty childBase parentBase) ++ (mkRegProperty length 0).extract 0 8

/-- **PR #892 review round 5 audit**: a one-cell property value, big-endian —
what `#address-cells` and `#size-cells` carry. -/
private def mkCellProperty (n : UInt32) : ByteArray :=
  ByteArray.mk
    #[ ((n >>> 24) &&& 0xFF).toUInt8
     , ((n >>> 16) &&& 0xFF).toUInt8
     , ((n >>> 8)  &&& 0xFF).toUInt8
     , ( n         &&& 0xFF).toUInt8 ]

/-- **PR #892 review round 5**: a bus node — a peripheral that also translates
its children's addresses through `ranges`.

It declares `#address-cells` and `#size-cells`, as a real bus node does: the
specification's defaults are 2 and **1**, so a bus whose children carry a
two-cell size must say so.  The fixture used to declare neither and rely on this
parser defaulting `#size-cells` to 2, which was itself a divergence from the
specification and from the Rust walker reading the same blob. -/
private def mkBus (name : String) (base : UInt64)
    (ranges : ByteArray) (children : List FdtNode := []) : FdtNode :=
  { name
    properties :=
      [ { name := "reg", value := mkRegProperty base 0x1000 }
      , { name := "compatible", value := ByteArray.mk #[0x61, 0x72, 0x6D, 0x00] }  -- "arm\0"
      , { name := "#address-cells", value := mkCellProperty 2 }
      , { name := "#size-cells", value := mkCellProperty 2 }
      , { name := "ranges", value := ranges } ]
    children }

/-- **PR #892 review round 5**: a node the firmware marked unavailable. -/
private def withStatus (node : FdtNode) (status : String) : FdtNode :=
  { node with
    properties := node.properties ++
      [ { name := "status"
          value := ByteArray.mk ((status.toList.map (fun c => UInt8.ofNat c.toNat)).toArray.push 0) } ] }

/-- AN7-D.5: `extractPeripherals` discovers peripherals at depth 3+ via
    the new recursive walk.  The previous 2-level walk (pre-AN7-D.5)
    would have missed the `level3-device` in this synthetic tree; the
    new recursive form finds it.

    **PR #892 review round 5**: the buses now carry `ranges`, and the addresses
    asserted are the **translated** ones.  Devicetree Specification v0.4 §2.3.8:
    a child's `reg` is in its parent bus's address space, and only `ranges` maps
    that space into the parent's.  This fixture used to give the buses no
    `ranges` at all and expect the children discovered at their raw addresses —
    which is what the walk did, and which is what the finding is about: a
    child-relative number reported as a physical one.  The nested devices are
    still discovered, at the addresses the translation gives them; the
    `ranges`-less case is its own test below. -/
def an7d5_01_extractPeripherals_depth3_discovery : IO Unit := do
  -- Build a depth-3 tree in which each bus translates its children, and the
  -- windows compose — level2's output has to land inside level1's window, which
  -- is the whole point of composing rather than applying the nearest `ranges`:
  --   level1-bus (depth 1)  reg 0x1000_0000; child [0, 0x2_0000_0000) → 0x1_0000_0000
  --     └─ level2-controller (depth 2)  reg 0x2000_0000 → 0x1_2000_0000
  --         child [0, 0x1_0000_0000) → 0x4000_0000 (in level1's child space)
  --         └─ level3-device (depth 3)  reg 0x3000_0000 → 0x7000_0000 → 0x1_7000_0000
  let deepTree : List FdtNode := [
    mkBus "level1-bus" 0x10000000 (mkRangesProperty 0 0x100000000 0x200000000) [
      mkBus "level2-controller" 0x20000000 (mkRangesProperty 0 0x40000000 0x100000000) [
        mkPeripheral "level3-device" 0x30000000 []
      ]
    ]
  ]
  let devices := extractPeripherals deepTree 1024
  -- All three levels should be discovered
  expect "AN7-D.5-01 level1-bus discovered"
    (devices.any (fun d => d.name == "level1-bus"))
  expect "AN7-D.5-01 level2-controller discovered"
    (devices.any (fun d => d.name == "level2-controller"))
  expect "AN7-D.5-01 level3-device discovered"
    (devices.any (fun d => d.name == "level3-device"))
  expect "AN7-D.5-01 exactly 3 devices total"
    (decide (devices.length = 3))
  -- The top-level bus is in the CPU's own space; the nested ones are translated
  -- once and twice.  A walk that reported raw child addresses would put
  -- level2-controller at 0x2000_0000 and level3-device at 0x3000_0000.
  expect "AN7-D.5-01 level1-bus keeps its physical address"
    (devices.any (fun d => d.name == "level1-bus" && d.base.toNat == 0x10000000))
  expect "AN7-D.5-01 level2-controller is translated once"
    (devices.any (fun d => d.name == "level2-controller" && d.base.toNat == 0x120000000))
  expect "AN7-D.5-01 level3-device is translated twice"
    (devices.any (fun d => d.name == "level3-device" && d.base.toNat == 0x170000000))
  expect "NEGATIVE AN7-D.5-01 no device keeps an untranslated child address"
    (!devices.any (fun d => d.base.toNat == 0x20000000 || d.base.toNat == 0x30000000))

/-- **PR #892 review round 5**: a bus with **no** `ranges` maps nothing into its
parent, so its children have no physical address and are not peripherals of this
machine (Devicetree Specification v0.4 §2.3.8).  The bus itself is still
discovered — it has an address in *its* parent's space. -/
def review5_bus_without_ranges_hides_its_children : IO Unit := do
  let tree : List FdtNode := [
    mkPeripheral "opaque-bus" 0x10000000 [
      mkPeripheral "unreachable-device" 0x20000000 []
    ]
  ]
  let devices := extractPeripherals tree 1024
  expect "review5 the bus itself is discovered"
    (devices.any (fun d => d.name == "opaque-bus"))
  expect "NEGATIVE review5 a child of a ranges-less bus is not discovered"
    (!devices.any (fun d => d.name == "unreachable-device"))
  expect "review5 exactly one device"
    (decide (devices.length = 1))

/-- **PR #892 review round 5**: an **empty** `ranges` is the identity mapping —
the child address space *is* the parent's — so a child keeps its own address. -/
def review5_empty_ranges_is_the_identity : IO Unit := do
  let tree : List FdtNode := [
    mkBus "transparent-bus" 0x10000000 (ByteArray.mk #[]) [
      mkPeripheral "child" 0x20000000 []
    ]
  ]
  let devices := extractPeripherals tree 1024
  expect "review5 a child under an empty ranges keeps its address"
    (devices.any (fun d => d.name == "child" && d.base.toNat == 0x20000000))

/-- **PR #892 review round 7**: a `ranges` this parser cannot read whole maps
**nothing**, so a child that falls in its first, complete window is not
discovered either.

The fixture keeps a complete translation entry and appends a truncated tail —
the preserving mutation for a whole-tuple refusal — and puts the peripheral
inside the *complete* entry's window, which is exactly the shape that satisfied
`deviceTreeCoversMmioRegions` and let the RPi5 bridge bind a malformed blob.
It is the unswept sibling of the memory-`reg` refusal
(`extractMemoryRegionsChecked`) that the `v0.34.115` audit added. -/
def review7_partial_ranges_tuple_maps_nothing : IO Unit := do
  -- One complete (child, parent, length) tuple at 2/2/2 cells = 24 bytes, then
  -- eight trailing bytes that begin a second tuple and do not finish it.
  let completeEntry := mkRangesProperty 0 0x100000000 0x200000000
  let truncated := completeEntry ++ (mkRegProperty 0 0).extract 0 8
  let tree : List FdtNode := [
    mkBus "ragged-bus" 0x10000000 truncated [
      mkPeripheral "inside-first-window" 0x20000000 []
    ]
  ]
  expect "review7 the complete prefix alone is a usable translation"
    ((extractPeripherals [mkBus "ok-bus" 0x10000000 completeEntry
        [mkPeripheral "inside-first-window" 0x20000000 []]] 1024).any
      (fun d => d.name == "inside-first-window"))
  expect "NEGATIVE review7 a ranges with a partial tuple maps nothing"
    (!(extractPeripherals tree 1024).any (fun d => d.name == "inside-first-window"))
  expect "review7 the bus itself is still discovered"
    ((extractPeripherals tree 1024).any (fun d => d.name == "ragged-bus"))

/-- **PR #892 review round 5**: an address outside every `ranges` window has no
translation, so the node is not reported at all rather than reported raw. -/
def review5_untranslatable_address_is_refused : IO Unit := do
  let tree : List FdtNode := [
    mkBus "narrow-bus" 0x10000000 (mkRangesProperty 0 0x100000000 0x1000) [
      mkPeripheral "outside-window" 0x20000000 []
    ]
  ]
  let devices := extractPeripherals tree 1024
  expect "NEGATIVE review5 an untranslatable child is not discovered"
    (!devices.any (fun d => d.name == "outside-window"))

/-- **PR #892 review round 5**: a node the firmware marked `disabled` is
hardware that is not there, and the classifier drops it — the Lean twin of the
round-4 `status` filter in the Rust `/memory` walker (retired at WS-BP BP2.6).
`okay` and `ok` are
the two operational spellings; every other value withholds the node. -/
def review5_disabled_peripheral_is_not_discovered : IO Unit := do
  let disabled := extractPeripherals
    [withStatus (mkPeripheral "uart" 0x10000000 []) "disabled"] 1024
  expect "NEGATIVE review5 a disabled peripheral is not discovered"
    (!disabled.any (fun d => d.name == "uart"))
  for status in ["okay", "ok"] do
    let operational := extractPeripherals
      [withStatus (mkPeripheral "uart" 0x10000000 []) status] 1024
    expect "review5 an explicitly operational peripheral is discovered"
      (operational.any (fun d => d.name == "uart"))
  for status in ["reserved", "fail", "fail-ecc", "okay-ish"] do
    let withheld := extractPeripherals
      [withStatus (mkPeripheral "uart" 0x10000000 []) status] 1024
    expect "NEGATIVE review5 a non-operational status withholds the peripheral"
      (!withheld.any (fun d => d.name == "uart"))
  -- An absent `status` is `okay`, which is what every other fixture relies on.
  expect "review5 an absent status is operational"
    ((extractPeripherals [mkPeripheral "uart" 0x10000000 []] 1024).any
      (fun d => d.name == "uart"))

/-- AN7-D.5: The walk terminates at `fuel = 0` regardless of tree depth. -/
def an7d5_02_extractPeripherals_zero_fuel_collapses : IO Unit := do
  let deepTree : List FdtNode := [
    mkPeripheral "top" 0x1000 [
      mkPeripheral "middle" 0x2000 [
        mkPeripheral "bottom" 0x3000 []
      ]
    ]
  ]
  let devices := extractPeripherals deepTree 0
  expect "AN7-D.5-02 zero-fuel returns empty list"
    (decide (devices.length = 0))

/-- AN7-D.5: The walk correctly skips nodes lacking `reg` or
    `compatible` properties. -/
def an7d5_03_extractPeripherals_skips_incomplete_nodes : IO Unit := do
  -- Node without any properties (no reg, no compatible) — should be skipped
  let incompleteNode : FdtNode :=
    { name := "no-props", properties := [], children := [] }
  let devices := extractPeripherals [incompleteNode] 1024
  expect "AN7-D.5-03 incomplete node skipped"
    (decide (devices.length = 0))

/-- AN7-D.5: The walk correctly excludes `memory@*` / `cpus` / `chosen`
    nodes from peripheral classification, even at deep nesting. -/
def an7d5_04_extractPeripherals_excludes_reserved_names : IO Unit := do
  -- Reserved-name nodes should NOT be reported as peripherals
  let treeWithReserved : List FdtNode := [
    mkPeripheral "legit-device" 0x10000 [],
    -- Even with proper reg+compatible, these names are excluded by classifier
    { name := "memory@0"
      properties :=
        [ { name := "reg", value := mkRegProperty 0x20000 0x1000 }
        , { name := "compatible", value := ByteArray.mk #[0x61, 0x72, 0x6D, 0x00] } ]
      children := [] },
    { name := "cpus"
      properties :=
        [ { name := "reg", value := mkRegProperty 0x30000 0x1000 }
        , { name := "compatible", value := ByteArray.mk #[0x61, 0x72, 0x6D, 0x00] } ]
      children := [] }
  ]
  let devices := extractPeripherals treeWithReserved 1024
  expect "AN7-D.5-04 only legit-device extracted"
    (decide (devices.length = 1))
  expect "AN7-D.5-04 legit-device is the one found"
    (devices.any (fun d => d.name == "legit-device"))

-- ============================================================================
-- Entry point
-- ============================================================================

-- ============================================================================
-- WS-RR RR7.27: the DeviceTree → PlatformConfig bridge, end to end
--
-- Register §6 finding 46: `DeviceTree.fromDtbFull` was documented as production
-- DTB parsing, carried a correctness theorem, and had zero consumers.  These
-- drive the whole chain a bootloader's blob now takes — parse, check the board
-- against the RPi5 binding, produce the boot configuration — including both
-- refusal arms, because a check that cannot refuse is not a check.
-- ============================================================================

/-- Big-endian 32-bit encoding, the width every FDT token and header field
takes. -/
private def be32 (n : Nat) : Array UInt8 :=
  #[ ((n >>> 24) &&& 0xFF).toUInt8
   , ((n >>> 16) &&& 0xFF).toUInt8
   , ((n >>> 8)  &&& 0xFF).toUInt8
   , ( n         &&& 0xFF).toUInt8 ]

/-- Big-endian 64-bit encoding — a two-cell `reg` address or size. -/
private def be64 (n : Nat) : Array UInt8 := be32 (n >>> 32) ++ be32 (n &&& 0xFFFFFFFF)

/-- A node name (or property string) as its null-terminated, 4-byte-padded
FDT encoding. -/
private def fdtString (s : String) : Array UInt8 :=
  let bytes := (s.toUTF8.toList.toArray).push 0
  let pad := (4 - bytes.size % 4) % 4
  bytes ++ Array.replicate pad (0 : UInt8)

/-- One `FDT_PROP` token: the tag, the value length, the strings-block offset
of the name, then the padded value. -/
private def fdtProp (nameOff : Nat) (value : Array UInt8) : Array UInt8 :=
  let pad := (4 - value.size % 4) % 4
  be32 0x00000003 ++ be32 value.size ++ be32 nameOff ++ value
    ++ Array.replicate pad (0 : UInt8)

private def fdtBeginNode (name : String) : Array UInt8 :=
  be32 0x00000001 ++ fdtString name

private def fdtEndNodeTok : Array UInt8 := be32 0x00000002
private def fdtEndTok : Array UInt8 := be32 0x00000009

/-- The strings block this fixture uses, and each name's offset in it. -/
private def stringsBlock : Array UInt8 :=
  fdtString "reg" ++ fdtString "device_type" ++ fdtString "compatible"
    ++ fdtString "status" ++ fdtString "#address-cells" ++ fdtString "#size-cells"

private def regNameOff : Nat := 0
private def deviceTypeNameOff : Nat := (fdtString "reg").size
private def compatibleNameOff : Nat :=
  (fdtString "reg").size + (fdtString "device_type").size
/-- **PR #892 review round 5**: the `status` property's offset — appended, so
every offset above is unchanged. -/
private def statusNameOff : Nat :=
  (fdtString "reg").size + (fdtString "device_type").size + (fdtString "compatible").size
/-- **PR #892 review round 5 audit**: the root's cell-count property offsets. -/
private def addressCellsNameOff : Nat := statusNameOff + (fdtString "status").size
private def sizeCellsNameOff : Nat := addressCellsNameOff + (fdtString "#address-cells").size

/-- **PR #892 review round 5 audit**: the root's `#address-cells` / `#size-cells`,
which govern its children's `reg`.

The Rust fixture builder has always written both (`build_dtb(address_cells,
size_cells, …)`); this one did not, and relied on the Lean parser defaulting
`#size-cells` to 2.  The specification's default is **1**, so the two builders
were producing different blobs for "the same" board — the same
one-question-two-answers shape as the parsers they feed. -/
private def rootCellProperties : Array UInt8 :=
  fdtProp addressCellsNameOff (be32 2) ++ fdtProp sizeCellsNameOff (be32 2)

/-- A peripheral node: `reg = <base size>` plus a `compatible` string, the two
properties `classifyPeripheralNode` requires. -/
private def peripheralNode (name : String) (base size : Nat)
    (compatible : String := "arm,fixture") : Array UInt8 :=
  fdtBeginNode name
    ++ fdtProp regNameOff (be64 base ++ be64 size)
    ++ fdtProp compatibleNameOff (fdtString compatible)
    ++ fdtEndNodeTok

/-- The memory reservation block of a blob that reserves nothing: §5.3's
terminating zero entry, and nothing else.

**A reservation-free blob is not a blob without a reservation block** (the RR7
audit round).  These fixtures used to point `offMemRsvmap` at the structure
block and call that "no reservations", and the parser was written to tolerate
it — which is the same silent acceptance that let a *truncated* block read as a
complete one.  A real DTB always carries these sixteen bytes. -/
private def emptyRsvBlock : Array UInt8 := be64 0 ++ be64 0

/-- Assemble a complete DTB blob: header, reservation block, structure block,
strings block — §5.1's order. -/
private def assembleDtb (structBlock : Array UInt8) : ByteArray :=
  let offMemRsvmap := 40
  let offDtStruct := offMemRsvmap + emptyRsvBlock.size
  let offDtStrings := offDtStruct + structBlock.size
  let totalsize := offDtStrings + stringsBlock.size
  let header : Array UInt8 :=
    be32 0xD00DFEED ++ be32 totalsize ++ be32 offDtStruct ++ be32 offDtStrings
      ++ be32 offMemRsvmap ++ be32 17 ++ be32 16 ++ be32 0
      ++ be32 stringsBlock.size ++ be32 structBlock.size
  ByteArray.mk (header ++ emptyRsvBlock ++ structBlock ++ stringsBlock)

/-- A device tree for a board whose `/memory` node carries one `reg` pair per
entry of `regions` (base, size), plus the three MMIO windows the RPi5 binding
programs.  Several pairs is how the firmware reports a board whose RAM is not
one contiguous run — every RPi5 above 2 GiB. -/
private def boardDtbRegions (regions : List (Nat × Nat)) (withMmio : Bool := true)
    (uartSize : Nat := 0x200) (atf : Bool := false) : ByteArray :=
  let regPairs := regions.foldl (fun acc r => acc ++ be64 r.1 ++ be64 r.2) #[]
  -- `v0.36.36`: `bcm2712.dtsi`'s `reserved-memory/atf@0` — the secure
  -- monitor's `[0, 0x80000)`, two address cells and one size cell, exactly as
  -- the firmware's tree declares it.
  let atfNode :=
    if atf then
      fdtBeginNode "reserved-memory"
        ++ fdtProp addressCellsNameOff (be32 2) ++ fdtProp sizeCellsNameOff (be32 1)
        ++ (fdtBeginNode "atf@0"
            ++ fdtProp regNameOff (be64 0 ++ be32 0x80000)
            ++ fdtEndNodeTok)
        ++ fdtEndNodeTok
    else #[]
  let memoryNode :=
    fdtBeginNode "memory@0"
      ++ fdtProp deviceTypeNameOff (fdtString "memory")
      ++ fdtProp regNameOff regPairs
      ++ fdtEndNodeTok
      ++ atfNode
  let peripherals :=
    if withMmio then
      peripheralNode "serial@107d001000" 0x107D001000 uartSize "arm,pl011"
        ++ peripheralNode "interrupt-controller@107fff9000" 0x107FFF9000 0x1000 "arm,gic-400"
        ++ peripheralNode "interrupt-controller@107fffa000" 0x107FFFA000 0x2000 "arm,gic-400"
    else #[]
  assembleDtb (fdtBeginNode "" ++ rootCellProperties ++ memoryNode ++ peripherals ++ fdtEndNodeTok ++ fdtEndTok)

/-- A device tree for a board with `ramSize` bytes of RAM starting at 0.  The
UART node's register block defaults to the `0x200` bytes `bcm2712.dtsi`
declares for `serial@7d001000`; `uartSize` is how the aperture witness below
narrows and widens it. -/
private def boardDtb (ramSize : Nat) (withMmio : Bool := true) (uartSize : Nat := 0x200) :
    ByteArray :=
  boardDtbRegions [(0, ramSize)] withMmio uartSize

/-- **PR #892 review round 9**: `assembleDtb` with a real **memory reservation
block** (§5.3) between the header and the structure block, and with the header's
`lastCompVersion` under the caller's control.

Every fixture above carries `emptyRsvBlock` — §5.3's terminator and nothing
else — so this builder differs from `assembleDtb` only in the entries it puts
*before* that terminator and in exposing `lastCompVersion`. -/
private def assembleDtbReserving (structBlock : Array UInt8)
    (reservations : List (Nat × Nat)) (lastCompVersion : Nat := 16)
    (terminated : Bool := true) : ByteArray :=
  let rsvBlock : Array UInt8 :=
    (reservations.foldl (fun acc r => acc ++ be64 r.1 ++ be64 r.2) #[])
      ++ (if terminated then emptyRsvBlock else #[])
  let offMemRsvmap := 40
  let offDtStruct := offMemRsvmap + rsvBlock.size
  let offDtStrings := offDtStruct + structBlock.size
  let totalsize := offDtStrings + stringsBlock.size
  let header : Array UInt8 :=
    be32 0xD00DFEED ++ be32 totalsize ++ be32 offDtStruct ++ be32 offDtStrings
      ++ be32 offMemRsvmap ++ be32 17 ++ be32 lastCompVersion ++ be32 0
      ++ be32 stringsBlock.size ++ be32 structBlock.size
  ByteArray.mk (header ++ rsvBlock ++ structBlock ++ stringsBlock)

/-- **The RR7 audit round**: a blob with **no** memory reservation block —
`offMemRsvmap` pointing straight at the structure block, which is the shape
every fixture in this file had until that round.  §5.3 gives the block no
declared length and ends it with a zero entry, so a block with no room for even
that terminator is malformed, and the parser must refuse rather than read
`FDT_BEGIN_NODE`'s tag as a 4 GiB reservation base. -/
private def assembleDtbWithoutRsvBlock (structBlock : Array UInt8) : ByteArray :=
  let offDtStruct := 40
  let offDtStrings := offDtStruct + structBlock.size
  let totalsize := offDtStrings + stringsBlock.size
  let header : Array UInt8 :=
    be32 0xD00DFEED ++ be32 totalsize ++ be32 offDtStruct ++ be32 offDtStrings
      ++ be32 offDtStruct ++ be32 17 ++ be32 16 ++ be32 0
      ++ be32 stringsBlock.size ++ be32 structBlock.size
  ByteArray.mk (header ++ structBlock ++ stringsBlock)

/-- **The RR7 audit round**: `assembleDtb` with the three block *offsets* under
the caller's control, so a fixture can move one and change nothing else.

The header's validity is one question and two implementations answered it
differently: `cmdline::validate_fdt_header` has refused an unaligned or
header-overlapping block offset since its audit pass, and `FdtHeader.isValid`
checked only that each offset was below `totalsize`.  Every mutation built from
here keeps all three blocks byte-for-byte and moves a single offset. -/
private def assembleDtbAtOffsets (structBlock : Array UInt8)
    (offMemRsvmap offDtStruct offDtStrings : Nat) : ByteArray :=
  let body : Array UInt8 := emptyRsvBlock ++ structBlock ++ stringsBlock
  let totalsize := 40 + body.size
  let header : Array UInt8 :=
    be32 0xD00DFEED ++ be32 totalsize ++ be32 offDtStruct ++ be32 offDtStrings
      ++ be32 offMemRsvmap ++ be32 17 ++ be32 16 ++ be32 0
      ++ be32 stringsBlock.size ++ be32 structBlock.size
  ByteArray.mk (header ++ body)

/-- **The RR7 audit round**: `assembleDtb` with the header `version` under the
caller's control, so the minimum-version refusal can be exercised without
touching a byte of any block. -/
private def assembleDtbVersioned (structBlock : Array UInt8) (version : Nat) : ByteArray :=
  let body : Array UInt8 := emptyRsvBlock ++ structBlock ++ stringsBlock
  let totalsize := 40 + body.size
  let header : Array UInt8 :=
    be32 0xD00DFEED ++ be32 totalsize ++ be32 56 ++ be32 (56 + structBlock.size)
      ++ be32 40 ++ be32 version ++ be32 16 ++ be32 0
      ++ be32 stringsBlock.size ++ be32 structBlock.size
  ByteArray.mk (header ++ body)

/-- **PR #892 review round 7**: `assembleDtb` with the two declared block sizes
supplied by the caller rather than measured.

Every fixture above is self-consistent by construction, which is exactly why the
round's four bounds findings were invisible to this suite: a parser that ignores
`sizeDtStruct` and `sizeDtStrings` behaves identically on a blob whose header
tells the truth.  The mutation these fixtures perform keeps every byte of the
structure and strings blocks and **shrinks what the header declares**, so the
data the old parser read is still there to be read. -/
private def assembleDtbDeclaring (structBlock : Array UInt8)
    (declaredStructSize declaredStringsSize : Nat) : ByteArray :=
  let offMemRsvmap := 40
  let offDtStruct := offMemRsvmap + emptyRsvBlock.size
  let offDtStrings := offDtStruct + structBlock.size
  let totalsize := offDtStrings + stringsBlock.size
  let header : Array UInt8 :=
    be32 0xD00DFEED ++ be32 totalsize ++ be32 offDtStruct ++ be32 offDtStrings
      ++ be32 offMemRsvmap ++ be32 17 ++ be32 16 ++ be32 0
      ++ be32 declaredStringsSize ++ be32 declaredStructSize
  ByteArray.mk (header ++ emptyRsvBlock ++ structBlock ++ stringsBlock)

/-- The canonical board's structure block, reused by the round-7 fixtures. -/
private def canonicalStructBlock : Array UInt8 :=
  let memoryNode :=
    fdtBeginNode "memory@0"
      ++ fdtProp deviceTypeNameOff (fdtString "memory")
      ++ fdtProp regNameOff (be64 0 ++ be64 0x100000000)
      ++ fdtEndNodeTok
  let peripherals :=
    peripheralNode "serial@107d001000" 0x107D001000 0x200 "arm,pl011"
      ++ peripheralNode "interrupt-controller@107fff9000" 0x107FFF9000 0x1000 "arm,gic-400"
      ++ peripheralNode "interrupt-controller@107fffa000" 0x107FFFA000 0x2000 "arm,gic-400"
  fdtBeginNode "" ++ rootCellProperties ++ memoryNode ++ peripherals
    ++ fdtEndNodeTok ++ fdtEndTok

/-- **PR #892 review round 7**: the whole canonical board, with the header
declaring a structure block four bytes shorter than the one it carries — so the
closing `FDT_END` lies *outside* the declared block while remaining in the blob.

Every token, name and property before it is untouched, which is the preserving
mutation: a parser bounded by `blob.size` reads the terminator and reports
success on a blob whose own header says the structure block ended earlier.  The
Rust walker refuses it with `struct_end_exclusive`. -/
private def terminatorOutsideStructBlockDtb : ByteArray :=
  assembleDtbDeclaring canonicalStructBlock
    (canonicalStructBlock.size - 4) stringsBlock.size

/-- **PR #892 review round 7**: the whole canonical board, with the header
declaring a strings block short enough to exclude `#size-cells` — the last name
in the table — so a property that references it names a string in trailing data.

The retired string lookup searched from `offDtStrings + nameoff` to the end of the blob,
so the name resolved and the root's `#size-cells` was honoured on a blob that
does not declare it.  The Rust parser rejects the same offset using
`strings_size`. -/
private def nameOutsideStringsBlockDtb : ByteArray :=
  assembleDtbDeclaring canonicalStructBlock canonicalStructBlock.size sizeCellsNameOff

/-- **PR #892 review round 7**: a blob whose **root** is the memory node.

§3 of the specification requires exactly one root, named by the empty string.
The old selector read `parseFdtNodes`' top-level list directly, so this root was
picked as the machine's RAM — at the specification's default cell widths, since
its own `#address-cells` governs its children and it has none. -/
private def memoryNamedRootDtb : ByteArray :=
  assembleDtb (fdtBeginNode "memory@0"
    ++ fdtProp deviceTypeNameOff (fdtString "memory")
    ++ fdtProp regNameOff (be64 0 ++ be64 0x100000000)
    ++ fdtEndNodeTok ++ fdtEndTok)

/-- **PR #892 review round 7**: two root-level siblings — a well-formed root
beside a bare `memory@0`.  Also refused: the top level carries one node. -/
private def twoRootDtb : ByteArray :=
  let memoryNode :=
    fdtBeginNode "memory@0"
      ++ fdtProp deviceTypeNameOff (fdtString "memory")
      ++ fdtProp regNameOff (be64 0 ++ be64 0x100000000)
      ++ fdtEndNodeTok
  assembleDtb (fdtBeginNode "" ++ rootCellProperties ++ memoryNode ++ fdtEndNodeTok
    ++ fdtBeginNode "memory@40000000"
      ++ fdtProp deviceTypeNameOff (fdtString "memory")
      ++ fdtProp regNameOff (be64 0x40000000 ++ be64 0x10000000)
      ++ fdtEndNodeTok
    ++ fdtEndTok)

/-- **PR #892 review round 7**: a board whose two `/memory` `reg` tuples
**overlap**, so `MachineConfig.wellFormed` is false while `memRegions` is
non-empty.

`fromDtbFull` returned `.ok` on it, handing the caller a `DeviceTree` whose own
docstring says `memoryMap` satisfies `wellFormed` "checked by
`DeviceTree.validate`" — which nothing called. -/
private def overlappingMemoryDtb : ByteArray :=
  boardDtbRegions [(0, 0x80000000), (0x40000000, 0x40000000)]

/-- **PR #892 review round 5**: the canonical board's structure block, without
its closing `FDT_END_NODE` / `FDT_END`.

The header is consistent with it — `assembleDtb` computes every offset from the
block it is given — so this is exactly the shape the finding names: a blob whose
`/memory` node and peripherals parse and whose structure block then simply
stops.  Before this cut the walk returned the nodes it had and `fromDtbFull`
reported `.ok`. -/
private def unterminatedBoardDtb : ByteArray :=
  let memoryNode :=
    fdtBeginNode "memory@0"
      ++ fdtProp deviceTypeNameOff (fdtString "memory")
      ++ fdtProp regNameOff (be64 0 ++ be64 0x100000000)
      ++ fdtEndNodeTok
  let peripherals :=
    peripheralNode "serial@107d001000" 0x107D001000 0x200 "arm,pl011"
      ++ peripheralNode "interrupt-controller@107fff9000" 0x107FFF9000 0x1000 "arm,gic-400"
      ++ peripheralNode "interrupt-controller@107fffa000" 0x107FFFA000 0x2000 "arm,gic-400"
  assembleDtb (fdtBeginNode "" ++ rootCellProperties ++ memoryNode ++ peripherals)

/-- **PR #892 review round 5**: the canonical board with an **unknown** token
where the terminator belongs — the other partial exit the walk used to accept. -/
private def unknownTokenBoardDtb : ByteArray :=
  let memoryNode :=
    fdtBeginNode "memory@0"
      ++ fdtProp deviceTypeNameOff (fdtString "memory")
      ++ fdtProp regNameOff (be64 0 ++ be64 0x100000000)
      ++ fdtEndNodeTok
  assembleDtb (fdtBeginNode "" ++ rootCellProperties ++ memoryNode ++ be32 0x000000FF ++ fdtEndNodeTok ++ fdtEndTok)

/-- **PR #892 review round 5**: a board whose `/memory` node carries the given
`status`.  A withheld bank is DRAM the firmware says is not usable. -/
private def boardDtbWithMemoryStatus (status : String) : ByteArray :=
  let memoryNode :=
    fdtBeginNode "memory@0"
      ++ fdtProp deviceTypeNameOff (fdtString "memory")
      ++ fdtProp regNameOff (be64 0 ++ be64 0x100000000)
      ++ fdtProp statusNameOff (fdtString status)
      ++ fdtEndNodeTok
  let peripherals :=
    peripheralNode "serial@107d001000" 0x107D001000 0x200 "arm,pl011"
      ++ peripheralNode "interrupt-controller@107fff9000" 0x107FFF9000 0x1000 "arm,gic-400"
      ++ peripheralNode "interrupt-controller@107fffa000" 0x107FFFA000 0x2000 "arm,gic-400"
  assembleDtb (fdtBeginNode "" ++ rootCellProperties ++ memoryNode ++ peripherals ++ fdtEndNodeTok ++ fdtEndTok)

/-- **PR #892 review round 6**: a board whose interrupt controller declares both
its windows in **one** node's `reg`, as a standard GIC node does.  The Rust-side
sibling `parseGicRegProperty` has always read both blocks; the peripheral
classifier read only the first, so the CPU-interface window was absent from
`dt.peripherals` and the board was refused. -/
private def singleGicNodeBoardDtb : ByteArray :=
  let memoryNode :=
    fdtBeginNode "memory@0"
      ++ fdtProp deviceTypeNameOff (fdtString "memory")
      ++ fdtProp regNameOff (be64 0 ++ be64 0x100000000)
      ++ fdtEndNodeTok
  let gicNode :=
    fdtBeginNode "interrupt-controller@107fff9000"
      ++ fdtProp regNameOff
        (be64 0x107FFF9000 ++ be64 0x1000 ++ be64 0x107FFFA000 ++ be64 0x2000)
      ++ fdtProp compatibleNameOff (fdtString "arm,gic-400")
      ++ fdtEndNodeTok
  assembleDtb (fdtBeginNode "" ++ rootCellProperties ++ memoryNode
    ++ peripheralNode "serial@107d001000" 0x107D001000 0x200 "arm,pl011"
    ++ gicNode ++ fdtEndNodeTok ++ fdtEndTok)

/-- **PR #892 review round 9**: the canonical board's nodes, as a reusable body. -/
private def canonicalBodyWithMemory (memReg : Array UInt8) : Array UInt8 :=
  fdtBeginNode "" ++ rootCellProperties
    ++ (fdtBeginNode "memory@0"
        ++ fdtProp deviceTypeNameOff (fdtString "memory")
        ++ fdtProp regNameOff memReg
        ++ fdtEndNodeTok)
    ++ peripheralNode "serial@107d001000" 0x107D001000 0x200 "arm,pl011"
    ++ peripheralNode "interrupt-controller@107fff9000" 0x107FFF9000 0x1000 "arm,gic-400"
    ++ peripheralNode "interrupt-controller@107fffa000" 0x107FFFA000 0x2000 "arm,gic-400"
    ++ fdtEndNodeTok ++ fdtEndTok

/-- **PR #892 review round 9**: a board declaring the full low aperture and
reserving 16 MiB of it in the **header's** reservation block (§5.3). -/
private def headerReservedBoardDtb : ByteArray :=
  assembleDtbReserving (canonicalBodyWithMemory (be64 0 ++ be64 0x100000000))
    [(0xF0000000, 0x1000000)]

/-- **PR #892 review round 9**: the same carve-out declared the other way — a
`/reserved-memory` child (§3.5) rather than the header block. -/
private def reservedMemoryNodeBoardDtb : ByteArray :=
  let reservedNode :=
    fdtBeginNode "reserved-memory"
      ++ fdtProp addressCellsNameOff (be32 2) ++ fdtProp sizeCellsNameOff (be32 2)
      ++ (fdtBeginNode "firmware@f0000000"
          ++ fdtProp regNameOff (be64 0xF0000000 ++ be64 0x1000000)
          ++ fdtEndNodeTok)
      ++ fdtEndNodeTok
  assembleDtb (fdtBeginNode "" ++ rootCellProperties
    ++ (fdtBeginNode "memory@0"
        ++ fdtProp deviceTypeNameOff (fdtString "memory")
        ++ fdtProp regNameOff (be64 0 ++ be64 0x100000000)
        ++ fdtEndNodeTok)
    ++ reservedNode
    ++ peripheralNode "serial@107d001000" 0x107D001000 0x200 "arm,pl011"
    ++ peripheralNode "interrupt-controller@107fff9000" 0x107FFF9000 0x1000 "arm,gic-400"
    ++ peripheralNode "interrupt-controller@107fffa000" 0x107FFFA000 0x2000 "arm,gic-400"
    ++ fdtEndNodeTok ++ fdtEndTok)

/-- **PR #892 review round 9**: a blob demanding a newer parser than this one
(`lastCompVersion = 18`). -/
private def futureVersionBoardDtb : ByteArray :=
  assembleDtbReserving (canonicalBodyWithMemory (be64 0 ++ be64 0x100000000)) [] 18

/-- **PR #892 review round 9**: the root declares `#size-cells` **after** its
`/memory` child, which §5.4.2 forbids and which the two readers resolve
differently. -/
private def latePropertyBoardDtb : ByteArray :=
  assembleDtb (fdtBeginNode ""
    ++ fdtProp addressCellsNameOff (be32 2)
    ++ (fdtBeginNode "memory@0"
        ++ fdtProp deviceTypeNameOff (fdtString "memory")
        ++ fdtProp regNameOff (be64 0 ++ be64 0x100000000)
        ++ fdtEndNodeTok)
    ++ fdtProp sizeCellsNameOff (be32 2)
    ++ fdtEndNodeTok ++ fdtEndTok)

/-- **PR #892 review round 9**: a `/memory` node whose `status` is declared
twice — `okay` then `disabled`.  The first occurrence is what `findProperty`
answers and the last is what the Rust walker's running verdict answers. -/
private def duplicateStatusBoardDtb : ByteArray :=
  assembleDtb (fdtBeginNode "" ++ rootCellProperties
    ++ (fdtBeginNode "memory@0"
        ++ fdtProp deviceTypeNameOff (fdtString "memory")
        ++ fdtProp regNameOff (be64 0 ++ be64 0x100000000)
        ++ fdtProp statusNameOff (fdtString "okay")
        ++ fdtProp statusNameOff (fdtString "disabled")
        ++ fdtEndNodeTok)
    ++ fdtEndNodeTok ++ fdtEndTok)

/-- **PR #892 review round 8**: a board whose peripherals sit at exactly the
binding's MMIO windows and are **not** the devices the binding programs there.

The preserving mutation for an identity check: every extent is unchanged — the
old predicate, which compared extents alone, accepts this board — and only the
`compatible` strings differ.  A framebuffer at the PL011's address is not a
PL011, and an image that concluded otherwise would drive UART writes into it. -/
private def wrongDevicesAtRightWindowsDtb : ByteArray :=
  let memoryNode :=
    fdtBeginNode "memory@0"
      ++ fdtProp deviceTypeNameOff (fdtString "memory")
      ++ fdtProp regNameOff (be64 0 ++ be64 0x100000000)
      ++ fdtEndNodeTok
  assembleDtb (fdtBeginNode "" ++ rootCellProperties ++ memoryNode
    ++ peripheralNode "framebuffer@107d001000" 0x107D001000 0x1000 "simple-framebuffer"
    ++ peripheralNode "mailbox@107fff9000" 0x107FFF9000 0x1000 "brcm,bcm2835-mbox"
    ++ peripheralNode "mailbox@107fffa000" 0x107FFFA000 0x2000 "brcm,bcm2835-mbox"
    ++ fdtEndNodeTok ++ fdtEndTok)

/-- **PR #892 review round 5 audit**: a board that reports its RAM as **two**
`/memory` nodes rather than two `reg` pairs in one — a shape the specification
allows and firmware uses.  The Rust walker folds every node's extents into one
store; the Lean selector took the first node only. -/
private def twoMemoryNodeDtb : ByteArray :=
  let node := fun (name : String) (base size : Nat) =>
    fdtBeginNode name
      ++ fdtProp deviceTypeNameOff (fdtString "memory")
      ++ fdtProp regNameOff (be64 base ++ be64 size)
      ++ fdtEndNodeTok
  let peripherals :=
    peripheralNode "serial@107d001000" 0x107D001000 0x200 "arm,pl011"
      ++ peripheralNode "interrupt-controller@107fff9000" 0x107FFF9000 0x1000 "arm,gic-400"
      ++ peripheralNode "interrupt-controller@107fffa000" 0x107FFFA000 0x2000 "arm,gic-400"
  assembleDtb (fdtBeginNode "" ++ rootCellProperties
    ++ node "memory@0" 0 0x100000000
    ++ node "memory@100000000" 0x100000000 0x100000000
    ++ peripherals ++ fdtEndNodeTok ++ fdtEndTok)

/-- **PR #892 review round 5 audit**: a board whose root declares **one**-cell
addresses and sizes, with a `reg` written at that width.  The Rust walker reads
the root's declaration; the Lean path read a fixed two-cell stride. -/
private def singleCellBoardDtb : ByteArray :=
  let rootCells := fdtProp addressCellsNameOff (be32 1) ++ fdtProp sizeCellsNameOff (be32 1)
  let memoryNode :=
    fdtBeginNode "memory@0"
      ++ fdtProp deviceTypeNameOff (fdtString "memory")
      ++ fdtProp regNameOff (be32 0 ++ be32 0xFC000000)
      ++ fdtEndNodeTok
  let peripherals :=
    peripheralNode "serial@107d001000" 0x107D001000 0x200 "arm,pl011"
      ++ peripheralNode "interrupt-controller@107fff9000" 0x107FFF9000 0x1000 "arm,gic-400"
      ++ peripheralNode "interrupt-controller@107fffa000" 0x107FFFA000 0x2000 "arm,gic-400"
  assembleDtb (fdtBeginNode "" ++ rootCells ++ memoryNode ++ peripherals
    ++ fdtEndNodeTok ++ fdtEndTok)

/-- **PR #892 review round 5 audit**: a `reg` that is not a whole number of
(address, size) pairs — three 64-bit cells where the pair is four. -/
private def truncatedRegBoardDtb : ByteArray :=
  let memoryNode :=
    fdtBeginNode "memory@0"
      ++ fdtProp deviceTypeNameOff (fdtString "memory")
      ++ fdtProp regNameOff (be64 0 ++ be64 0x100000000 ++ be64 0x100000000)
      ++ fdtEndNodeTok
  assembleDtb (fdtBeginNode "" ++ rootCellProperties ++ memoryNode
    ++ fdtEndNodeTok ++ fdtEndTok)

/-- **PR #892 review round 5 audit**: a node named `memory@` with no unit
address.  `is_memory_node_name` refuses it on the Rust side. -/
private def emptyUnitAddressDtb : ByteArray :=
  let memoryNode :=
    fdtBeginNode "memory@"
      ++ fdtProp deviceTypeNameOff (fdtString "memory")
      ++ fdtProp regNameOff (be64 0 ++ be64 0x100000000)
      ++ fdtEndNodeTok
  assembleDtb (fdtBeginNode "" ++ rootCellProperties ++ memoryNode
    ++ fdtEndNodeTok ++ fdtEndTok)

/-- **PR #892 review round 5**: a board whose only `memory@…` node is a child of
`/reserved-memory` — a carve-out, at depth 2, not the machine's RAM. -/
private def reservedMemoryOnlyDtb : ByteArray :=
  let carveOut :=
    fdtBeginNode "reserved-memory"
      ++ fdtBeginNode "memory@0"
        ++ fdtProp deviceTypeNameOff (fdtString "memory")
        ++ fdtProp regNameOff (be64 0 ++ be64 0x100000000)
        ++ fdtEndNodeTok
      ++ fdtEndNodeTok
  assembleDtb (fdtBeginNode "" ++ rootCellProperties ++ carveOut ++ fdtEndNodeTok ++ fdtEndTok)

/-- The machine configuration the bridge binds for an accepted blob, read back
through the binding exactly as the hardware boot binds it. -/
private def boundMapOf (config : PlatformConfig) : List MemoryRegion :=
  (bindPlatformConfig RPi5Platform config).machineConfig.memoryMap

/-- The map of a variant, for comparison with `boundMapOf`. -/
private def variantMap (gib : Nat) : List MemoryRegion :=
  rpi5MemoryMapForConfig { ramSize := gib * 1024 * 1024 * 1024 }

/-- WS-BP BP4.4: the hardware entry's decision on a blob, run without a runtime —
`lean_kernel_main` is `bootAndInitialiseRPi5FromDtbOrHalt` on the deployment
(`RPi5.kernelMain`), so this is its pure half: the bridge, then the checked
idle-thread boot on the binding's cores.  `none` is the halt. -/
private def kernelEntryBoot? (blob : ByteArray) : Option (PlatformConfig × IntermediateState) :=
  match rpi5PlatformConfigFromDtb blob rpi5InitialObjectsFor none with
  | .error _ => none
  | .ok config =>
      match bootFromPlatformCheckedWithIdleThreadsFor
          (PlatformBinding.declaredCores (platform := RPi5Platform))
          (bindPlatformConfig RPi5Platform config) with
      | .error _ => none
      | .ok ist => some (config, ist)

/-- WS-RR RR7.27: the fixture blob parses — the precondition every case below
rests on, asserted separately so a broken fixture is distinguishable from a
broken check. -/
def deviceTreeBridge_01_fixture_blob_parses : IO Unit := do
  match DeviceTree.fromDtbFull (boardDtb 0x100000000) rpi5MachineConfig.physicalAddressWidth with
  | .error _ => expect "RR7.27-01 fixture blob parses" false
  | .ok dt =>
      expect "RR7.27-01 fixture blob parses" true
      expect "RR7.27-01 one RAM region discovered"
        (decide (dt.machineConfig.memoryMap.length = 1))
      expect "RR7.27-01 three peripherals discovered"
        (decide (dt.peripherals.length = 3))

/-- WS-RR RR7.27: a board with the binding's RAM and MMIO is accepted, and the
configuration carries the device tree's machine map plus the caller's
deployment half. -/
def deviceTreeBridge_02_matching_board_accepted : IO Unit := do
  match rpi5PlatformConfigFromDtb (boardDtb 0x100000000) (fun _ => []) none with
  | .error _ => expect "RR7.27-02 matching board accepted" false
  | .ok config =>
      expect "RR7.27-02 matching board accepted" true
      expect "RR7.27-02 config carries the device tree's map"
        (decide (config.machineConfig.memoryMap.length = 1))
      expect "RR7.27-02 config carries the caller's deployment half"
        (config.initialObjects.isEmpty
          && config.bootVSpaceRoot.isNone)

/-- WS-RR RR7.27: a board with less RAM than the deployment stands on is
refused.  The mutation that finds a vacuous check: the blob is well formed, the
peripherals are all there, and only the RAM extent differs.  PR #892 review
round 2 moved the bar from the fixed 4 GiB map to the family's smallest member;
**WS-BP BP7.10** moves it to what the deployment actually needs from the first
gigabyte — the kernel's reserved extent and one granule past it
(`rpi5LowRamTopFloor`) — because the first gigabyte's RAM is now read off the
account rather than assumed.  A board reporting exactly the kernel's extent
(256 MiB) is refused; one reporting 512 MiB is bound the smallest member cut to
the 512 MiB it reported, so it declares nothing it was not told is RAM. -/
def deviceTreeBridge_03_short_ram_refused : IO Unit := do
  match rpi5PlatformConfigFromDtb (boardDtb 0x10000000) (fun _ => []) none with
  | .error .boardDoesNotMatchBinding =>
      expect "RR7.27-03 a board short of the first-gigabyte floor is refused" true
  | _ => expect "RR7.27-03 a board short of the first-gigabyte floor is refused" false
  match rpi5PlatformConfigFromDtb (boardDtb 0x20000000) (fun _ => []) none with
  | .ok config =>
      expect "RR7.27-03 a 512 MiB board declares exactly the RAM it reported"
        (decide (boundMapOf config =
          rpi5MemoryMapForConfig { rpi5SmallestVariant with lowRamTop := 0x20000000 }))
  | .error _ => expect "RR7.27-03 a 512 MiB board declares exactly the RAM it reported" false

/-- WS-RR RR7.27: a board whose device tree discovered none of the MMIO the
binding programs is refused — the half a RAM-only check would miss.  Same RAM,
same header; only the peripheral nodes are gone. -/
def deviceTreeBridge_04_missing_mmio_refused : IO Unit := do
  match rpi5PlatformConfigFromDtb (boardDtb 0x100000000 (withMmio := false)) (fun _ => []) none with
  | .error .boardDoesNotMatchBinding =>
      expect "RR7.27-04 board without the binding's MMIO refused" true
  | _ => expect "RR7.27-04 board without the binding's MMIO refused" false

/-- WS-RR RR7.27: an unparseable blob is refused as such, not as a mismatched
board — the two refusals mean different things to an operator. -/
def deviceTreeBridge_05_unparseable_blob_refused : IO Unit := do
  match rpi5PlatformConfigFromDtb (ByteArray.mk #[0x00, 0x01, 0x02, 0x03]) (fun _ => []) none with
  | .error (.unparseableBlob _) =>
      expect "RR7.27-05 unparseable blob refused as unparseable" true
  | _ => expect "RR7.27-05 unparseable blob refused as unparseable" false

/-- WS-RR RR7.27: the coverage predicate is not vacuously true — an empty
peripheral list fails a non-empty MMIO demand, which is what a truncated blob
produces. -/
def deviceTreeBridge_06_coverage_is_refusable : IO Unit := do
  match DeviceTree.fromDtbFull (boardDtb 0x100000000 (withMmio := false))
      rpi5MachineConfig.physicalAddressWidth with
  | .error _ => expect "RR7.27-06 no-peripheral blob parses" false
  | .ok dt =>
      expect "RR7.27-06 RAM half still holds"
        (deviceTreeCoversMachineConfig dt rpi5MachineConfig)
      expect "RR7.27-06 MMIO half refuses"
        (!deviceTreeCoversMmioRegions dt requiredMmioWindows)
      expect "RR7.27-06 MMIO demand is non-empty"
        (!requiredMmioWindows.isEmpty)

/-- PR #892 review round 2 — the finding's own boards: a 1 GiB and a 2 GiB
Raspberry Pi 5 are accepted, and the hardware boot binds each board's **own**
variant, not the 4 GiB map the bridge used to demand of every board. -/
def deviceTreeBridge_07_small_variants_bind_their_own_map : IO Unit := do
  match rpi5PlatformConfigFromDtb (boardDtb 0x40000000) (fun _ => []) none with
  | .error _ => expect "PR892-07 1 GiB board accepted" false
  | .ok config =>
      expect "PR892-07 1 GiB board accepted" true
      expect "PR892-07 1 GiB board binds the 1 GiB variant"
        (decide (boundMapOf config = variantMap 1))
  match rpi5PlatformConfigFromDtb (boardDtb 0x80000000) (fun _ => []) none with
  | .error _ => expect "PR892-07 2 GiB board accepted" false
  | .ok config =>
      expect "PR892-07 2 GiB board accepted" true
      expect "PR892-07 2 GiB board binds the 2 GiB variant"
        (decide (boundMapOf config = variantMap 2))
      expect "PR892-07 NEGATIVE: the 2 GiB board is not bound the canonical 4 GiB map"
        (decide (boundMapOf config ≠ rpi5MachineConfig.memoryMap))

/-- PR #892 review round 2: the canonical 4 GiB board still binds the canonical
configuration — the selection is the largest covered variant, and the 8 GiB
member needs RAM above 4 GiB this board does not report. -/
def deviceTreeBridge_08_canonical_board_binds_canonical_map : IO Unit := do
  match rpi5PlatformConfigFromDtb (boardDtb 0x100000000) (fun _ => []) none with
  | .error _ => expect "PR892-08 4 GiB board accepted" false
  | .ok config =>
      expect "PR892-08 4 GiB board binds the canonical map"
        (decide (boundMapOf config = rpi5MachineConfig.memoryMap))

/-- PR #892 review round 2: an 8 GiB board reported as two banks either side of
the 4 GiB boundary binds the 8 GiB variant, whose one RAM region the union of
the two covers.  (Until the BCM2712 address-map correction this was the BCM2711
shape — a low aperture ending at `0xFC00_0000` and 64 MiB relocated above 4 GiB
— which the BCM2712 does not have.) -/
def deviceTreeBridge_09_eight_gib_two_banks : IO Unit := do
  let blob := boardDtbRegions [(0, 0x100000000), (0x100000000, 0x100000000)]
  match rpi5PlatformConfigFromDtb blob (fun _ => []) none with
  | .error _ => expect "PR892-09 8 GiB board accepted" false
  | .ok config =>
      expect "PR892-09 config carries both reported regions"
        (decide (config.machineConfig.memoryMap.length = 2))
      expect "PR892-09 8 GiB board binds the 8 GiB variant"
        (decide (boundMapOf config = variantMap 8))

/-- PR #892 review round 2: a board between two variants binds the largest it
covers — 3 GiB is accepted and runs on the 2 GiB map.  The lost-resource
direction: the boot declares less RAM than the board has and never more. -/
def deviceTreeBridge_10_between_variants_binds_largest_covered : IO Unit := do
  match rpi5PlatformConfigFromDtb (boardDtb 0xC0000000) (fun _ => []) none with
  | .error _ => expect "PR892-10 3 GiB board accepted" false
  | .ok config =>
      expect "PR892-10 3 GiB board binds the 2 GiB variant"
        (decide (boundMapOf config = variantMap 2))

/-- PR #892 review round 2 (the negative a size derivation would miss): 4 GiB
of RAM at a foreign base covers no variant — the binding checks *where* the
RAM is, not how much — so the board is refused, not bound the 4 GiB map over
memory the BCM2712 does not put there. -/
def deviceTreeBridge_11_foreign_base_refused : IO Unit := do
  match rpi5PlatformConfigFromDtb (boardDtbRegions [(0x40000000, 0x100000000)]) (fun _ => []) none with
  | .error .boardDoesNotMatchBinding =>
      expect "PR892-11 RAM at a foreign base refused" true
  | _ => expect "PR892-11 RAM at a foreign base refused" false

/-- PR #892 review round 2: the union coverage reaches the bridge end to end —
a 4 GiB board reported as two adjacent halves binds the canonical map, where
the single-entry reading refused it. -/
def deviceTreeBridge_12_split_aperture_binds_canonical_map : IO Unit := do
  let blob := boardDtbRegions [(0, 0x80000000), (0x80000000, 0x80000000)]
  match rpi5PlatformConfigFromDtb blob (fun _ => []) none with
  | .error _ => expect "PR892-12 split-aperture board accepted" false
  | .ok config =>
      expect "PR892-12 split-aperture board binds the canonical map"
        (decide (boundMapOf config = rpi5MachineConfig.memoryMap))
  -- The gap variant of the same board: the halves do not meet, so the 4 GiB
  -- member is NOT covered and the board binds the largest member it does
  -- cover — the 2 GiB one, whose aperture lies entirely in the first half.
  -- The walk stops at the gap (`memoryRegionCovered_gap_refused`); what the
  -- boot does with that is the lost-resource direction, never a false claim.
  let gapped := boardDtbRegions [(0, 0x80000000), (0x80200000, 0x7FE00000)]
  match rpi5PlatformConfigFromDtb gapped (fun _ => []) none with
  | .error _ => expect "PR892-12 NEGATIVE: a gapped board still boots on what it covers" false
  | .ok config =>
      expect "PR892-12 NEGATIVE: a gap between the halves refuses the 4 GiB member"
        (decide (boundMapOf config ≠ rpi5MachineConfig.memoryMap))
      expect "PR892-12 NEGATIVE: a gapped 4 GiB board binds the 2 GiB variant"
        (decide (boundMapOf config = variantMap 2))

/-- PR #892 review round 2: the direct entry's fallback — a caller describing no
memory at all (the model default) is bound the **smallest** variant, never the
4 GiB default: a configuration that claims no RAM a Raspberry Pi 5 lacks. -/
def deviceTreeBridge_13_direct_path_fallback_is_smallest : IO Unit := do
  let bare : PlatformConfig :=
    { initialObjects := [],
      machineConfig := defaultMachineConfig, bootVSpaceRoot := none }
  -- WS-BP BP7.10: an account reporting no RAM from `0` binds the smallest
  -- variant at the admissible floor — the least first-gigabyte RAM the
  -- deployment stands on.
  expect "PR892-13 an empty account binds the smallest variant at the floor"
    (decide (boundMapOf bare =
      rpi5MemoryMapForConfig { rpi5SmallestVariant with lowRamTop := rpi5LowRamTopFloor }))
  expect "PR892-13 NEGATIVE: an empty account is not bound the 4 GiB default"
    (decide (boundMapOf bare ≠ rpi5MachineConfig.memoryMap))
  let canonical : PlatformConfig := { bare with machineConfig := rpi5MachineConfig }
  expect "PR892-13 the canonical account binds the canonical map"
    (decide (boundMapOf canonical = rpi5MachineConfig.memoryMap))
  expect "PR892-13 every variant is well formed"
    (rpi5Variants.all (fun v => (rpi5MachineConfigForVariant v).wellFormed))
  expect "PR892-13 the family is ascending"
    (decide (rpi5Variants.Pairwise (fun a b => a.ramSize ≤ b.ramSize)))

/-- **PR #892 review round 6**: every register block a peripheral node declares
becomes its own entry, so a GIC carrying both windows in one `reg` satisfies the
binding's MMIO coverage.  Before this cut only the first block was read and the
board was refused with `boardDoesNotMatchBinding`. -/
def deviceTreeBridge_22_every_register_block_is_a_window : IO Unit := do
  match DeviceTree.fromDtbFull singleGicNodeBoardDtb rpi5MachineConfig.physicalAddressWidth with
  | .error _ => expect "RR892-22 the single-GIC-node board parses" false
  | .ok dt =>
    expect "RR892-22 the distributor window is present"
      (dt.peripherals.any (fun d => d.base.toNat == 0x107FFF9000))
    expect "RR892-22 the CPU-interface window is present too"
      (dt.peripherals.any (fun d => d.base.toNat == 0x107FFFA000 && d.size == 0x2000))
  match rpi5PlatformConfigFromDtb singleGicNodeBoardDtb (fun _ => []) none with
  | .ok _ => expect "RR892-22 the board is accepted" true
  | .error _ => expect "RR892-22 the board is accepted" false

/-- **PR #892 review round 6**: a region that starts inside a bus window but
runs past its end has no contiguous parent address, so it is not reported.

`translateThroughFdtRanges` checked containment of the *base* and the classifier
then carried the node's full `size` through untouched, so such a node was
offered to the MMIO coverage check as a mapped region of that length — bytes the
parent bus does not map.  The mutation this pins keeps the node inside the
window and grows only its size. -/
def deviceTreeBridge_23_extent_past_the_window_is_refused : IO Unit := do
  -- A bus mapping child `[0, 0x2000)` to parent `0x1_0000_0000`.
  let bus := fun (childSize : UInt64) =>
    mkBus "narrow-bus" 0x10000000 (mkRangesProperty 0 0x100000000 0x2000)
      [{ name := "device@0"
         properties :=
           [ { name := "reg", value := mkRegProperty 0x1000 childSize }
           , { name := "compatible", value := ByteArray.mk #[0x61, 0x72, 0x6D, 0x00] } ]
         children := [] }]
  let fits := extractPeripherals [bus 0x1000] 1024
  expect "RR892-23 a region inside the window is translated and reported"
    (fits.any (fun d => d.name == "device@0" && d.base.toNat == 0x100001000))
  let overruns := extractPeripherals [bus 0x2000] 1024
  expect "NEGATIVE RR892-23 a region running past the window is not reported"
    (!overruns.any (fun d => d.name == "device@0"))
  -- The bus itself is unaffected either way — it is addressed in its parent's
  -- space, not its own.
  expect "RR892-23 the bus is still discovered in both"
    (fits.any (fun d => d.name == "narrow-bus") &&
     overruns.any (fun d => d.name == "narrow-bus"))

/-- **PR #892 review round 5 audit**: every available top-level `/memory` node
contributes, not the first.

Found by auditing the pairs WS-XV registers rather than by review: the Rust
walker folds each node's extents into one store as it passes them, so a board
reporting its low aperture and its high bank as two nodes was read whole there
and truncated to its first node here — the two implementations answering "which
memory does this blob declare" differently. -/
def deviceTreeBridge_18_every_memory_node_contributes : IO Unit := do
  match DeviceTree.fromDtbFull twoMemoryNodeDtb rpi5MachineConfig.physicalAddressWidth with
  | .error _ => expect "RR892-18 the two-node board parses" false
  | .ok dt =>
    let ram := dt.machineConfig.memoryMap.filter (fun r => r.kind == MemoryKind.ram)
    expect "RR892-18 both memory nodes contribute" (decide (ram.length = 2))
    expect "RR892-18 the high bank is present"
      (ram.any (fun r => r.base.toNat == 0x100000000))
  -- And the bridge binds the variant the two nodes together cover, not the one
  -- the first node alone would: 8 GiB, whose map the binding installs.
  match rpi5PlatformConfigFromDtb twoMemoryNodeDtb (fun _ => []) none with
  | .error _ => expect "RR892-18 the two-node board is accepted" false
  | .ok config =>
    expect "RR892-18 the bound map is the 8 GiB variant's"
      (decide (boundMapOf config = variantMap 8))

/-- **PR #892 review round 5 audit**: the root's declared cell widths govern the
`reg`, as they do on the Rust side; the Lean path read a fixed two-cell stride
and would have mis-parsed a one-cell board entirely. -/
def deviceTreeBridge_19_root_cell_widths_are_honoured : IO Unit := do
  match DeviceTree.fromDtbFull singleCellBoardDtb rpi5MachineConfig.physicalAddressWidth with
  | .error _ => expect "RR892-19 a one-cell board parses" false
  | .ok dt =>
    let ram := dt.machineConfig.memoryMap.filter (fun r => r.kind == MemoryKind.ram)
    expect "RR892-19 the one-cell reg reads as one region" (decide (ram.length = 1))
    expect "RR892-19 …at the declared base and size"
      (ram.any (fun r => r.base.toNat == 0 && r.size == 0xFC000000))

/-- **PR #892 review round 5 audit**: a `reg` that is not a whole number of
pairs fails the whole query closed, as the retired Rust walker's did — rather than
contributing the entries before the partial one. -/
def deviceTreeBridge_20_partial_reg_pair_refused : IO Unit := do
  match DeviceTree.fromDtbFull truncatedRegBoardDtb rpi5MachineConfig.physicalAddressWidth with
  | .ok _ => expect "RR892-20 a partial reg pair is refused" false
  | .error _ => expect "RR892-20 a partial reg pair is refused" true

/-- **PR #892 review round 5 audit**: `memory@` with no unit address is not a
memory node, matching `is_memory_node_name`. -/
def deviceTreeBridge_21_empty_unit_address_is_not_memory : IO Unit := do
  match DeviceTree.fromDtbFull emptyUnitAddressDtb rpi5MachineConfig.physicalAddressWidth with
  | .ok _ => expect "RR892-21 memory@ with no unit address is not memory" false
  | .error _ => expect "RR892-21 memory@ with no unit address is not memory" true

/-- **PR #892 review round 5**: a structure block that simply stops is refused.

The intact fixture parses and the truncated one does not — the mutation keeps
the `/memory` node and the peripherals intact and breaks only the *walk*, which
is the relation.  Before this cut `parseFdtNodes` returned the nodes it had
collected and `fromDtbFull` reported `.ok`, so the bridge decided RAM and MMIO
coverage from a prefix nothing had validated. -/
def deviceTreeBridge_14_unterminated_blob_refused : IO Unit := do
  match DeviceTree.fromDtbFull (boardDtb 0x100000000) rpi5MachineConfig.physicalAddressWidth with
  | .ok _ => pure ()
  | .error _ => expect "RR892-14 the intact fixture still parses" false
  match DeviceTree.fromDtbFull unterminatedBoardDtb rpi5MachineConfig.physicalAddressWidth with
  | .ok _ => expect "RR892-14 an unterminated structure block is refused" false
  | .error _ => expect "RR892-14 an unterminated structure block is refused" true
  match rpi5PlatformConfigFromDtb unterminatedBoardDtb (fun _ => []) none with
  | .ok _ => expect "RR892-14 the bridge refuses it too" false
  | .error _ => expect "RR892-14 the bridge refuses it too" true

/-- **PR #892 review round 5**: an unknown token is refused rather than read as
the end of the tree. -/
def deviceTreeBridge_15_unknown_token_refused : IO Unit := do
  match DeviceTree.fromDtbFull unknownTokenBoardDtb rpi5MachineConfig.physicalAddressWidth with
  | .ok _ => expect "RR892-15 an unknown token is refused" false
  | .error _ => expect "RR892-15 an unknown token is refused" true

/-- **PR #892 review round 5**: a `/memory` node the firmware marked unavailable
is not the machine's RAM, so a board whose only memory is withheld does not
boot — the Lean twin of round 4's Rust `status` filter, on the parser the bridge
actually reads. -/
def deviceTreeBridge_16_disabled_memory_refused : IO Unit := do
  for status in ["disabled", "reserved", "fail", "fail-ecc"] do
    match DeviceTree.fromDtbFull (boardDtbWithMemoryStatus status)
        rpi5MachineConfig.physicalAddressWidth with
    | .ok _ => expect "RR892-16 a withheld memory node is refused" false
    | .error _ => expect "RR892-16 a withheld memory node is refused" true
  for status in ["okay", "ok"] do
    match rpi5PlatformConfigFromDtb (boardDtbWithMemoryStatus status) (fun _ => []) none with
    | .ok _ => expect "RR892-16 an operational memory node is accepted" true
    | .error _ => expect "RR892-16 an operational memory node is accepted" false

/-- **PR #892 review round 5**: a `memory@…` under `/reserved-memory` is a
carve-out at depth 2, not an aperture, and is not read as the machine's RAM —
the depth restriction the Rust `/memory` walker applied (retired at WS-BP BP2.6)
and the Lean selector did not. -/
def deviceTreeBridge_17_reserved_memory_child_is_not_ram : IO Unit := do
  match DeviceTree.fromDtbFull reservedMemoryOnlyDtb rpi5MachineConfig.physicalAddressWidth with
  | .ok _ => expect "RR892-17 a reserved-memory child is not the machine's RAM" false
  | .error _ => expect "RR892-17 a reserved-memory child is not the machine's RAM" true

/-- **PR #892 review round 8**: an MMIO window is covered by the device that
belongs there, not by whatever happens to occupy the address.
-/
def review8_mmio_windows_require_the_right_devices : IO Unit := do
  let width := rpi5MachineConfig.physicalAddressWidth
  -- The control: the canonical board declares `arm,pl011` and `arm,gic-400`.
  match DeviceTree.fromDtbFull (boardDtb 0x100000000) width with
  | .error _ => expect "review8 the canonical board still parses" false
  | .ok dt =>
    expect "review8 the canonical board's devices cover the binding's windows"
      (deviceTreeCoversMmioRegions dt requiredMmioWindows)
    -- ...and the identity is what is being read, not the name or the address.
    expect "review8 the UART is discovered as a PL011"
      (dt.peripherals.any (fun d => d.compatible.contains "arm,pl011"))
    expect "review8 the GIC blocks are discovered as a GIC-400"
      ((dt.peripherals.filter (fun d => d.compatible.contains "arm,gic-400")).length == 2)
  -- The mutation: same windows, different devices.
  match DeviceTree.fromDtbFull wrongDevicesAtRightWindowsDtb width with
  | .error _ => expect "review8 the wrong-device board still parses" false
  | .ok dt =>
    -- Every extent the binding asks for is present — this is what the old
    -- extent-only predicate saw, and why it accepted the board.
    expect "review8 every required extent is present on the wrong-device board"
      (requiredMmioWindows.all fun w =>
        dt.peripherals.any fun d =>
          d.base.toNat ≤ w.region.base.toNat
            && w.region.endAddr ≤ d.base.toNat + d.size)
    expect "NEGATIVE review8 the wrong devices do not satisfy the binding"
      (!deviceTreeCoversMmioRegions dt requiredMmioWindows)
  -- And the bridge refuses the board rather than binding it.
  match rpi5PlatformConfigFromDtb wrongDevicesAtRightWindowsDtb (fun _ => []) none with
  | .ok _ => expect "NEGATIVE review8 the bridge refuses the wrong-device board" false
  | .error _ => expect "NEGATIVE review8 the bridge refuses the wrong-device board" true

/-- **The `v0.36.2` audit**: the binding's UART window is the register block
the device tree declares — `bcm2712.dtsi`'s `serial@7d001000` is
`reg = <0x7d001000 0x200>` — and not the PL011's nominal 4 KiB page.
`deviceTreeCoversMmioRegions` requires the board's block to *contain* the
window, so a `0x1000` window against the board's `0x200` block was refused and
the boot halted on every real board; no fixture could show it because every
fixture's UART node was built from the binding's own constant.  Three boards
decide it: the dtsi's block is accepted, a wider block is accepted (a window
inside a larger aperture is still inside it), and a block narrower than the
window is refused as `.boardDoesNotMatchBinding` — which is what the retired
`0x1000` window did to the real board. -/
def uartWindowIsTheDeviceTreesRegisterBlock : IO Unit := do
  expect "audit the binding's UART window is the dtsi's 0x200 block"
    (decide (requiredMmioWindows.head?.map (·.region.size) = some 0x200))
  let verdict (uartSize : Nat) : Bool :=
    match rpi5PlatformConfigFromDtb (boardDtb 0x100000000 (uartSize := uartSize))
        (fun _ => []) none with
    | .ok _ => true
    | .error _ => false
  expect "audit the board's own 0x200 UART block is accepted" (verdict 0x200)
  expect "audit a wider UART block (0x1000) is accepted" (verdict 0x1000)
  expect "NEGATIVE audit a UART block narrower than the window (0x100) is refused"
    (!verdict 0x100)
  match rpi5PlatformConfigFromDtb (boardDtb 0x100000000 (uartSize := 0x100))
      (fun _ => []) none with
  | .error .boardDoesNotMatchBinding =>
      expect "NEGATIVE audit the narrow block is refused as a board mismatch" true
  | _ => expect "NEGATIVE audit the narrow block is refused as a board mismatch" false

/-- **The `v0.36.2` audit**: a `ranges` walk that runs out of fuel refuses,
rather than answering the prefix it had parsed — a partial translation table
is exactly the fail-open shape `parseFdtRanges`'s own docstring retires for a
partial *entry*.  Unreachable at the default fuel (`bytes.size / 4 + 1`: one
unit per entry, which is at least one 4-byte cell, plus the one unit the walk
spends observing the property's end); this drives the exhaustion arm directly,
with the retired reading computed beside it, and pins that the end costs a
unit — three entries need four. -/
def rangesWalkStarvedOfFuelRefuses : IO Unit := do
  let entry (c p l : Nat) : Array UInt8 := be64 c ++ be64 p ++ be64 l
  let bytes := ByteArray.mk (entry 0 0x1000 0x100 ++ entry 0x100 0x2000 0x100
    ++ entry 0x200 0x3000 0x100)
  -- `FdtRangeEntry` derives no `DecidableEq`; compare the entries' fields.
  let fields (r : Option (List FdtRangeEntry)) : Option (List (Nat × Nat × Nat)) :=
    r.map (·.map fun e => (e.childBase, e.parentBase, e.length))
  let whole := fields (parseFdtRanges bytes 2 2 2)
  expect "audit the whole ranges property parses to three entries"
    (whole == some [(0, 0x1000, 0x100), (0x100, 0x2000, 0x100), (0x200, 0x3000, 0x100)])
  -- The retired reading: the prefix the two units of fuel reached.
  let retiredPrefix := whole.map (·.take 2)
  expect "audit the retired reading would answer a two-entry prefix"
    (retiredPrefix == some [(0, 0x1000, 0x100), (0x100, 0x2000, 0x100)])
  expect "NEGATIVE audit a walk starved of fuel refuses the whole property"
    (parseFdtRanges bytes 2 2 2 (fuel := 2)).isNone
  -- Three entries parsed and the end never observed is still exhaustion.
  expect "NEGATIVE audit fuel for the entries alone leaves the end unobserved"
    (parseFdtRanges bytes 2 2 2 (fuel := 3)).isNone
  expect "audit one unit per entry plus one for the end is enough"
    (fields (parseFdtRanges bytes 2 2 2 (fuel := 4)) == whole)

/-- **WS-BP BP7.1**: a configured frame is refused at boot.  A frame is
authority over the page at its `base`, so admitting one would hand whoever holds
its capability memory no boot check has placed; frames are carved from the
boot's untypeds instead.  The CONTROL is the aligned, ordinary-memory frame the
kernel *would* build — refused all the same, because the refusal is about the
kind, not the frame's shape — and the Prop side (`bootSafeObject`'s last
conjunct) is the same answer, by `bootSafeObjectCheck_not_frame`. -/
def bootRefusesConfiguredFrames : IO Unit := do
  let frame : FrameObject := { base := PAddr.ofNat 0x10000000 }
  expect "BP7.1 the frame is well formed (page aligned)" (decide frame.wellFormed)
  expect "NEGATIVE BP7.1 a configured frame is refused by the boot check"
    (!bootSafeObjectCheck (.frame frame))
  expect "NEGATIVE BP7.1 a configured device frame is refused too"
    (!bootSafeObjectCheck (.frame { frame with isDevice := true }))
  expect "BP7.1 no RPi5 deployment object is a frame"
    (rpi5Variants.all fun v =>
      (rpi5InitialObjectsFor v).all fun e =>
        match e.obj with
        | .frame _ => false
        | _ => true)

/-- **The boot keeps every untyped clear of the devices the kernel drives**
(`untypedClearOfKernelDevices`, over `MachineConfig.kernelDevices`), as seL4
hands out no device untyped over the kernel's own devices.  A device untyped
over the GIC distributor lies inside the declared SoC device window, so the
other placement checks pass it, and only this one refuses it; the control, a
device untyped elsewhere in that window, is accepted, so the refusal is about
the kernel's device and not about device untypeds. -/
def bootRefusesUntypedOverKernelDevice : IO Unit := do
  let entry (base : PAddr) : SeLe4n.Platform.Boot.ObjectEntry :=
    { id := ObjId.ofNat 200
      obj := .untyped { regionBase := base, regionSize := 0x1000, isDevice := true }
      hSlots := fun _ h => nomatch h
      hMappings := fun _ h => nomatch h }
  let config (base : PAddr) : SeLe4n.Platform.Boot.PlatformConfig :=
    { machineConfig := rpi5MachineConfig, initialObjects := [entry base] }
  expect "the RPi5 configuration names its MMIO windows as the kernel's devices"
    (decide (rpi5MachineConfig.kernelDevices = mmioRegions))
  expect "CONTROL a device untyped in the SoC window clear of the kernel's devices is well-formed"
    ((config socPeripheralBase).wellFormed == true)
  expect "NEGATIVE a device untyped over the GIC distributor is refused by the placement check"
    (SeLe4n.Platform.Boot.untypedPlacementRespected (config gicDistributorBase) == false)
  expect "...and only by the device clearance: it is inside a declared device region"
    (SeLe4n.Platform.Boot.untypedWithinDeclaredRegion rpi5MachineConfig
      { regionBase := gicDistributorBase, regionSize := 0x1000, isDevice := true })
  expect "...and the refusal names the placement conjunct"
    ((config gicDistributorBase).wellFormed == false &&
      SeLe4n.Platform.Boot.wellFormedDiagnostic (config gicDistributorBase) ==
        SeLe4n.Platform.Boot.untypedPlacementBootError)
  expect "NEGATIVE a device untyped over the console UART is refused too"
    (SeLe4n.Platform.Boot.untypedPlacementRespected (config uart0Base) == false)
  expect "NEGATIVE the checked boot refuses the GIC-distributor untyped"
    ((SeLe4n.Platform.Boot.bootFromPlatformChecked (config gicDistributorBase)).isOk == false)

/-- **The `v0.36.2` audit**: a boot untyped is *pristine* — nothing carved
(`children = []`) and no ancestry (`parent = none`).  `bootSafeUntypedCheck`
accepted every record, so a configuration could ship children naming objects
the boot never created; the check, the `bootSafeObject` clause and the
soundness bridge carry the conditions.  (Since WS-ZA ZA5.4 part 13 the free
index is in the capability, not the untyped, so the record has no carve
position of its own to check.)  Each negative moves exactly one field off the
pristine control. -/
def bootUntypedMustBePristine : IO Unit := do
  let pristine : UntypedObject :=
    { regionBase := PAddr.ofNat 0x10000000, regionSize := 0x1000 }
  expect "audit a pristine boot untyped is admitted"
    (bootSafeObjectCheck (.untyped pristine))
  expect "NEGATIVE audit a boot untyped with a child is refused"
    (!bootSafeObjectCheck (.untyped
      { pristine with children := [{ objId := ObjId.ofNat 60, offset := 0, size := 0x100 }] }))
  expect "NEGATIVE audit a boot untyped with a parent is refused"
    (!bootSafeObjectCheck (.untyped { pristine with parent := some (ObjId.ofNat 6) }))
  -- The deployment's own untypeds are pristine, so the clause costs it nothing.
  expect "audit every RPi5 deployment untyped is pristine"
    (rpi5Variants.all fun v =>
      (rpi5InitialObjectsFor v).all fun e =>
        match e.obj with
        | .untyped ut => bootSafeUntypedCheck ut
        | _ => true)

/-- **WS-BP BP7.10** — the `v0.36.2` audit's finding, closed.  A Raspberry Pi
5's firmware reports its RAM as three ranges — `[0, 0x80000)`,
`[0x80000, 0x3fc00000)` and `[0x40000000, top)` — withholding a few MiB at the
top of the first gigabyte for itself (Pi 5 8 GiB Rev 1.1 and CM5 4 GiB Rev 1.0
accounts read 2026-09-25: `0x3fbfffff` and `0x3fafffff`).  Until this row every
variant declared `[0, ramSize)` whole, so no variant was covered and the bridge
refused every real board.  The deployment's first-gigabyte RAM is now derived
from the account (`rpi5LowRamTopFor`), so the board is accepted, bound to the
8 GiB member cut at `0x3fc00000`, and the root task's untypeds describe the
reported RAM outside the kernel's extent and nothing the firmware kept, less
the top pages of each region, which hold its region map.  The negative is the retired reading: the uncut members are covered by none of the
account's ranges.  The shared corpus carries the same account as
`eight_gib_rpi5_firmware`. -/
def realFirmwareAccountBindsTheReportedRam : IO Unit := do
  let firmwareAccount : List (Nat × Nat) :=
    [(0, 0x80000), (0x80000, 0x3fb80000), (0x40000000, 0x1c0000000)]
  -- `v0.36.36`: with the tree's own `atf@0` reservation, which the parser
  -- subtracts — the account a real board produces.
  let blob := boardDtbRegions firmwareAccount (atf := true)
  let cut : BCM2712Config := { ramSize := 8 * 1024 * 1024 * 1024, lowRamTop := 0x3fc00000 }
  match DeviceTree.fromDtbFull blob rpi5MachineConfig.physicalAddressWidth with
  | .error _ => expect "BP7.10 the firmware's account parses" false
  | .ok dt =>
      expect "v0.36.36 the parsed account begins at the image origin (atf@0 subtracted)"
        (classifyAddress (PAddr.ofNat 0) dt.machineConfig.memoryMap != .ram &&
          classifyAddress (PAddr.ofNat 0x80000) dt.machineConfig.memoryMap == .ram)
      expect "v0.36.36 RETIRED the reach from 0 is nothing, so the pre-v0.36.36 derivation refused"
        (Platform.Boot.ramReachFrom dt.machineConfig 0 == 0)
      expect "BP7.10 the firmware's account binds the 8 GiB member cut at 0x3fc00000"
        (decide (rpi5VariantFor dt.machineConfig = cut))
      expect "BP7.10 NEGATIVE the firmware's account covers no uncut variant"
        (rpi5Variants.all fun v =>
          !machineConfigCovers dt.machineConfig (rpi5MachineConfigForVariant v))
  match kernelEntryBoot? blob with
  | none => expect "BP7.10 the entry boots the deployment on the real firmware account" false
  | some (config, ist) =>
      expect "BP7.10 the entry boots the deployment on the real firmware account" true
      expect "BP7.10 the bound map is the cut member's"
        (decide (boundMapOf config = rpi5MemoryMapForConfig cut))
      expect "BP7.10 the bound map declares the withheld top of the first gigabyte as no RAM"
        (decide (classifyAddress (PAddr.ofNat 0x3fc00000) (boundMapOf config) ≠ .ram))
      expect "v0.36.36 the bound map declares the secure monitor's [0, 0x80000) as no RAM"
        (decide (classifyAddress (PAddr.ofNat 0x7ffff) (boundMapOf config) ≠ .ram) &&
          decide (classifyAddress (PAddr.ofNat 0x80000) (boundMapOf config) = .ram))
      let untypeds : List (Nat × Nat) :=
        ((List.range 3).map rpi5RootTaskUntypedId ++ [rpi5UpperUntypedId]).filterMap fun (id : SeLe4n.ObjId) =>
          match (ist.state.objects[id]? : Option KernelObject) with
          | some (.untyped ut) => some (ut.regionBase.toNat, ut.regionSize)
          | _ => none
      -- Each region's top pages hold its region map (`regionMapBaseOf`), so
      -- each untyped part stops where its map begins — and the last region's
      -- stops four pages lower still, below the root server's reservation
      -- (`untypedExtentsOf`, `rootServerBaseOf`).  WS-SX SX53.1: the first
      -- part is split between the two domains at a 2 MiB boundary, the boot
      -- domain's untyped below the untrusted domain's (`labelledExtentsOf`).
      let reported : List (Nat × Nat) :=
        [(0x10000000, 0x3fc00000 - 0x10000000), (0x40000000, 0x200000000 - 0x40000000)]
      expect "BP7.10 the root task owns exactly the reported RAM outside the kernel's extent, the root server and the region maps"
        (decide (untypeds = SeLe4n.Platform.labelledExtentsOf
            (SeLe4n.Platform.untypedExtentsOf reported)) &&
          decide (SeLe4n.Platform.untypedExtentsOf reported =
            [(0x10000000, 0x2fa82000), (0x40000000, 0x1bf202000)]) &&
          decide (untypeds =
            [(0x10000000, 0x17c00000), (0x40000000, 0x1bf202000), (0x27c00000, 0x17e82000)]) &&
          decide (reported.map SeLe4n.Platform.regionMapBaseOf = [0x3fa82000, 0x1ff206000]) &&
          decide ((reported.getLast?.map SeLe4n.Platform.rootServerBaseOf) = some 0x1ff202000))

/-- The number of RAM regions outside the kernel's reserved extent each fixture
variant has, written by hand from `rpi5MemoryMapForConfig` rather than
computed, so the check below compares the derivation against the map.  One on
every board — the first gigabyte past the extent (WS-BP BP7.10) — and a second
on every board above the gigabyte: the BCM2712's DRAM is contiguous from 0. -/
private def ramUntypedCount : Nat → Nat
  | 1 => 1
  | _ => 2

/-- **WS-BP BP4.4**: the deployment the hardware entry installs boots on every
board the device tree describes — 1, 2, 3 (bound as 2), 4 and 8 GiB — binding
that board's own variant and installing both separation witnesses, and a board
the bridge refuses boots nothing.  `kernelMain_installs` is the theorem; this
runs it on the fixture boards, so a deployment that booted only on the smallest
variant (which is all BP3 proved) would fail here on the first larger one. -/
def kernelEntry_boots_the_deployment_on_every_variant : IO Unit := do
  let boards : List (String × ByteArray × Nat) :=
    [ ("1 GiB", boardDtb 0x40000000, 1), ("2 GiB", boardDtb 0x80000000, 2),
      ("3 GiB", boardDtb 0xC0000000, 2), ("4 GiB", boardDtb 0x100000000, 4),
      ("8 GiB", boardDtbRegions [(0, 0x100000000), (0x100000000, 0x100000000)], 8) ]
  for (name, blob, gib) in boards do
    match kernelEntryBoot? blob with
    | none => expect s!"BP4.4 the entry boots the deployment on a {name} board" false
    | some (config, ist) =>
        expect s!"BP4.4 the entry boots the deployment on a {name} board" true
        expect s!"BP4.4 the {name} board boots on the {gib} GiB variant"
          (decide (boundMapOf config = variantMap gib))
        expect s!"BP4.4 the {name} board installs both separation witnesses"
          (declaredWitnessesInstalled ist.state (PlatformBinding.labeling (platform := RPi5Platform)))
        -- WS-BP BP4.7, BP7.10: the RAM the boot maps outside the kernel's
        -- extent is the RAM the root task owns — one installed boot-domain
        -- untyped per extension of the bound variant, from that extension's
        -- base and inside its part below its region map (`untypedExtentsOf`:
        -- ending at `regionMapBaseOf`, or, on the last extension, at the root
        -- server's reservation `rootServerBaseOf` directly below it), named by
        -- the root CNode at slot `5 + i`, and no untyped id past the last;
        -- WS-SX SX53.1: the first extension's part split with the untrusted
        -- domain's untyped, which covers the rest of it.
        let exts := rpi5BootRamExtensions (rpi5VariantFor config.machineConfig)
        expect s!"BP4.7 the {name} board has {ramUntypedCount gib} RAM untyped(s) outside the kernel's extent"
          (decide (exts.length = ramUntypedCount gib))
        let rootSlots : List (SeLe4n.Slot × Capability) :=
          match ist.state.objects[rpi5RootTaskCNodeId]? with
          | some (.cnode cn) => cn.occupiedSlots
          | _ => []
        let us := SeLe4n.Platform.untypedExtentsOf exts
        for ((e, l), i) in (exts.zip (SeLe4n.Platform.lowerLabelExtentsOf us)).zipIdx do
          let top := if i + 1 = exts.length then SeLe4n.Platform.rootServerBaseOf e
            else SeLe4n.Platform.regionMapBaseOf e
          let installed := match ist.state.objects[rpi5RootTaskUntypedId i]? with
            | some (.untyped ut) =>
                decide (ut.regionBase.toNat = e.1) &&
                  decide (ut.regionSize = l.2) &&
                  decide (0 < ut.regionSize) &&
                  decide (ut.regionBase.toNat + ut.regionSize ≤ top) &&
                  decide (0 < i → ut.regionBase.toNat + ut.regionSize = top) &&
                  SeLe4n.Platform.regionMapFits e && !ut.isDevice
            | _ => false
          expect s!"BP4.7 the {name} board installs untyped {i} over its extension {i} below its region map" installed
          expect s!"BP4.7 the {name} root CNode names untyped {i} at slot {5 + i} with retype"
            (rootSlots.any fun (sl, cap) =>
              decide (sl = rpi5RootTaskUntypedSlot i) &&
                decide (cap.target = .object (rpi5RootTaskUntypedId i)) &&
                cap.rights.mem .retype)
        expect s!"BP4.7 the {name} board installs no RAM untyped past the last extension"
          (ist.state.objects[rpi5RootTaskUntypedId exts.length]?).isNone
        let firstTop := match exts with
          | [e] => SeLe4n.Platform.rootServerBaseOf e
          | e :: _ => SeLe4n.Platform.regionMapBaseOf e
          | [] => 0
        let upperInstalled :=
          match ist.state.objects[rpi5UpperUntypedId]?, (SeLe4n.Platform.lowerLabelExtentsOf us).head? with
          | some (.untyped ut), some l =>
              decide (ut.regionBase.toNat = l.1 + l.2) &&
                decide (ut.regionBase.toNat + ut.regionSize = firstTop) &&
                decide (0 < ut.regionSize) && !ut.isDevice
          | _, _ => false
        expect s!"SX53.1 the {name} board installs the untrusted domain's untyped over the rest of the first extension"
          upperInstalled
        expect s!"SX53.1 the {name} root CNode names the untrusted domain's untyped at slot {rpi5UpperUntypedSlot} with retype"
          (rootSlots.any fun (sl, cap) =>
            decide (sl = SeLe4n.Slot.ofNat rpi5UpperUntypedSlot) &&
              decide (cap.target = .object rpi5UpperUntypedId) &&
              cap.rights.mem .retype)
  expect "BP4.4 NEGATIVE: a board short of the first-gigabyte floor boots nothing"
    (kernelEntryBoot? (boardDtb 0x10000000)).isNone
  expect "BP4.4 NEGATIVE: an empty blob — what the HAL hands over for an unreadable pointer — boots nothing"
    (kernelEntryBoot? ByteArray.empty).isNone
  expect "BP4.4 NEGATIVE: a board without the binding's MMIO boots nothing"
    (kernelEntryBoot? (boardDtb 0x100000000 (withMmio := false))).isNone

/-- **PR #892 review round 7**: the four bounds findings and the validation one,
each on a blob that keeps every byte the accepting parser read.

Five findings, one defect: every read was bounded by `blob.size` rather than by
the extents the header declares, so `sizeDtStruct` and `sizeDtStrings`
constrained nothing.  `FdtBlob` is the contract that closes the class — a view
built only by `FdtBlob.of?`, whose four accessors refuse an access outside the
block they name — and these fixtures are its witnesses. -/
def review7_declared_block_extents_are_enforced : IO Unit := do
  let width := rpi5MachineConfig.physicalAddressWidth
  -- The control: the same structure block, honestly declared, is accepted.
  match DeviceTree.fromDtbFull (boardDtb 0x100000000) width with
  | .ok _ => expect "review7 the honestly-declared board is still accepted" true
  | .error _ => expect "review7 the honestly-declared board is still accepted" false
  -- R7-1: the terminator sits outside the declared structure block.
  match DeviceTree.fromDtbFull terminatorOutsideStructBlockDtb width with
  | .ok _ =>
    expect "NEGATIVE review7 an FDT_END outside the declared struct block is refused" false
  | .error _ =>
    expect "NEGATIVE review7 an FDT_END outside the declared struct block is refused" true
  -- ...and it is the BOUND that refuses it, not the fuel.  `parseFdtNodes`
  -- defaults its fuel to `sizeDtStruct / 4`, so shrinking what the header
  -- declares also shrinks the budget — a refusal at the default would be
  -- indistinguishable from `.fuelExhausted` and this negative would assert
  -- nothing about the extent.  Parsed at one explicit, generous budget, the
  -- honest blob is accepted and both mutated ones are still refused.
  let fuelProbes : List (String × ByteArray × Bool) :=
    [ ("the honest board", boardDtb 0x100000000, true)
    , ("a short struct block", terminatorOutsideStructBlockDtb, false)
    , ("a short strings block", nameOutsideStringsBlockDtb, false) ]
  for probe in fuelProbes do
    let (label, blob, shouldParse) := probe
    match parseAndValidateFdtHeader blob with
    | none => expect s!"review7 {label} has a valid header" false
    | some hdr =>
      -- The view itself is constructible in every case: each mutation shrinks a
      -- declared block, so it still fits the blob.  What refuses is the
      -- accessor, at the read that leaves the block.
      expect s!"review7 {label} yields a view" (FdtBlob.of? blob hdr).isSome
      let accepted := match parseFdtNodes blob hdr 100000 with
        | .ok _ => true
        | .error _ => false
      expect s!"review7 {label} at a fixed generous fuel" (accepted == shouldParse)
  -- R7-5: a property name sits outside the declared strings block.
  match DeviceTree.fromDtbFull nameOutsideStringsBlockDtb width with
  | .ok _ =>
    expect "NEGATIVE review7 a name outside the declared strings block is refused" false
  | .error _ =>
    expect "NEGATIVE review7 a name outside the declared strings block is refused" true
  -- R7-2: the root is the memory node, and two root-level siblings.
  match DeviceTree.fromDtbFull memoryNamedRootDtb width with
  | .ok _ => expect "NEGATIVE review7 a root named memory@0 is not the machine's RAM" false
  | .error _ => expect "NEGATIVE review7 a root named memory@0 is not the machine's RAM" true
  match DeviceTree.fromDtbFull twoRootDtb width with
  | .ok _ => expect "NEGATIVE review7 two root-level siblings are refused" false
  | .error _ => expect "NEGATIVE review7 two root-level siblings are refused" true
  -- R7-4: the returned configuration satisfies the invariant the type documents.
  match DeviceTree.fromDtbFull overlappingMemoryDtb width with
  | .ok _ => expect "NEGATIVE review7 an overlapping memory map is refused" false
  | .error _ => expect "NEGATIVE review7 an overlapping memory map is refused" true
  -- ...and every accepted tree satisfies it, which is the positive half.
  match DeviceTree.fromDtbFull (boardDtb 0x100000000) width with
  | .ok dt => expect "review7 an accepted device tree validates" dt.validate
  | .error _ => expect "review7 an accepted device tree validates" false


/-- **PR #892 review round 9**: the four parser findings and the two reservation
sources, each on a blob that keeps every byte the accepting parser read. -/
def review9_parser_conformance_and_reservations : IO Unit := do
  let width := rpi5MachineConfig.physicalAddressWidth
  -- The control: the canonical board, and the same board built through the
  -- reservation-aware assembler with no reservations, are both accepted.
  match DeviceTree.fromDtbFull (boardDtb 0x100000000) width with
  | .ok _ => expect "review9 the canonical board is accepted" true
  | .error _ => expect "review9 the canonical board is accepted" false
  match DeviceTree.fromDtbFull
      (assembleDtbReserving (canonicalBodyWithMemory (be64 0 ++ be64 0x100000000)) []) width with
  | .ok dt =>
    expect "review9 a real but empty reservation block changes nothing"
      (dt.machineConfig.memoryMap.any (fun r => r.kind == .ram && r.size == 0x100000000))
  | .error _ => expect "review9 a real but empty reservation block changes nothing" false
  -- A blob demanding a newer parser is refused (§5.1 header compatibility).
  match DeviceTree.fromDtbFull futureVersionBoardDtb width with
  | .ok _ => expect "NEGATIVE review9 a blob needing a newer parser is refused" false
  | .error _ => expect "NEGATIVE review9 a blob needing a newer parser is refused" true
  -- A property after a child (§5.4.2) is refused rather than applied backwards.
  match DeviceTree.fromDtbFull latePropertyBoardDtb width with
  | .ok _ => expect "NEGATIVE review9 a property after a child node is refused" false
  | .error _ => expect "NEGATIVE review9 a property after a child node is refused" true
  -- A duplicate property name (§2.2.4) is refused rather than resolved to
  -- whichever occurrence a given consumer happens to read.
  match DeviceTree.fromDtbFull duplicateStatusBoardDtb width with
  | .ok _ => expect "NEGATIVE review9 a duplicate property name is refused" false
  | .error _ => expect "NEGATIVE review9 a duplicate property name is refused" true
  -- Both reservation sources are subtracted from the discovered RAM.
  for (label, blob) in
      [("the header block", headerReservedBoardDtb),
       ("a /reserved-memory child", reservedMemoryNodeBoardDtb)] do
    match DeviceTree.fromDtbFull blob width with
    | .error _ => expect s!"review9 {label}: the board still parses" false
    | .ok dt =>
      expect s!"review9 {label}: the reserved range is not RAM"
        (!dt.machineConfig.memoryMap.any
          (fun r => r.kind == .ram && r.contains (SeLe4n.PAddr.ofNat 0xF0800000)))
      expect s!"review9 {label}: the RAM below it survives"
        (dt.machineConfig.memoryMap.any
          (fun r => r.kind == .ram && r.contains (SeLe4n.PAddr.ofNat 0x1000)))
      expect s!"review9 {label}: the RAM above it survives"
        (dt.machineConfig.memoryMap.any
          (fun r => r.kind == .ram && r.contains (SeLe4n.PAddr.ofNat 0xF1000000)))
  -- **The RR7 audit round**: a reservation block this parser cannot read whole
  -- is refused, not read as far as it goes.  The list is a set of
  -- *subtractions*, so a dropped entry hands the range back and the map then
  -- permits access to memory the firmware reserved -- the fail-open direction
  -- for a scanner that builds requirements.
  --
  -- Each mutation below is **preserving**: every reservation byte the accepted
  -- fixture carries is still there, and only the relation moves.
  let reservedBody := canonicalBodyWithMemory (be64 0 ++ be64 0x100000000)
  -- (a) the control: terminated, and the carve-out is honoured.
  match DeviceTree.fromDtbFull
      (assembleDtbReserving reservedBody [(0xF0000000, 0x1000000)]) width with
  | .error _ => expect "audit the terminated reservation block is accepted" false
  | .ok dt =>
    expect "audit the terminated reservation block is accepted"
      (!dt.machineConfig.memoryMap.any
        (fun r => r.kind == .ram && r.contains (SeLe4n.PAddr.ofNat 0xF0800000)))
  -- (b) the same entries, terminator removed: the block runs into the
  -- structure block.  Before this round the two reservations were returned and
  -- the blob parsed.
  match DeviceTree.fromDtbFull
      (assembleDtbReserving reservedBody [(0xF0000000, 0x1000000)]
        (terminated := false)) width with
  | .ok _ => expect "NEGATIVE audit an unterminated reservation block is refused" false
  | .error _ => expect "NEGATIVE audit an unterminated reservation block is refused" true
  -- (c) no reservation block at all: `offMemRsvmap` = `offDtStruct`, so the
  -- block has no room for even §5.3's terminator.
  match DeviceTree.fromDtbFull (assembleDtbWithoutRsvBlock reservedBody) width with
  | .ok _ => expect "NEGATIVE audit a blob with no reservation block is refused" false
  | .error _ => expect "NEGATIVE audit a blob with no reservation block is refused" true
  -- (d) the walk itself: a fuel smaller than the block's own capacity refuses
  -- rather than truncating, so no caller can obtain a partial list.
  let reservingBlob := assembleDtbReserving reservedBody [(0xF0000000, 0x1000000)]
  match parseAndValidateFdtHeader reservingBlob with
  | none => expect "audit the reserving fixture has a valid header" false
  | some rhdr =>
    match FdtBlob.of? reservingBlob rhdr with
    | none => expect "audit the reserving fixture has a view" false
    | some v =>
      expect "audit the reserving fixture has a view" true
      expect "audit the block's own capacity reads it whole" v.reservations.isSome
      expect "NEGATIVE audit a fuel below capacity refuses rather than truncating"
        (v.reservations (fuel := 0)).isNone
  -- (e) the sibling site: a `/reserved-memory` child whose `reg` is not a whole
  -- number of tuples at the declared cell widths.  Same direction, same file --
  -- dropping it hands the range back.  The mutation keeps the child, its
  -- `reg` property and the declared cells, and removes eight bytes from the
  -- tuple.
  let reservedChild (regBytes : Array UInt8) : Array UInt8 :=
    fdtBeginNode "reserved-memory"
      ++ fdtProp addressCellsNameOff (be32 2) ++ fdtProp sizeCellsNameOff (be32 2)
      ++ (fdtBeginNode "firmware@f0000000"
          ++ fdtProp regNameOff regBytes
          ++ fdtEndNodeTok)
      ++ fdtEndNodeTok
  let withReservedChild (regBytes : Array UInt8) : ByteArray :=
    assembleDtb (fdtBeginNode "" ++ rootCellProperties
      ++ (fdtBeginNode "memory@0"
          ++ fdtProp deviceTypeNameOff (fdtString "memory")
          ++ fdtProp regNameOff (be64 0 ++ be64 0x100000000)
          ++ fdtEndNodeTok)
      ++ reservedChild regBytes
      ++ fdtEndNodeTok ++ fdtEndTok)
  match DeviceTree.fromDtbFull
      (withReservedChild (be64 0xF0000000 ++ be64 0x1000000)) width with
  | .error _ => expect "audit a whole reserved-memory reg is accepted" false
  | .ok dt =>
    expect "audit a whole reserved-memory reg is accepted"
      (!dt.machineConfig.memoryMap.any
        (fun r => r.kind == .ram && r.contains (SeLe4n.PAddr.ofNat 0xF0800000)))
  match DeviceTree.fromDtbFull (withReservedChild (be64 0xF0000000)) width with
  | .ok _ =>
    expect "NEGATIVE audit a partial reserved-memory reg is refused" false
  | .error _ =>
    expect "NEGATIVE audit a partial reserved-memory reg is refused" true
  -- (f) **the selector's premise**: §2.2.3 identifies a node by its full path,
  -- which is unique only if siblings have distinct names -- and every selector
  -- here takes the *first* match, so a second `reserved-memory` was not read at
  -- all and its carve-outs were never subtracted.  The mutation keeps both
  -- nodes, both `reg` properties and both declared cell widths, and changes
  -- only the second node's NAME: identical names are refused, distinct ones
  -- parse and both carve-outs land.
  let rsvSibling (nodeName childName : String) (base : Nat) : Array UInt8 :=
    fdtBeginNode nodeName
      ++ fdtProp addressCellsNameOff (be32 2) ++ fdtProp sizeCellsNameOff (be32 2)
      ++ (fdtBeginNode childName
          ++ fdtProp regNameOff (be64 base ++ be64 0x1000)
          ++ fdtEndNodeTok)
      ++ fdtEndNodeTok
  let twoSiblings (secondName : String) : ByteArray :=
    assembleDtb (fdtBeginNode "" ++ rootCellProperties
      ++ (fdtBeginNode "memory@0"
          ++ fdtProp deviceTypeNameOff (fdtString "memory")
          ++ fdtProp regNameOff (be64 0 ++ be64 0x100000000)
          ++ fdtEndNodeTok)
      ++ rsvSibling "reserved-memory" "firmware@a0000000" 0xA0000000
      ++ rsvSibling secondName "firmware@b0000000" 0xB0000000
      ++ fdtEndNodeTok ++ fdtEndTok)
  match DeviceTree.fromDtbFull (twoSiblings "reserved-memory") width with
  | .ok _ => expect "NEGATIVE audit two siblings of one name are refused" false
  | .error _ => expect "NEGATIVE audit two siblings of one name are refused" true
  match DeviceTree.fromDtbFull (twoSiblings "reserved-memory-b") width with
  | .error _ => expect "audit distinct sibling names both carve out" false
  | .ok dt =>
    expect "audit distinct sibling names both carve out"
      (!dt.machineConfig.memoryMap.any
        (fun r => r.kind == .ram && r.contains (SeLe4n.PAddr.ofNat 0xA0000800)))
  -- (g) **the header's validity is one question**.  `validate_fdt_header` has
  -- refused an unaligned or header-overlapping block offset since its audit
  -- pass; `FdtHeader.isValid` checked only `< totalsize`, so the Lean side --
  -- the one WS-BP BP2.6 makes the blob's only reader -- was the permissive one.
  -- The sharpest consequence is a *strings* block over the header: a property's
  -- `nameoff` then resolves into header bytes, and every field there is the
  -- blob author's to choose, so `reg` or `status` can be spelled inside a
  -- `totalsize`.  Each mutation keeps all three blocks byte-for-byte and moves
  -- one offset.
  let canonRsv := 40
  let canonStruct := canonRsv + 16
  let canonStrings := canonStruct + reservedBody.size
  match DeviceTree.fromDtbFull
      (assembleDtbAtOffsets reservedBody canonRsv canonStruct canonStrings) width with
  | .error _ => expect "audit the canonical offsets are accepted" false
  | .ok _ => expect "audit the canonical offsets are accepted" true
  -- Asserted at `parseAndValidateFdtHeader`, **not** through `fromDtbFull`.
  -- Five of these six blobs are refused by the *walk* as well -- a misaligned
  -- structure block yields tokens at offsets no token starts at, a strings
  -- block over the header resolves `nameoff` into bytes that are not a name --
  -- so an end-to-end assertion passes with the header check reverted and tests
  -- nothing about it.  This is the confound this project's own rule warns of:
  -- the outcome had another cause.  Only the reservation-over-header case
  -- discriminates end to end, and it does so through a different fix.
  for (label, r, st, sg) in
      [("an unaligned structure offset", canonRsv, canonStruct + 1, canonStrings),
       ("an unaligned strings offset", canonRsv, canonStruct, canonStrings + 2),
       ("a structure block over the header", canonRsv, 0, canonStrings),
       ("a strings block over the header", canonRsv, canonStruct, 4),
       ("an unaligned reservation block", 44, canonStruct, canonStrings),
       ("a reservation block over the header", 8, canonStruct, canonStrings)] do
    expect s!"NEGATIVE audit {label} fails header validation"
      (!(parseAndValidateFdtHeader (assembleDtbAtOffsets reservedBody r st sg)).isSome)
    -- ...and the blob does not parse either, which is the property a caller
    -- relies on.  Kept beside the header assertion rather than instead of it.
    match DeviceTree.fromDtbFull (assembleDtbAtOffsets reservedBody r st sg) width with
    | .ok _ => expect s!"NEGATIVE audit {label} is refused" false
    | .error _ => expect s!"NEGATIVE audit {label} is refused" true
  -- ...and the version that carries the field this parser reads.  `size_dt_struct`
  -- enters the header at 17, so a v16 header ends before it; both parsers read
  -- byte 36 regardless.  The refusal now names the version.
  expect "NEGATIVE audit a header below the minimum version is refused"
    (!(parseAndValidateFdtHeader
        (assembleDtbVersioned reservedBody 16)).isSome)
  expect "audit the minimum version itself is accepted"
    (parseAndValidateFdtHeader (assembleDtbVersioned reservedBody 17)).isSome
  -- A disabled bus hides its whole subtree, not only itself.
  let disabledBus :=
    withStatus (mkBus "gated-bus" 0x10000000 (mkRangesProperty 0 0x100000000 0x200000000)
      [mkPeripheral "hidden-uart" 0x20000000 []]) "disabled"
  expect "NEGATIVE review9 a child of a disabled bus is not discovered"
    (!(extractPeripherals [disabledBus] 1024).any (fun d => d.name == "hidden-uart"))
  let liveBus :=
    mkBus "live-bus" 0x10000000 (mkRangesProperty 0 0x100000000 0x200000000)
      [mkPeripheral "hidden-uart" 0x20000000 []]
  expect "review9 the same child under an operational bus is discovered"
    ((extractPeripherals [liveBus] 1024).any (fun d => d.name == "hidden-uart"))

/-- **PR #892 review round 9**: the runtime contract authorises reads against
the **installed** memory map, not the canonical 4 GiB one.

The preserving mutation for this is the state, not the code: the same address is
asked of the same predicate under two machine configurations the binding can
install.  Before the fix both answered from `rpi5MachineConfig.memoryMap`, so the
1 GiB board authorised a read 2 GiB up — above its RAM and above what the tables
map. -/
def review9_runtime_contract_follows_the_installed_map : IO Unit := do
  let stFor (mc : SeLe4n.MachineConfig) : SystemState :=
    { (default : SystemState) with machine := { (default : MachineState) with memoryMap := mc.memoryMap } }
  let twoGiB := SeLe4n.PAddr.ofNat 0x8000_0000
  -- `v0.36.36`: inside RAM means past the image origin — `[0, 0x80000)` is the
  -- secure monitor's, and no configuration calls it RAM.
  let lowAddr := SeLe4n.PAddr.ofNat 0x81000
  let atfAddr := SeLe4n.PAddr.ofNat 0x1000
  let small := rpi5MachineConfigForVariant rpi5SmallestVariant
  let full := rpi5MachineConfig
  expect "review9 the 4 GiB board authorises a read 2 GiB up"
    (@decide _ (rpi5RuntimeContract.memoryAccessAllowedDecidable (stFor full) twoGiB))
  expect "NEGATIVE review9 the 1 GiB board does not"
    (!@decide _ (rpi5RuntimeContract.memoryAccessAllowedDecidable (stFor small) twoGiB))
  expect "review9 the 1 GiB board still authorises a read inside its RAM"
    (@decide _ (rpi5RuntimeContract.memoryAccessAllowedDecidable (stFor small) lowAddr))
  expect "NEGATIVE v0.36.36 no board authorises a read of the secure monitor's memory"
    (!@decide _ (rpi5RuntimeContract.memoryAccessAllowedDecidable (stFor small) atfAddr) &&
      !@decide _ (rpi5RuntimeContract.memoryAccessAllowedDecidable (stFor full) atfAddr))
  expect "NEGATIVE review9 the restrictive contract agrees on the small board"
    (!@decide _ (rpi5RuntimeContractRestrictive.memoryAccessAllowedDecidable (stFor small) twoGiB))

/-! ## WS-BP BP0.1 — the shared device-tree fixture corpus

`tests/fixtures/dtb/` holds blobs the Rust walk's suite
(`rust/sele4n-hal/src/cmdline.rs`, `dtb_corpus_tests`) consumes too, against one
hand-written manifest rendered by `scripts/generate_dtb_corpus.py`.  Every
fixture the manifest names is read here through the production parse path: its
`structure` verdict is the question both sides answer (the Rust side's
`fdt_structure_check`, which the bootargs reader runs first), and its `/memory`
extents are this parser's alone — WS-BP BP2.6 retired the Rust `/memory` walk.
A refusal added to either side alone fails that side's assertion rather than
passing silently.  Every divergence is collected before the check fails, so one
run names all of them. -/

private def dtbCorpusDir : System.FilePath := "tests/fixtures/dtb"

private def corpusHexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- A corpus `.dtb.hex` file's bytes: `#` starts a comment, whitespace is
ignored, and every other hex digit pair is one byte. -/
private def parseCorpusHex (text : String) : Except String ByteArray := do
  let mut digits : Array Nat := #[]
  for line in text.splitOn "\n" do
    let code := (line.splitOn "#").headD ""
    for c in code.toList do
      if c.isWhitespace then continue
      match corpusHexDigit? c with
      | some d => digits := digits.push d
      | none => throw s!"bad hex digit {repr c}"
  if digits.size % 2 != 0 then throw "odd number of hex digits"
  let mut bytes := ByteArray.empty
  for i in [0:digits.size / 2] do
    bytes := bytes.push (UInt8.ofNat (digits[2 * i]! * 16 + digits[2 * i + 1]!))
  return bytes

private def parseCorpusNat? (s : String) : Option Nat :=
  let digits := (s.trimAscii.toString.dropPrefix "0x").toString
  if digits.isEmpty then none
  else digits.toList.foldl
    (fun acc c => match acc, corpusHexDigit? c with
      | some a, some d => some (a * 16 + d)
      | _, _ => none) (some 0)

/-- A manifest `regions` cell: `refused` is `none`, `-` is `some []`.  The
outer `Option` is the manifest's own well-formedness. -/
private def parseCorpusRegions? (s : String) : Option (Option (List (Nat × Nat))) :=
  match s.trimAscii.toString with
  | "refused" => some none
  | "-" => some (some [])
  | list =>
    (list.splitOn ",").foldr
      (fun pair acc => match acc, pair.splitOn "+" with
        | some (some rest), [b, sz] =>
          match parseCorpusNat? b, parseCorpusNat? sz with
          | some base, some size => some (some ((base, size) :: rest))
          | _, _ => none
        | _, _ => none)
      (some (some []))

/-- The Lean parser's answer to the corpus question: the extents of every
operational top-level `/memory` node, through exactly the steps
`DeviceTree.fromDtbFull` takes before it subtracts reservations — the header,
the whole structure block, the single root, then `memoryRegionsFromNodes`. -/
def corpusDeclaredRegions (blob : ByteArray) : Option (List (Nat × Nat)) :=
  match parseAndValidateFdtHeader blob with
  | none => none
  | some hdr =>
    match parseFdtNodes blob hdr with
    | .error _ => none
    | .ok nodes =>
      match fdtRoot? nodes with
      | none => none
      | some root => (memoryRegionsFromNodes root).map (·.map fun r => (r.base, r.size))

/-- The Lean parser's answer to the structural question both sides share: the
header validates, the structure block parses whole, and it holds a single
unnamed root — the steps `corpusDeclaredRegions` takes before it looks for
memory. -/
def corpusStructureReadable (blob : ByteArray) : Bool :=
  match parseAndValidateFdtHeader blob with
  | none => false
  | some hdr =>
    match parseFdtNodes blob hdr with
    | .error _ => false
    | .ok nodes => (fdtRoot? nodes).isSome

def dtbCorpus_every_fixture_agrees_with_the_manifest : IO Unit := do
  let manifest ← IO.FS.readFile (dtbCorpusDir / "MANIFEST")
  let rows := (manifest.splitOn "\n").filter fun l => !l.trimAscii.isEmpty && !l.startsWith "#"
  let mut failures : Array String := #[]
  let mut checked := 0
  for row in rows do
    match row.splitOn "|" |>.map (fun (x : String) => x.trimAscii.toString) with
    | [name, structureCell, regionsCell] =>
      let hexText ← IO.FS.readFile (dtbCorpusDir / s!"{name}.dtb.hex")
      let readable? : Option Bool := match structureCell with
        | "readable" => some true
        | "refused" => some false
        | _ => none
      match parseCorpusHex hexText, readable?, parseCorpusRegions? regionsCell with
      | .error e, _, _ => failures := failures.push s!"{name}: {e}"
      | _, none, _ => failures := failures.push s!"{name}: malformed structure cell {structureCell}"
      | _, _, none => failures := failures.push s!"{name}: malformed regions cell {regionsCell}"
      | .ok blob, some readable, some expected =>
        checked := checked + 1
        let gotReadable := corpusStructureReadable blob
        if gotReadable != readable then
          failures := failures.push s!"{name}: structure {gotReadable}, manifest {readable}"
        let got := corpusDeclaredRegions blob
        if got != expected then
          failures := failures.push s!"{name}: regions {repr got}, manifest {repr expected}"
        -- A blob refused structurally declares no regions.
        if !readable && expected.isSome then
          failures := failures.push s!"{name}: refused structure with regions"
    | _ => failures := failures.push s!"malformed manifest row: {row}"
  for f in failures do IO.println s!"  corpus divergence: {f}"
  expect s!"WS-BP BP0.1 corpus: {checked} fixtures agree with the manifest"
    (failures.isEmpty && checked == rows.length && checked > 0)
  -- WS-BP BP0.2: the manifest names exactly the fixtures on disk, so a blob
  -- added to the directory without a row — which no suite would read — fails
  -- here as it fails the Rust suite's identical check.
  let entries ← dtbCorpusDir.readDir
  let onDisk := (entries.toList.filterMap fun e =>
    if e.fileName.endsWith ".dtb.hex" then some (e.fileName.dropEnd 8).toString else none)
  let named := rows.filterMap fun row => (row.splitOn "|").head?.map (·.trimAscii.toString)
  expect "WS-BP BP0.2 corpus: every fixture on disk has a manifest row, and no more"
    (onDisk.mergeSort (· ≤ ·) == named.mergeSort (· ≤ ·))

/-! ## WS-BP BP0.4 — the boot-map pair, driven rather than mirrored

`rust/sele4n-hal/src/mmu.rs`'s `boot_mapping_for` is what the boot translation
tables install, and `rpi5MemoryMapForConfig` is the project's canonical BCM2712
map.  They were held together by one Rust test asserting four hand-copied
boundary literals and a comment saying the boundaries "mirror" the Lean map, and
by a shell gate that regex-parsed the Lean source.  This table is emitted from
the Lean map itself: for every RAM variant, the regions it declares and the kind
`classifyAddress` gives at every probe — each region boundary and the byte below
it, address 0, and one address far above every map.  The Rust suite
(`mmu::tests::the_boot_map_agrees_with_the_lean_map`) pushes the same probes,
and its own boundary constants, through `boot_mapping_for` and through a walk of
the tables it builds, and requires the kind the Lean map gives.

**WS-BP BP4.6**: each variant also carries its `extend` lines — the RAM the boot
maps above the guaranteed gigabyte once the verified parse has chosen that
variant (`rpi5BootRamExtensions`).  The Rust suite applies them to its tables
and requires the extended Normal window to be **exactly** that variant's RAM,
on every variant rather than the smallest alone. -/

private def bootMapHex (n : Nat) : String :=
  "0x" ++ String.ofList (Nat.toDigits 16 n)

private def bootMapKindName : SeLe4n.MemoryKind → String
  | .ram => "ram"
  | .device => "device"
  | .reserved => "reserved"

/-- One address far above every variant's map (256 GiB), so the table also
says what lies past the last region. -/
private def bootMapFarProbe : Nat := 0x4000000000

private def bootMapProbes (map : List SeLe4n.MemoryRegion) : List Nat :=
  let edges := map.flatMap fun r => [r.base.toNat, r.endAddr]
  let points := 0 :: bootMapFarProbe :: edges.flatMap fun b => if b == 0 then [0] else [b - 1, b]
  (points.mergeSort (· ≤ ·)).eraseDups

/-- **WS-BP BP7.10**: the configurations the shared boot-map table carries —
every member of `rpi5Variants` (uncut: its first gigabyte whole), and the cut
configurations the firmware accounts in this suite bind: a Raspberry Pi 5
8 GiB's (`rpi5VariantFor_rpi5_firmware_account`), a CM5 4 GiB's, rounded down
off the granule (`rpi5VariantFor_cm5_firmware_account`), and the admissible
floor on the smallest board, so the HAL is driven over the narrowest
first-gigabyte extension the deployment admits as well as the widest. -/
private def bootMapConfigurations : List BCM2712Config :=
  rpi5Variants ++
    [ { ramSize := 8 * 1024 * 1024 * 1024, lowRamTop := 0x3FC00000 },
      { ramSize := 4 * 1024 * 1024 * 1024, lowRamTop := 0x3FA00000 },
      { rpi5SmallestVariant with lowRamTop := rpi5LowRamTopFloor } ]

/-- Every configuration the table carries is one the deployment admits, so
the HAL is never driven over a map the boot would refuse. -/
private theorem bootMapConfigurations_admissible :
    ∀ v ∈ bootMapConfigurations, v.Admissible := by
  intro v hv
  simp only [bootMapConfigurations, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hv
  rcases hv with hv | hv | hv | hv
  · exact rpi5Variants_admissible v hv
  all_goals subst hv; exact ⟨by decide, by decide⟩

private def bootMapTableLines : List String :=
  "# RPi5 boot map: the Lean memory map per RAM configuration (every variant, and firmware-cut ones), and its kind at every probe (Lean/Rust cross-check)"
    -- WS-BP BP3.2: the kernel's reserved extent the bound machine configuration
    -- carries, as `kernelReserved <base> <end>` — read back by the HAL's
    -- `the_kernel_reserved_extent_is_the_lean_and_linker_one` and by
    -- `scripts/check_link_script.py` against `link.ld`'s `KERNEL_RESERVED_END`.
    :: rpi5MachineConfig.kernelReserved.map (fun r =>
        s!"kernelReserved {bootMapHex r.base.toNat} {bootMapHex r.endAddr}")
    -- The v0.36.2 audit: the physical address width the binding declares, as
    -- `physicalAddressWidth <bits>` — read back by the HAL's
    -- `the_lean_physical_address_width_is_the_pe_the_hal_programs_for`, which
    -- holds it to the Cortex-A76 `ID_AA64MMFR0_EL1.PARange` the HAL derives
    -- `TCR_EL1.IPS` from, so the model's bound and the PE's are compared by
    -- running both rather than by two literals each claiming the board.
    ++ [s!"physicalAddressWidth {bootMapHex rpi5MachineConfig.physicalAddressWidth}"]
    -- WS-BP BP7.2: the ASID space the model allocates from, as `asidSpace <n>`
    -- — read back by the HAL's `the_lean_asid_space_is_the_one_the_hal_programs`,
    -- which holds it to the 16-bit hardware ASID `TCR_EL1.AS` selects, so two
    -- model ASIDs can never share one hardware tag.
    ++ [s!"asidSpace {bootMapHex rpi5MachineConfig.maxASID}"]
    -- WS-BP BP7.1: the table-page pool the boot takes each configured address
    -- space's top-level table from, as `tablePool <base> <pages>` — read back by
    -- the HAL's `the_boot_table_pool_is_the_lean_and_linker_one` and by
    -- `scripts/check_link_script.py` against `link.ld`'s `.boot_table_pool`.
    ++ [s!"tablePool {bootMapHex rpi5BootTablePoolBase} {bootMapHex rpi5BootTablePoolPages}"]
    -- ...and the PE count the binding declares, as `declaredCores <n>` — read
    -- back by `boot.rs`'s `lean_declared_core_count_matches_the_rpi5_binding`,
    -- so the handoff's `LEAN_DECLARED_CORE_COUNT` is the binding's `coreCount`
    -- rather than a literal beside a comment naming it.
    ++ [s!"declaredCores {bootMapHex (SeLe4n.Platform.PlatformBinding.coreCount (platform := SeLe4n.Platform.RPi5.RPi5Platform))}"]
    -- ...and the interrupt lines the binding supports (SGIs and PPIs plus
    -- `gicSpiCount` SPIs), as `gicIntIds <n>` — read back by `gic.rs`'s
    -- `the_board_interrupt_lines_are_the_lean_ones`, so the lines the HAL
    -- programs, and requires `GICD_TYPER.ITLinesNumber` to cover at boot, are
    -- the ones the interrupt contract and the IRQ table name.  WS-ZA ZA6.32:
    -- printed from the machine configuration's `interruptLineCount`, the
    -- count the interrupt entry and the acknowledge read, so the HAL's board
    -- is held to the number the kernel refuses lines by.
    ++ [s!"gicIntIds {bootMapHex rpi5MachineConfig.interruptLineCount}"]
    -- The BCM2712 address-map correction (v0.36.2): the MMIO windows the
    -- binding programs, as `mmio <name> <base> <size>`, taken from
    -- `mmioRegions` in order — read back by the HAL's UART and GIC tests, so
    -- `UART0_BASE`, `GICD_BASE` and `GICC_BASE` are compared with the Lean
    -- constants by running both rather than by a literal beside a comment.
    ++ (["uart", "gicd", "gicc"].zip mmioRegions).map (fun (name, r) =>
        s!"mmio {name} {bootMapHex r.base.toNat} {bootMapHex r.size}")
    ++ bootMapConfigurations.flatMap fun v =>
      let map := rpi5MemoryMapForConfig v
      s!"variant {bootMapHex v.ramSize} lowRamTop {bootMapHex v.lowRamTop}"
        :: map.map (fun r =>
            s!"region {bootMapHex r.base.toNat} {bootMapHex r.size} {bootMapKindName r.kind}")
        -- WS-BP BP4.6, BP7.10: what the boot maps outside the kernel's reserved
        -- extent on this configuration, as `extend <base> <size>` — the HAL's
        -- test applies each to its tables through `mmu::extend_boot_tables`
        -- and then requires the Normal window to be exactly this
        -- configuration's RAM, the firmware's withheld top of the first
        -- gigabyte unmapped.
        ++ (rpi5BootRamExtensions v).map (fun e =>
            s!"extend {bootMapHex e.1} {bootMapHex e.2}")
        -- WS-SX SX5.1: what the root task's untypeds cover of each extension
        -- (`untypedExtentsOf`) and where its region map begins, then the
        -- root server's four pages — the HAL's test requires the untypeds,
        -- the root server and the region maps to tile each extension, and
        -- `region::thread_ram_admitted` to admit the root server's pages.
        ++ ((rpi5BootRamExtensions v).zip
              (SeLe4n.Platform.untypedExtentsOf (rpi5BootRamExtensions v))).map (fun (e, u) =>
            s!"untyped {bootMapHex u.1} {bootMapHex u.2} regionMap {bootMapHex (SeLe4n.Platform.regionMapBaseOf e)}")
        ++ (rpi5RootServerAt v).toList.map (fun rs =>
            s!"rootServer {bootMapHex rs.base.toNat} {bootMapHex SeLe4n.Platform.rootServerReserveBytes}")
        ++ (bootMapProbes map).map fun a =>
            s!"probe {bootMapHex a} {bootMapKindName (classifyAddress (SeLe4n.PAddr.ofNat a) map)}"

/-- **WS-BP BP7.1 (`v0.36.13`)**: the deployment's two address spaces take the
first two pages of the pool, one each, on every variant — and the pool is the
last sixteen pages of the kernel's reserved extent. -/
def deployment_roots_own_distinct_pool_pages : IO Unit := do
  for v in rpi5Variants do
    let bases := SeLe4n.Platform.Boot.configuredRootTableBases (rpi5BoundPlatformConfigAt v)
    unless bases == [some (rpi5BootTablePage 0), some (rpi5BootTablePage 1)] do
      throw <| IO.userError s!"deployment roots' table pages on {v.ramSize}: {reprStr bases}"
    unless SeLe4n.Platform.Boot.bootRootTablesPlaced (rpi5BoundPlatformConfigAt v) do
      throw <| IO.userError s!"deployment on {v.ramSize}: bootRootTablesPlaced is false"
  unless rpi5BootTablePoolBase + rpi5BootTablePoolPages * 4096 == rpi5KernelReservedEnd do
    throw <| IO.userError "the pool does not end at the kernel's reserved extent"
  IO.println "deployment roots own distinct pool pages on every variant: PASS"

def bootMap_the_lean_map_is_the_shared_table : IO Unit :=
  checkSharedFixture "WS-BP BP0.4 boot map" "tests/fixtures/boot_map.expected"
    "rust/sele4n-hal/src/mmu.rs" bootMapTableLines

/-- **WS-BP BP7.11**: the deployment's boot **starts both initial threads**, one
per domain — the root task on the boot core, the untrusted thread on core 1 —
`.Ready` and queued, with every current slot still `none`, on every variant.

The idle stage (the boot as it was before BP7.11) is computed beside the started
one on the same configuration and must queue neither thread, so each positive
assertion is known to be about the start rather than about the configuration.
The first scheduling point of each core then selects the started thread ahead
of that core's idle thread (priority 255 against 0). -/
def deployment_starts_both_initial_threads : IO Unit := do
  let cores := SeLe4n.Platform.PlatformBinding.declaredCores (platform := RPi5Platform)
  let root : SeLe4n.ThreadId := ⟨rpi5RootTaskTcbId.val⟩
  let untrusted : SeLe4n.ThreadId := ⟨rpi5UntrustedTcbId.val⟩
  let boot := SeLe4n.Kernel.Concurrency.bootCoreId
  for v in rpi5Variants do
    let cfg := rpi5BoundPlatformConfigAt v
    let idle ← match SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreadsFor cores cfg with
      | .ok i => pure i
      | .error e => throw <| IO.userError s!"idle stage refused on {v.ramSize}: {e}"
    let started ← match SeLe4n.Platform.Boot.bootFromPlatformCheckedStartedFor cores cfg with
      | .ok i => pure i
      | .error e => throw <| IO.userError s!"started boot refused on {v.ramSize}: {e}"
    -- CONTROL: the idle stage queues neither thread.
    unless !SeLe4n.Kernel.runnableOnSomeCore idle.state root &&
        !SeLe4n.Kernel.runnableOnSomeCore idle.state untrusted do
      throw <| IO.userError s!"idle stage already queues an initial thread on {v.ramSize}"
    -- Each is queued on its own core, and only there.
    let q0 := started.state.queuedOn boot
    let q1 := started.state.queuedOn rpi5UntrustedCore
    unless q0 root && !q0 untrusted && q1 untrusted && !q1 root do
      throw <| IO.userError s!"initial threads not queued one per core on {v.ramSize}"
    -- Both are stored `.Ready`.
    unless (started.state.getTcb? root).map (·.threadState) == some .Ready &&
        (started.state.getTcb? untrusted).map (·.threadState) == some .Ready do
      throw <| IO.userError s!"initial threads not stored .Ready on {v.ramSize}"
    -- Nothing is dispatched: every core's current slot is still empty.
    unless SeLe4n.Kernel.Concurrency.allCores.all
        (fun c => started.state.scheduler.currentOnCore c == none) do
      throw <| IO.userError s!"the start dispatched a thread on {v.ramSize}"
    -- Each core's first scheduling point selects the started thread over idle.
    let chosen := fun st c => match SeLe4n.Kernel.chooseThreadOnCoreByLinks st c with
      | .ok t => t
      | .error _ => none
    unless chosen started.state boot == some root &&
        chosen started.state rpi5UntrustedCore == some untrusted do
      throw <| IO.userError s!"the first scheduling point does not select the initial threads on {v.ramSize}"
    -- CONTROL: on the idle stage the queues are empty, so the selection finds
    -- nothing and the core falls back to its idle thread (seL4's posture).
    unless chosen idle.state boot == none &&
        SeLe4n.Kernel.idleDispatchableOnCore idle.state boot do
      throw <| IO.userError s!"idle stage's boot core does not fall back to idle on {v.ramSize}"
  IO.println "deployment starts both initial threads, one per domain, on every variant: PASS"

/-- **WS-BP BP7.11**: the stage **refuses** a named thread it cannot start —
absent, an idle thread (never queued), or named twice (queued by its first
start) — rather than skipping it; and naming none is the idle boot. -/
def boot_refuses_unstartable_initial_threads : IO Unit := do
  let cores := SeLe4n.Platform.PlatformBinding.declaredCores (platform := RPi5Platform)
  let cfg := rpi5BoundPlatformConfigAt { ramSize := 4 * 1024 * 1024 * 1024 }
  let root : SeLe4n.ThreadId := ⟨rpi5RootTaskTcbId.val⟩
  let refused := fun (L : List SeLe4n.ThreadId) =>
    match SeLe4n.Platform.Boot.bootFromPlatformCheckedStartedFor cores
        { cfg with initialThreads := L } with
    | .error e => e == SeLe4n.Platform.Boot.unstartableInitialThreadBootError
    | .ok _ => false
  unless refused [⟨12345⟩] do
    throw <| IO.userError "an absent initial thread was not refused"
  unless refused [SeLe4n.Kernel.idleThreadId SeLe4n.Kernel.Concurrency.bootCoreId] do
    throw <| IO.userError "an idle thread named as initial was not refused"
  unless refused [root, root] do
    throw <| IO.userError "an initial thread named twice was not refused"
  -- CONTROL: the same thread named once starts.
  match SeLe4n.Platform.Boot.bootFromPlatformCheckedStartedFor cores
      { cfg with initialThreads := [root] } with
  | .ok ist =>
    unless SeLe4n.Kernel.runnableOnSomeCore ist.state root do
      throw <| IO.userError "the control start did not queue the root task"
  | .error e => throw <| IO.userError s!"the control start was refused: {e}"
  -- Naming none leaves every configured thread unqueued.
  match SeLe4n.Platform.Boot.bootFromPlatformCheckedStartedFor cores
      { cfg with initialThreads := [] } with
  | .ok ist =>
    if SeLe4n.Kernel.runnableOnSomeCore ist.state root then
      throw <| IO.userError "naming no initial thread still queued the root task"
  | .error e => throw <| IO.userError s!"the empty start was refused: {e}"
  IO.println "the boot refuses an unstartable initial thread and starts nothing unnamed: PASS"

-- ============================================================================
-- WS-BP BP8.1 — the QEMU `virt` binding
-- ============================================================================

open SeLe4n.Platform.QemuVirt in
/-- **WS-BP BP8.1**: the `virt` boot map as the Lean binding declares it — the
kernel's reserved extent, the address and ASID widths, the table pool, the PE
count, the three MMIO windows, the memory map, the RAM the boot maps after the
parse, and the kind at every boundary probe.  `rust/sele4n-hal`'s tests under
`board_qemu_virt` read the same file (`mmu::lean_boot_map_scalar`,
`mmu::lean_mmio_window`, `board::tests`), so the HAL's `QEMU_VIRT` map and this
binding are compared by running both rather than by two literals each naming
the board — the arrangement `boot_map.expected` gives the RPi5. -/
private def qemuVirtBootMapTableLines : List String :=
  let map := qemuVirtMachineConfig.memoryMap
  "# QEMU virt boot map: the Lean binding's memory map and constants, and its kind at every probe (Lean/Rust cross-check)"
    :: qemuVirtMachineConfig.kernelReserved.map (fun r =>
        s!"kernelReserved {bootMapHex r.base.toNat} {bootMapHex r.endAddr}")
    ++ [s!"physicalAddressWidth {bootMapHex qemuVirtMachineConfig.physicalAddressWidth}"]
    ++ [s!"asidSpace {bootMapHex qemuVirtMachineConfig.maxASID}"]
    ++ [s!"tablePool {bootMapHex qemuVirtBootTablePoolBase} {bootMapHex qemuVirtBootTablePoolPages}"]
    ++ [s!"declaredCores {bootMapHex (SeLe4n.Platform.PlatformBinding.coreCount (platform := QemuVirtPlatform))}"]
    ++ [s!"gicIntIds {bootMapHex qemuVirtMachineConfig.interruptLineCount}"]
    ++ (["uart", "gicd", "gicc"].zip qemuVirtMmioRegions).map (fun (name, r) =>
        s!"mmio {name} {bootMapHex r.base.toNat} {bootMapHex r.size}")
    ++ map.map (fun r =>
        s!"region {bootMapHex r.base.toNat} {bootMapHex r.size} {bootMapKindName r.kind}")
    ++ qemuVirtBootRamExtensions.map (fun e => s!"extend {bootMapHex e.1} {bootMapHex e.2}")
    -- WS-SX SX5.1: the untyped's cover and the region map's base per
    -- extension, then the root server's four pages (see `bootMapTableLines`).
    ++ (qemuVirtBootRamExtensions.zip
          (SeLe4n.Platform.untypedExtentsOf qemuVirtBootRamExtensions)).map (fun (e, u) =>
        s!"untyped {bootMapHex u.1} {bootMapHex u.2} regionMap {bootMapHex (SeLe4n.Platform.regionMapBaseOf e)}")
    ++ (qemuVirtRootServerAt qemuVirtRootServerFrameSlot).toList.map (fun rs =>
        s!"rootServer {bootMapHex rs.base.toNat} {bootMapHex SeLe4n.Platform.rootServerReserveBytes}")
    ++ (bootMapProbes map).map fun a =>
        s!"probe {bootMapHex a} {bootMapKindName (classifyAddress (SeLe4n.PAddr.ofNat a) map)}"

def bootMap_the_qemu_virt_map_is_the_shared_table : IO Unit :=
  checkSharedFixture "WS-BP BP8.1 QEMU virt boot map" "tests/fixtures/boot_map_qemu_virt.expected"
    "rust/sele4n-hal/src/mmu.rs" qemuVirtBootMapTableLines

open SeLe4n.Platform.QemuVirt in
/-- **WS-BP BP8.1**: the `virt` board check on the device tree **QEMU itself**
hands the kernel (`tests/fixtures/qemu_virt_dtb.hex`, rendered from QEMU's own
dump by `scripts/qemu_dtb_fixture.py virt`).

Four facts, each with the control that makes it a statement about the board
rather than about the blob: the `virt` bridge accepts QEMU's tree and yields
this deployment's configuration; the RPi5 bridge refuses the **same** tree as a
foreign board; the `virt` bridge refuses an RPi5 board's tree as a foreign
board; and both refuse an empty blob as unparseable. -/
def qemuVirt_board_check_on_qemus_own_device_tree : IO Unit := do
  IO.println "--- WS-BP BP8.1 QEMU virt board check on QEMU's device tree ---"
  let text ← IO.FS.readFile "tests/fixtures/qemu_virt_dtb.hex"
  let blob ← match parseCorpusHex text with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"qemu_virt_dtb.hex: {e}"
  match qemuVirtPlatformConfigFromDtb blob qemuVirtInitialObjects none with
  | .ok config =>
      unless SeLe4n.Platform.Boot.machineConfigCovers config.machineConfig
          qemuVirtMachineConfig do
        throw <| IO.userError "the accepted account does not cover the binding's RAM"
      unless config.initialObjects.length == qemuVirtInitialObjects.length do
        throw <| IO.userError "the accepted configuration is not this deployment's"
      IO.println "  PASS: the virt bridge accepts QEMU's own device tree"
  | .error e => throw <| IO.userError s!"the virt bridge refused QEMU's device tree: {repr e}"
  match SeLe4n.Platform.FFI.rpi5PlatformConfigFromDtb blob (fun _ => []) none with
  | .error .boardDoesNotMatchBinding =>
      IO.println "  PASS: the RPi5 bridge refuses QEMU's tree as a foreign board"
  | other => throw <| IO.userError s!"the RPi5 bridge on QEMU's tree: {reprStr (other.map (·.initialObjects.length))}"
  match qemuVirtPlatformConfigFromDtb (boardDtb 0x100000000) [] none with
  | .error .boardDoesNotMatchBinding =>
      IO.println "  PASS: the virt bridge refuses an RPi5 board's tree as a foreign board"
  | other => throw <| IO.userError s!"the virt bridge on an RPi5 tree: {reprStr (other.map (·.initialObjects.length))}"
  match qemuVirtPlatformConfigFromDtb ByteArray.empty [] none with
  | .error (.unparseableBlob _) =>
      IO.println "  PASS: the virt bridge refuses an empty blob as unparseable"
  | other => throw <| IO.userError s!"the virt bridge on an empty blob: {reprStr (other.map (·.initialObjects.length))}"

open SeLe4n.Platform.QemuVirt in
/-- **WS-RB RB1**: the Raspberry Pi 5 board check on the device tree
**rpi5_machine's `raspi5b`** hands the kernel (`tests/fixtures/rpi5_machine_dtb.hex`,
rendered from the emulator's own dump by `scripts/qemu_dtb_fixture.py rpi5`), the
machine the boot lane runs the Raspberry Pi 5 image on with 1 GiB of RAM.

Three facts: the hardware entry's pure half (`kernelEntryBoot?`: the RPi5
bridge, then the checked boot on the binding's cores) accepts the tree; the
variant it binds is the 1 GiB board, with the first gigabyte's top the one the
tree reports below the VideoCore's 4 MiB (`0x3FC0_0000`, as a Pi 5's firmware
reports it); and the `virt` bridge refuses the same tree as a foreign board. -/
def rpi5_board_check_on_rpi5_machines_device_tree : IO Unit := do
  IO.println "--- WS-RB RB1 Raspberry Pi 5 board check on rpi5_machine's device tree ---"
  let text ← IO.FS.readFile "tests/fixtures/rpi5_machine_dtb.hex"
  let blob ← match parseCorpusHex text with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"rpi5_machine_dtb.hex: {e}"
  match kernelEntryBoot? blob with
  | none => throw <| IO.userError "the RPi5 entry refused rpi5_machine's device tree"
  | some (config, _) =>
      let variant := rpi5VariantFor config.machineConfig
      unless variant.ramSize == 1 * 1024 * 1024 * 1024 do
        throw <| IO.userError s!"the RPi5 entry bound the {variant.ramSize}-byte variant, not 1 GiB"
      unless rpi5LowRamTopFor config.machineConfig == 0x3FC0_0000 do
        throw <| IO.userError s!"the first gigabyte's top is {rpi5LowRamTopFor config.machineConfig}, not 0x3FC00000"
      IO.println "  PASS: the RPi5 entry accepts raspi5b's tree and boots its 1 GiB variant"
  match qemuVirtPlatformConfigFromDtb blob [] none with
  | .error .boardDoesNotMatchBinding =>
      IO.println "  PASS: the virt bridge refuses raspi5b's tree as a foreign board"
  | other => throw <| IO.userError s!"the virt bridge on raspi5b's tree: {reprStr (other.map (·.initialObjects.length))}"

open SeLe4n.Platform.QemuVirt in
/-- **WS-BP BP8.1**: the `virt` deployment boots — its two address spaces own
the pool's first two pages, both initial threads are started one per domain,
and the root task's untyped is the RAM the boot maps. -/
def qemuVirt_deployment_boots : IO Unit := do
  IO.println "--- WS-BP BP8.1 QEMU virt deployment ---"
  let bases := SeLe4n.Platform.Boot.configuredRootTableBases qemuVirtBoundPlatformConfig
  unless bases == [some (qemuVirtBootTablePage 0), some (qemuVirtBootTablePage 1)] do
    throw <| IO.userError s!"virt deployment roots' table pages: {reprStr bases}"
  match SeLe4n.Platform.Boot.bootFromPlatformCheckedStartedFor
      (SeLe4n.Platform.PlatformBinding.declaredCores (platform := QemuVirtPlatform))
      qemuVirtBoundPlatformConfig with
  | .error e => throw <| IO.userError s!"the virt deployment's boot refused: {e}"
  | .ok ist =>
      let root : SeLe4n.ThreadId := ⟨qemuVirtRootTaskTcbId.val⟩
      let untrusted : SeLe4n.ThreadId := ⟨qemuVirtUntrustedTcbId.val⟩
      let q0 := ist.state.queuedOn SeLe4n.Kernel.Concurrency.bootCoreId
      let q1 := ist.state.queuedOn qemuVirtUntrustedCore
      unless q0 root && !q0 untrusted && q1 untrusted && !q1 root do
        throw <| IO.userError "the virt deployment's initial threads are not queued one per core"
      IO.println "  PASS: the virt deployment boots and starts both initial threads, one per domain"
      -- WS-ZA ZA4.8: the root CNode capability's guard has its top bit set, so
      -- the root task names its interrupt notification at `2^63 + 4`; the
      -- slot number alone fails the guard with 64 bits left.
      let notificationAddr := SeLe4n.CPtr.ofNat (2 ^ 63 + 4)
      let rootCap? : Option Capability :=
        match ist.state.getTcb? root with
        | some tcb => tcb.spaceCells[0]
        | none => none
      let some rootCap := rootCap?
        | throw <| IO.userError "the root task has no CSpace root capability"
      match SeLe4n.Kernel.lookupSlotFrom rootCap notificationAddr ist.state with
      | .ok ref =>
          unless ref.cnode == qemuVirtRootTaskCNodeId && ref.slot == SeLe4n.Slot.ofNat 4 do
            throw <| IO.userError s!"2^63 + 4 resolves to {reprStr ref}, not the root CNode's slot 4"
      | .error f => throw <| IO.userError s!"the root CNode refuses 2^63 + 4: {reprStr f}"
      match SeLe4n.Kernel.lookupSlotFrom rootCap (SeLe4n.CPtr.ofNat 4) ist.state with
      | .error (.guardMismatch 64 _ _) => pure ()
      | other => throw <| IO.userError s!"the root CNode resolves 4 past its guard: {reprStr other}"
      IO.println "  PASS: the root task's capability addresses carry the root CNode's guard bit"
  -- WS-SX SX53.1: the two domains' untypeds, the boot domain's then the
  -- untrusted domain's, tile the RAM the boot maps below the root server.
  unless [(qemuVirtRootTaskUntyped.regionBase.toNat, qemuVirtRootTaskUntyped.regionSize),
      (qemuVirtUpperUntyped.regionBase.toNat, qemuVirtUpperUntyped.regionSize)]
      == SeLe4n.Platform.labelledExtentsOf
        (SeLe4n.Platform.untypedExtentsOf qemuVirtBootRamExtensions) &&
      qemuVirtRootTaskUntyped.regionBase.toNat + qemuVirtRootTaskUntyped.regionSize
        == qemuVirtUpperUntyped.regionBase.toNat do
    throw <| IO.userError "the root task's untypeds are not the RAM the boot maps below the root server"
  IO.println "  PASS: the root task's two untypeds are the RAM the boot maps below the root server"
  -- WS-UC UC5, WS-SX SX5.1: the root server's four pages and then the region
  -- map's reservation are the rest of the extension, and the untypeds meet
  -- neither.
  for e in qemuVirtBootRamExtensions do
    let mapBase := SeLe4n.Platform.regionMapBaseOf e
    let rsBase := SeLe4n.Platform.rootServerBaseOf e
    let untypedEnd := qemuVirtUpperUntyped.regionBase.toNat + qemuVirtUpperUntyped.regionSize
    unless SeLe4n.Platform.regionMapFits e && SeLe4n.Platform.rootServerFits e &&
        untypedEnd == rsBase && rsBase + SeLe4n.Platform.rootServerReserveBytes == mapBase &&
        mapBase + SeLe4n.Platform.regionMapReserveBytes e.2 == e.1 + e.2 do
      throw <| IO.userError s!"the root server at {rsBase} and the region map at {mapBase} do not tile the extension"
    unless (qemuVirtBoundPlatformConfig.rootServer.map (·.base.toNat)) == some rsBase do
      throw <| IO.userError "the bound configuration does not reserve the root server's pages"
  IO.println "  PASS: the root server's pages and the region map's reservation are the extension's top, outside the untyped"

/-- **WS-SX SX5.3**: on every deployment the boot builds the root task's IPC
buffer, as seL4's `create_ipcbuf_frame_cap` does: the root thread's
`ipcBuffer` is the reservation's buffer address, its buffer slot
(`TCB.ipcBufferSlot`, seL4's `tcbBuffer`) holds a capability to the
reservation's frame, the root CNode holds the mapped frame capability at the
reservation's frame slot, and the overflow words resolve — through the
resolver the first system call's decode reads by — to the reservation's
first page.  The boot owes the four pages' scrub and the descriptors, which
the entry performs and drains (D15).  CONTROL: the same configuration without
a reservation boots with no buffer; NEGATIVE: a reservation outside RAM is
refused by `wellFormed`'s `rootServerPlaced`. -/
def root_server_builds_the_ipc_buffer_at_boot : IO Unit := do
  let deployments : List (String × List SeLe4n.Kernel.Concurrency.CoreId × PlatformConfig) :=
    [ ("virt", PlatformBinding.declaredCores (platform := SeLe4n.Platform.QemuVirt.QemuVirtPlatform),
        SeLe4n.Platform.QemuVirt.qemuVirtBoundPlatformConfig)
    , ("the exerciser",
        PlatformBinding.declaredCores (platform := SeLe4n.Platform.QemuVirt.QemuVirtExerciserPlatform),
        SeLe4n.Platform.QemuVirt.qemuVirtExerciserBoundPlatformConfig) ]
    ++ rpi5Variants.map fun v =>
      (s!"RPi5 {v.ramSize}", PlatformBinding.declaredCores (platform := RPi5Platform),
        rpi5BoundPlatformConfigAt v)
  for (name, cores, config) in deployments do
    match config.rootServer with
    | none => expect s!"SX5.1 {name} reserves the root server's pages" false
    | some rs =>
      expect s!"SX5.1 {name} reserves the root server's pages" true
      match bootFromPlatformCheckedStartedFor cores config with
      | .error e => expect s!"SX5.3 {name} boots ({e})" false
      | .ok ist =>
        let st := ist.state
        let frameCap? : Option Capability → Bool := fun c? =>
          c?.any fun c => decide (c.target = .object (rs.objId 0))
        match st.getTcb? rs.thread with
        | none => expect s!"SX5.3 {name}: the root thread exists" false
        | some t =>
          expect s!"SX5.3 {name}: the root thread's ipcBuffer is the reservation's buffer address"
            (decide (t.ipcBuffer = rs.bufferVAddr) && decide (t.ipcBuffer.toNat ≠ 0))
          expect s!"SX5.3 {name}: the buffer slot holds a capability to the buffer's frame"
            (frameCap? t.spaceCells[2])
          expect s!"SX5.3 {name}: the root CNode holds the mapped frame capability at the frame slot"
            (match st.objects[t.cspaceRoot]? with
              | some (.cnode cn) => frameCap? (cn.lookupCells (rs.cnodeSlot 0))
              | _ => false)
          expect s!"SX5.3 {name}: the first overflow word resolves, writable, into the reservation's frame"
            (decide (SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferSlotPAddr? st t 0 true
              = some (SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferWordAt
                  (SeLe4n.PAddr.ofNat ((rs.pageAddr 0).toNat + rs.bufferVAddr.pageOffset)) 0)))
          -- Four page scrubs, the three tables' descriptors and the buffer's
          -- page descriptor (`rootServerWrites`): the count the HAL prints
          -- at Phase 5 (`qemu_lean_boot_expected.txt`'s `BOOT_WRITES`).
          expect s!"SX5.3 {name}: the boot owes the root server's eight writes, which the drain clears"
            (st.drainedPhysicalWrites.count == 8 &&
              (drainBootPhysicalWrites ist).state.drainedPhysicalWrites.count == 0)
      let bare := { config with rootServer := none }
      match bootFromPlatformCheckedStartedFor cores bare with
      | .error e => expect s!"SX5.3 CONTROL {name} without a reservation boots ({e})" false
      | .ok ist =>
        expect s!"SX5.3 CONTROL {name} without a reservation leaves the root thread bufferless and owes nothing"
          (((ist.state.getTcb? rs.thread).any fun t =>
              decide (t.ipcBuffer.toNat = 0) && t.spaceCells[2].isNone) &&
            ist.state.drainedPhysicalWrites.count == 0)
      let outside := { config with rootServer := some { rs with base := SeLe4n.PAddr.ofNat 0x1000 } }
      expect s!"SX5.1 NEGATIVE {name}: a reservation outside RAM is refused by rootServerPlaced"
        (match bootFromPlatformCheckedStartedFor cores outside with
          | .error e => e == rootServerPlacementBootError
          | .ok _ => false)
      -- WS-SX SX53.2 part 3: the stage's address space is a configured
      -- object (`configuredObject?` reads `initialObjects`, never the kernel's
      -- root), and every configured root passes the user-root check, whose
      -- ASID is at least 1 (`bootSafeUserVSpaceRootCheck`); so the stage never
      -- writes a table or an epoch into a root no ASID names.  NEGATIVE: the
      -- root task's address space moved to ASID 0 is refused by that check,
      -- and the boot refuses it.
      match config.configuredObject? rs.thread.toObjId with
      | some (.tcb t) =>
        let atZero : ObjectEntry → ObjectEntry := fun e =>
          if e.id == t.vspaceRoot then
            match hObj : e.obj with
            | .vspaceRoot vs =>
              { id := e.id, obj := .vspaceRoot { vs with asid := SeLe4n.ASID.invalid }
                hSlots := fun _ h => nomatch h
                hMappings := fun _ h => by cases h; exact e.hMappings vs hObj }
            | _ => e
          else e
        let zeroed := { config with initialObjects := config.initialObjects.map atZero }
        expect s!"SX53.2 NEGATIVE {name}: the user-root check refuses the root task's address space at ASID 0"
          (match zeroed.configuredObject? t.vspaceRoot with
            | some (.vspaceRoot vs) =>
              decide (vs.asid = SeLe4n.ASID.invalid) && !bootSafeObjectCheck (.vspaceRoot vs)
            | _ => false)
        expect s!"SX53.2 NEGATIVE {name}: the boot refuses the root task's address space at ASID 0"
          (match bootFromPlatformCheckedStartedFor cores zeroed with
            | .error _ => true
            | .ok _ => false)
        -- WS-SX SX53.2 part 3: the stage itself reads the ASID on the state it
        -- writes (`rootServerInstallable`).  The configuration's check fires
        -- first in a full boot, so the stage runs here over the plain
        -- (unchecked) boot of each configuration.  CONTROL: over the
        -- configuration's own objects the stage builds the buffer; NEGATIVE:
        -- over the same objects with only the address space's ASID moved to
        -- 0, it installs nothing.
        let staged := fun (c : PlatformConfig) =>
          (installRootServer c (bootFromPlatform c)).state.getTcb? rs.thread
        expect s!"SX53.2 CONTROL {name}: the stage builds the buffer over a named address space"
          ((staged config).any fun t' => decide (t'.ipcBuffer = rs.bufferVAddr))
        expect s!"SX53.2 NEGATIVE {name}: the stage builds nothing over an address space at ASID 0"
          ((staged zeroed).any fun t' => decide (t'.ipcBuffer.toNat = 0) && t'.spaceCells[2].isNone)
        expect s!"SX53.2 NEGATIVE {name}: the stage's check refuses the address space at ASID 0, and only that"
          (match (bootFromPlatform zeroed).state.getTcb? rs.thread,
              (bootFromPlatform zeroed).state.getCNode? t.cspaceRoot,
              (bootFromPlatform zeroed).state.getVSpaceRoot? t.vspaceRoot with
            | some t0, some cn, some vs =>
              !rootServerInstallable (bootFromPlatform zeroed).state rs t0 cn vs &&
                rootServerInstallable (bootFromPlatform zeroed).state rs t0 cn
                  { vs with asid := SeLe4n.ASID.ofNat 1 }
            | _, _, _ => false)
      | _ => expect s!"SX53.2 {name}: the root task's thread is configured" false
  -- WS-SX SX5.3 (D15): a boot that owes writes on a machine that performs none
  -- — the host entry, which no HAL backs — is refused and installs nothing,
  -- never installed with its writes dropped.
  let before ← SeLe4n.Platform.FFI.getKernelState
  match ← SeLe4n.Platform.FFI.bootAndInitialiseFromPlatform
      SeLe4n.Platform.QemuVirt.qemuVirtBoundPlatformConfig
      (PlatformBinding.labeling (platform := SeLe4n.Platform.QemuVirt.QemuVirtPlatform)) with
  | .error e =>
      expect "SX5.3 NEGATIVE the host entry refuses a boot that owes physical writes"
        (e == SeLe4n.Platform.FFI.unperformedBootPhysicalWritesBootError)
  | .ok _ => expect "SX5.3 NEGATIVE the host entry refuses a boot that owes physical writes" false
  let after ← SeLe4n.Platform.FFI.getKernelState
  expect "SX5.3 NEGATIVE ...and installs nothing"
    (after.objects.size == before.objects.size && (after.getTcb? ⟨2⟩).isNone == (before.getTcb? ⟨2⟩).isNone)
  IO.println "the boot builds the root task's IPC buffer on every deployment: PASS"

/-- **WS-SX SX53.1 (D87): every deployment's boot untypeds are labelled.**  On
`virt`, the `virt` exerciser and every RPi5 variant the id ranges are placed
(`objIdRangesPlaced`) and every boot untyped's id lies in its domain's range
and its region in its domain's memory (`bootUntypedsLabelled`).  NEGATIVE, each
relation broken with every token kept: the two domains' memory swapped (each
untyped now lies in the other domain's), the lower domain's memory widened
over the upper's (the domains' memory meets), a range added on the upper
range's first id (two ranges meet), and
the lower range shifted off the root task's TCB (a boot object outside every
range) — each refused by its conjunct; and the upper range grown one id past
the room the ranges leave the idle threads, the interrupt nodes and the boot
VSpace root in the table, refused, beside the range grown to that room,
placed; and (SX53.3 part 3.7.4.13) every boot object's id below `maxObjects`
(`bootObjIdsIndexed`), the boot VSpace root moved to the first id past it
refused. -/
def boot_untypeds_are_labelled : IO Unit := do
  let deployments : List (String × List SeLe4n.Kernel.Concurrency.CoreId × PlatformConfig) :=
    [ ("virt", PlatformBinding.declaredCores (platform := SeLe4n.Platform.QemuVirt.QemuVirtPlatform),
        SeLe4n.Platform.QemuVirt.qemuVirtBoundPlatformConfig)
    , ("the exerciser",
        PlatformBinding.declaredCores (platform := SeLe4n.Platform.QemuVirt.QemuVirtExerciserPlatform),
        SeLe4n.Platform.QemuVirt.qemuVirtExerciserBoundPlatformConfig) ]
    ++ rpi5Variants.map fun v =>
      (s!"RPi5 {v.ramSize}", PlatformBinding.declaredCores (platform := RPi5Platform),
        rpi5BoundPlatformConfigAt v)
  let refusedBy (cores : List SeLe4n.Kernel.Concurrency.CoreId) (c : PlatformConfig)
      (err : String) : Bool :=
    match bootFromPlatformCheckedStartedFor cores c with
    | .error e => e == err
    | .ok _ => false
  for (name, cores, config) in deployments do
    expect s!"SX53.1 {name}: the id ranges are placed" (objIdRangesPlaced config)
    expect s!"SX53.1 {name}: two domains' memory, and every boot untyped labelled"
      (decide (config.memoryPartitions.length = 2) && bootUntypedsLabelled config)
    let swapped := { config with memoryPartitions := config.memoryPartitions.reverse }
    expect s!"SX53.1 NEGATIVE {name}: the domains' memory swapped is refused by bootUntypedsLabelled"
      (refusedBy cores swapped bootUntypedLabelBootError)
    let meeting := { config with
      memoryPartitions := match config.memoryPartitions with
        | [lo, up] => [lo ++ up, up]
        | ps => ps }
    expect s!"SX53.1 NEGATIVE {name}: the domains' memory meeting is refused by bootUntypedsLabelled"
      (refusedBy cores meeting bootUntypedLabelBootError)
    -- a third range on the upper range's first id: every boot object is
    -- still in a range and no range holds a reserved id, so only the meeting
    -- is wrong
    let rangesMeet := { config with
      objIdRanges := config.objIdRanges ++
        (config.objIdRanges.getLast?.map fun r => (r.1, 1)).toList }
    expect s!"SX53.1 NEGATIVE {name}: two id ranges meeting are refused by objIdRangesPlaced"
      (refusedBy cores rangesMeet objIdRangePlacementBootError)
    let shifted := { config with
      objIdRanges := match config.objIdRanges with
        | lo :: rest => (lo.1 + 1, lo.2) :: rest
        | rs => rs }
    expect s!"SX53.1 NEGATIVE {name}: a boot object outside every range is refused by objIdRangesPlaced"
      (refusedBy cores shifted objIdRangePlacementBootError)
    -- SX53.1 part 3: the ranges, the idle threads, the interrupt nodes and
    -- the boot VSpace root fit the table, so the boot's objects and free ids
    -- do (`bootFromPlatformCheckedStartedFor_idPoolsCounted`); SX53.3 part
    -- 3.7.4.12: every range ends at or below `maxObjects`, so every id a
    -- retype draws indexes the store.  The upper range grown to the last id
    -- both bounds admit is placed, one id more is refused
    let countRoom := SeLe4n.Model.maxObjects - SeLe4n.Kernel.Concurrency.numCores -
      SeLe4n.InterruptLineSet.capacity - 1 - extentsTotalSize config.objIdRanges
    let indexRoom := match config.objIdRanges with
      | [_, up] => SeLe4n.Model.maxObjects - (up.1 + up.2)
      | _ => countRoom
    let room := min countRoom indexRoom
    let grown (k : Nat) := { config with
      objIdRanges := match config.objIdRanges with
        | [lo, up] => [lo, (up.1, up.2 + k)]
        | rs => rs }
    expect s!"SX53.1 {name}: ranges filling the table to the last id both bounds admit are placed"
      (objIdRangesPlaced (grown room))
    expect s!"SX53.1 NEGATIVE {name}: one id more is refused by objIdRangesPlaced"
      (!objIdRangesPlaced (grown (room + 1)))
    -- SX53.3 part 3.7.4.13: every boot object's id indexes the store.  The
    -- boot VSpace root moved to the first id past the table, outside every
    -- range and every reserved id, is refused
    expect s!"SX53.3 {name}: every boot object's id is below maxObjects"
      (bootObjIdsIndexed config)
    let rootPast := { config with
      bootVSpaceRoot := config.bootVSpaceRoot.map fun v =>
        { v with id := SeLe4n.ObjId.ofNat SeLe4n.Model.maxObjects } }
    expect s!"SX53.3 NEGATIVE {name}: the boot VSpace root past the table is refused by objIdRangesPlaced"
      (config.bootVSpaceRoot.isSome && !objIdRangesPlaced rootPast)
  IO.println "every deployment's boot untypeds are labelled: PASS"

/-- **WS-SX SX53.2: every deployment's boot takes one ASID pool per label.**  On
`virt`, the `virt` exerciser and every RPi5 variant the started boot's ASID
table names a pool object in exactly slots `0` and `64` (part 8: the boot's
pool objects, `bootPoolPairs`) — and on the exerciser slot `1` too, the pool it
takes empty to assign into — and each slot names the configured pool object
of that slot; the trusted label's address space has a nonzero ASID in pool 0
and the untrusted label's one in pool 64; the boot's check accepts the pool
objects' labels (`bootRootsAsidLabelled`), and each boot address space's pool
object carries its own label under the binding's labelling; and on `virt` and
RPi5 the root CNode holds the ASID-control capability and pool 0's capability
at their slots.  NEGATIVE, each relation broken with every token kept: the
boot's pool objects made for the next slots (the roots' ASIDs now lie in no
pool the boot makes) and for a slot past the table, and no pool object
configured (the roots' ASIDs in no pool at all), each refused by
`bootAsidsPooled`; and the upper pool object moved to an id of the lower
label's range (the untrusted address space's pool now labelled as the other
label), refused by `bootRootsAsidLabelled`. -/
def boot_takes_one_asid_pool_per_label : IO Unit := do
  let upper := SeLe4n.Platform.confinedUpperAsidPool
  let deployments : List (String × List SeLe4n.Kernel.Concurrency.CoreId × PlatformConfig ×
      List Nat × Option (SeLe4n.ObjId × Nat × Nat) × SeLe4n.Kernel.DeploymentLabeling) :=
    [ ("virt", PlatformBinding.declaredCores (platform := SeLe4n.Platform.QemuVirt.QemuVirtPlatform),
        SeLe4n.Platform.QemuVirt.qemuVirtBoundPlatformConfig, [0, upper],
        some (SeLe4n.Platform.QemuVirt.qemuVirtRootTaskCNodeId,
          SeLe4n.Platform.QemuVirt.qemuVirtAsidControlSlot,
          SeLe4n.Platform.QemuVirt.qemuVirtAsidPoolSlot),
        PlatformBinding.deploymentLabeling (platform := SeLe4n.Platform.QemuVirt.QemuVirtPlatform))
    , ("the exerciser",
        PlatformBinding.declaredCores (platform := SeLe4n.Platform.QemuVirt.QemuVirtExerciserPlatform),
        SeLe4n.Platform.QemuVirt.qemuVirtExerciserBoundPlatformConfig,
        [0, SeLe4n.Platform.Exerciser.emptyBootAsidPool, upper], none,
        PlatformBinding.deploymentLabeling
          (platform := SeLe4n.Platform.QemuVirt.QemuVirtExerciserPlatform)) ]
    ++ rpi5Variants.map fun v =>
      (s!"RPi5 {v.ramSize}", PlatformBinding.declaredCores (platform := RPi5Platform),
        rpi5BoundPlatformConfigAt v, [0, upper], some (rpi5RootTaskCNodeId, rpi5AsidControlSlot, rpi5AsidPoolSlot),
        PlatformBinding.deploymentLabeling (platform := RPi5Platform))
  let taken (st : SystemState) : List Nat :=
    (List.range SeLe4n.asidPoolCount).filter fun k => (st.asidPools.poolAt? k).isSome
  let rootSlots (config : PlatformConfig) : List Nat :=
    config.initialObjects.filterMap fun e =>
      match e.obj with
      | .vspaceRoot r => if r.asid != SeLe4n.ASID.invalid then some r.asid.poolSlot else none
      | _ => none
  -- The configuration's objects without its pool objects, and the configuration
  -- rebuilt over them with other pool objects (`withBootAsidPools`).
  let configured (config : PlatformConfig) : List ObjectEntry :=
    config.initialObjects.filter fun e => (bootEntryPool? e).isNone
  let withPools (config : PlatformConfig) (pairs : List (Nat × SeLe4n.ObjId)) : PlatformConfig :=
    { config with initialObjects := withBootAsidPools (configured config) pairs }
  for (name, cores, config, pools, caps?, d) in deployments do
    let pairs := bootPoolPairs config.initialObjects
    match bootFromPlatformCheckedStartedFor cores config with
    | .error e => throw <| IO.userError s!"{name}: the boot refused: {e}"
    | .ok ist =>
      expect s!"SX53.2 {name}: the boot takes ASID pools {pools} and no other"
        (upper == 64 && taken ist.state == pools && pairs.map (·.1) == pools)
      expect s!"SX53.2 {name}: each taken slot names its configured pool object"
        (pairs.all fun p => ist.state.asidPools.poolAt? p.1 == some p.2 &&
          (ist.state.asidPoolAt? p.2).any (·.slot == p.1))
      expect s!"SX53.2 {name}: every boot address space's ASID is nonzero and pooled"
        (bootAsidsPooled config && config.initialObjects.all fun e =>
          match e.obj with
          | .vspaceRoot r => r.asid != SeLe4n.ASID.invalid
          | _ => true)
      expect s!"SX53.2 {name}: the two labels' address spaces sit in pools 0 and 64"
        ((rootSlots config).contains 0 && (rootSlots config).contains upper &&
          (rootSlots config).all fun k => k == 0 || k == upper)
      expect s!"SX53.2 {name}: the boot checks each boot pool object's label"
        (bootRootsAsidLabelled config && !config.objIdRanges.isEmpty)
      expect s!"SX53.2 {name}: every boot address space's pool object carries its label"
        (config.initialObjects.all fun e =>
          match e.obj with
          | .vspaceRoot r =>
            match pairs.lookup r.asid.poolSlot with
            | some pool => decide (d.entityLabelOf pool.val = d.entityLabelOf e.id.val)
            | none => false
          | _ => true)
      if let some (cnode, ctl, pool) := caps? then
        expect s!"SX53.2 {name}: the root CNode holds the ASID-control capability"
          (ist.state.slotCapAt ⟨cnode, SeLe4n.Slot.ofNat ctl⟩ == some Capability.asidControl)
        expect s!"SX53.2 {name}: the root CNode holds the capability to pool 0's object"
          (match pairs.lookup 0 with
           | some p0 => ist.state.slotCapAt ⟨cnode, SeLe4n.Slot.ofNat pool⟩ ==
               some (Capability.asidPoolOf p0)
           | none => false)
    let refusedAs (c : PlatformConfig) (err : String) : Bool :=
      match bootFromPlatformCheckedStartedFor cores c with
      | .error e => e == err
      | .ok _ => false
    expect s!"SX53.2 NEGATIVE {name}: the roots' ASIDs in no pool the boot makes are refused"
      (refusedAs (withPools config (pairs.map fun p => (p.1 + 1, p.2))) bootAsidPoolBootError)
    expect s!"SX53.2 NEGATIVE {name}: a pool object past the table is refused"
      (refusedAs (withPools config (pairs.map fun p =>
        (if p.1 == 0 then SeLe4n.asidPoolCount else p.1, p.2))) bootAsidPoolBootError)
    -- WS-SX SX53.2 part 9: a pool capability names its pool object, so a
    -- deployment whose objects hold one has, with no pool object configured,
    -- a dangling capability, and the dangling-capability check refuses the
    -- configuration first.
    let holdsPoolCap := (config.initialObjects.flatMap bootEntryCapabilities).any fun c =>
      match c.target with
      | .asidPool _ => true
      | _ => false
    expect s!"SX53.2 NEGATIVE {name}: address spaces with no pool object configured are refused"
      (refusedAs (withPools config [])
        (if holdsPoolCap then bootCapabilityDanglingBootError else bootAsidPoolBootError))
    -- An id of the lower label's range below its pool 0's that no configured
    -- object holds, so the boot refuses it for its label and not as a clash.
    let lowerId := (pairs.lookup 0).getD (SeLe4n.ObjId.ofNat 0)
    let held := config.initialObjects.map (·.id.val)
    let freeLower := ((List.range 16).map (lowerId.val - 2 - ·)).find? (!held.contains ·)
    let relabelled := pairs.map fun p =>
      if p.1 == upper then (p.1, SeLe4n.ObjId.ofNat (freeLower.getD 0)) else p
    expect s!"SX53.2 NEGATIVE {name}: the untrusted address space's pool object in the other label's range is refused"
      (freeLower.isSome && relabelled != pairs &&
        refusedAs (withPools config relabelled) bootRootAsidLabelBootError)
  IO.println "every deployment's boot takes one ASID pool per label: PASS"

end SeLe4n.Testing.Ak9PlatformSuite

open SeLe4n.Testing.Ak9PlatformSuite in
def main : IO Unit := do
  IO.println "=== AK9 Platform Regression Suite ==="
  ak9a_01_mmioRead32_rejects_unaligned
  root_server_builds_the_ipc_buffer_at_boot
  boot_untypeds_are_labelled
  boot_takes_one_asid_pool_per_label
  ak9a_02_mmioRead64_rejects_unaligned
  ak9a_03_mmioRead32_rejects_ram
  ak9a_04_mmioRead32_accepts_gic
  ak9d_01_range_within_gic_dist
  ak9d_02_range_crosses_boundary
  ak9b_01_sim_objectStoreEmptyAtBoot
  ak9b_02_rpi5_objectStoreEmptyAtBoot
  bootHandlerCheckAcceptsEmptyConfig
  bootHandlerCheckAcceptsNotification
  bootHandlerCheckRefusesHandlerCapability
  ak9f_01_classify_empty_map
  ak9f_02_classify_unmapped
  ak9f_03_classify_mapped
  ak9f_04_applyMachineConfigChecked_rejects_zero_pa
  ak9f_05_applyMachineConfigChecked_rejects_pa_over_52
  ak9f_06_applyMachineConfigChecked_accepts_default
  ak9g_01_enables_interrupts
  ak9g_02_default_disabled
  ak9g_03_withInterrupts_enables
  -- End-to-end bootFromPlatformChecked chain
  checkedBootRefusesHandlerCapability
  ak9fe_01_checked_boot_rejects_pa_over_52
  ak9fe_02_checked_boot_rejects_malformed_machine_config
  ak9ge_01_checked_boot_enables_interrupts
  -- AK9-A rename + positive correctness
  ak9a_05_mmioReadByte_accepts_uart
  ak9a_07_mmioRead32_positive_success
  ak9a_08_mmioRead64_positive_success
  -- AK9-H readCStringChecked
  ak9h_01_readCStringChecked_rejects_oob
  ak9h_02_readCStringChecked_rejects_fuel_zero
  ak9h_03_readCStringChecked_ok
  ak9h_04_readCStringChecked_fuel_exhausted_on_unterminated
  -- AN7-D.2 RPi5 boot VSpaceRoot (DEF-P-L9 closure)
  an7d2_01_rpi5BootVSpaceRoot_wellFormed
  an7d2_02_rpi5BootVSpaceRoot_wxCompliant
  an7d2_03_rpi5BootVSpaceRoot_covers_mmio_regions
  an7d2_04_rpi5BootVSpaceRoot_paddrBounded
  -- AN7-D.5 extractPeripherals recursive walk
  an7d5_01_extractPeripherals_depth3_discovery
  review5_bus_without_ranges_hides_its_children
  review5_empty_ranges_is_the_identity
  review5_untranslatable_address_is_refused
  review5_disabled_peripheral_is_not_discovered
  an7d5_02_extractPeripherals_zero_fuel_collapses
  an7d5_03_extractPeripherals_skips_incomplete_nodes
  an7d5_04_extractPeripherals_excludes_reserved_names
  -- WS-RR RR7.27 DeviceTree → PlatformConfig bridge, end to end
  deviceTreeBridge_01_fixture_blob_parses
  deviceTreeBridge_02_matching_board_accepted
  deviceTreeBridge_03_short_ram_refused
  deviceTreeBridge_04_missing_mmio_refused
  deviceTreeBridge_05_unparseable_blob_refused
  deviceTreeBridge_06_coverage_is_refusable
  -- PR #892 review round 2: the binding installs the board's own RAM variant
  deviceTreeBridge_07_small_variants_bind_their_own_map
  deviceTreeBridge_08_canonical_board_binds_canonical_map
  deviceTreeBridge_09_eight_gib_two_banks
  deviceTreeBridge_10_between_variants_binds_largest_covered
  deviceTreeBridge_11_foreign_base_refused
  deviceTreeBridge_12_split_aperture_binds_canonical_map
  deviceTreeBridge_13_direct_path_fallback_is_smallest
  deviceTreeBridge_14_unterminated_blob_refused
  deviceTreeBridge_15_unknown_token_refused
  deviceTreeBridge_16_disabled_memory_refused
  deviceTreeBridge_17_reserved_memory_child_is_not_ram
  review7_partial_ranges_tuple_maps_nothing
  review7_declared_block_extents_are_enforced
  review8_mmio_windows_require_the_right_devices
  uartWindowIsTheDeviceTreesRegisterBlock
  rangesWalkStarvedOfFuelRefuses
  bootUntypedMustBePristine
  bootRefusesConfiguredFrames
  bootRefusesUntypedOverKernelDevice
  realFirmwareAccountBindsTheReportedRam
  review9_parser_conformance_and_reservations
  review9_runtime_contract_follows_the_installed_map
  deviceTreeBridge_18_every_memory_node_contributes
  deviceTreeBridge_19_root_cell_widths_are_honoured
  deviceTreeBridge_20_partial_reg_pair_refused
  deviceTreeBridge_21_empty_unit_address_is_not_memory
  deviceTreeBridge_22_every_register_block_is_a_window
  deviceTreeBridge_23_extent_past_the_window_is_refused
  dtbCorpus_every_fixture_agrees_with_the_manifest
  bootMap_the_lean_map_is_the_shared_table
  deployment_roots_own_distinct_pool_pages
  kernelEntry_boots_the_deployment_on_every_variant
  deployment_starts_both_initial_threads
  boot_refuses_unstartable_initial_threads
  bootMap_the_qemu_virt_map_is_the_shared_table
  qemuVirt_board_check_on_qemus_own_device_tree
  rpi5_board_check_on_rpi5_machines_device_tree
  qemuVirt_deployment_boots
  IO.println ""
  IO.println "=== All AK9 platform tests passed ==="
